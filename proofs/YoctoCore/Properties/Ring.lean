/-
The two-level chunked array of words behind the timeline of a client
(`y_octo_core::client_blocks`): the word a block is kept as, the chunked
representation `blocksOf`, and the pure slice/chunk helpers (`eff_len`,
`slide_up`, `slide_down`, `tag_of`, `same_kind_slice`, `same_kind_chunks`,
`deleted_word`, `next_non_empty`, `prev_non_empty`, `sum_prefix_len`,
`count_before`, `search_in_chunk`).

`blocksOf` reads any values of the fields of a `ClientBlocksCore` as a list of
blocks (`((cb.chunks.flatMap (·.take 256)).take 4294967295).map blockOf`), so
none of the theorems in `ClientBlocks.lean` assumes anything about the
representation.
-/
import Aeneas
import YoctoCore.Code.Types
import YoctoCore.Code.Funs
import YoctoCore.Properties.ListAux

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open YoctoCore.Code
open YoctoCore.Properties.ListAux

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace YoctoCore.Properties.Ring

/-! ## From a Hoare triple to a value -/

/-- A computation that meets a postcondition answers a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

@[simp]
theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem get?_at {α : Type} {l : List α} {i : Nat} {x : α} (h : i < l.length) (hx : x = l[i]) :
    l[i]? = some x := by
  rw [hx]
  exact List.getElem?_eq_getElem h

/-! ## Lists, slot by slot -/

section Lists

variable {α : Type}

theorem get?_set (l : List α) (i p : Nat) (x : α) :
    (l.set i x)[p]? = if p = i ∧ i < l.length then some x else l[p]? := by
  rw [set_eq_upd]
  by_cases h : p = i
  · rw [h, get?_upd_self]
    by_cases hi : i < l.length
    · obtain ⟨a, ha⟩ := get?_some hi
      rw [ha, ite_eq_left ⟨rfl, hi⟩]
      rfl
    · rw [get?_none (Nat.le_of_not_lt hi), ite_eq_right (fun hc => hi hc.2)]
      rfl
  · rw [get?_upd_ne _ _ h, ite_eq_right (fun hc => h hc.1)]

theorem get?_append_one (l : List α) (x : α) (p : Nat) :
    (l ++ [x])[p]? = if p < l.length then l[p]? else if p = l.length then some x else none := by
  by_cases h : p < l.length
  · rw [ite_eq_left h, get?_append_left h]
  · rw [ite_eq_right h]
    by_cases e : p = l.length
    · rw [ite_eq_left e, e, get?_snoc_last]
    · rw [ite_eq_right e]
      apply get?_none
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- A part of a list. -/
theorem get?_slice (l : List α) (a b k : Nat) (hb : b ≤ l.length) :
    (l.slice a b)[k]? = if a + k < b then l[a + k]? else none := by
  by_cases h : a + k < b
  · rw [ite_eq_left h]
    exact List.getElem?_slice a b k l ⟨hb, h⟩
  · rw [ite_eq_right h]
    apply get?_none
    rw [List.slice_length]
    omega

/-- A list with a part of it written over. -/
theorem get?_setSlice (l s : List α) (a p : Nat) (h : a + s.length ≤ l.length) :
    (l.setSlice! a s)[p]? = if a ≤ p ∧ p < a + s.length then s[p - a]? else l[p]? := by
  by_cases hc : a ≤ p ∧ p < a + s.length
  · rw [ite_eq_left hc]
    exact List.setSlice!_getElem?_middle l s a p ⟨hc.1, by omega, by omega⟩
  · rw [ite_eq_right hc]
    exact List.setSlice!_getElem?_same l s a p (by omega)

theorem get?_replicate (x : α) : ∀ n k : Nat,
    (List.replicate n x)[k]? = if k < n then some x else none
  | 0, k => by
    rw [ite_eq_right (Nat.not_lt_zero k)]
    exact get?_none (by simp)
  | n + 1, 0 => by
    rw [ite_eq_left (Nat.succ_pos n)]
    rfl
  | n + 1, k + 1 => by
    show (x :: List.replicate n x)[k + 1]? = _
    rw [List.getElem?_cons_succ, get?_replicate x n k]
    by_cases h : k < n
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- A list made longer. -/
theorem get?_resize (l : List α) (n p : Nat) (x : α) (h : l.length ≤ n) :
    (l.resize n x)[p]? = if p < l.length then l[p]? else if p < n then some x else none := by
  have e : l.resize n x = l ++ List.replicate (n - l.length) x := by
    simp [List.resize, List.take_of_length_le h]
  rw [e]
  by_cases hp : p < l.length
  · rw [ite_eq_left hp, get?_append_left hp]
  · rw [ite_eq_right hp]
    obtain ⟨k, rfl⟩ : ∃ k, p = l.length + k := ⟨p - l.length, by omega⟩
    rw [get?_append_right]
    by_cases hk : l.length + k < n
    · rw [ite_eq_left hk, get?_replicate, ite_eq_left (by omega)]
    · rw [ite_eq_right hk, get?_replicate, ite_eq_right (by omega)]

/-- A list truncated by `resize`. -/
theorem resize_take (l : List α) (n : Nat) (x : α) (h : n ≤ l.length) :
    l.resize n x = l.take n := by
  simp [List.resize, Nat.sub_eq_zero_of_le h]

/-- The list `f 0, …, f (n - 1)`. -/
def tabulate (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => tabulate f n ++ [f n]

theorem length_tabulate (f : Nat → α) : ∀ n : Nat, (tabulate f n).length = n
  | 0 => rfl
  | n + 1 => by
    show (tabulate f n ++ [f n]).length = n + 1
    rw [List.length_append, length_tabulate f n]
    rfl

theorem get?_tabulate (f : Nat → α) : ∀ n i : Nat,
    (tabulate f n)[i]? = if i < n then some (f i) else none
  | 0, i => by
    rw [ite_eq_right (Nat.not_lt_zero i)]
    rfl
  | n + 1, i => by
    show (tabulate f n ++ [f n])[i]? = _
    rw [get?_append_one, length_tabulate]
    by_cases h : i < n
    · rw [ite_eq_left h, get?_tabulate f n i, ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]
      by_cases e : i = n
      · rw [ite_eq_left e, ite_eq_left (by omega), e]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

end Lists

/-! ## Words -/

/-- The number a kind is kept as: its tag, and for an item block `2 ^ 32`
times the slot of its item. -/
def kindCode : client_blocks.BlockKindCore → Nat
  | .Item s => s.val * 4294967296
  | .DeletedItem s => s.val * 4294967296 + 1
  | .Gc => 2
  | .Skip => 3

/-- The number a block is kept as: its clock, and `2 ^ 64` times its kind. -/
def wordCode (b : client_blocks.BlockRefCore) : Nat :=
  kindCode b.kind * 18446744073709551616 + b.clock.val

theorem kindCode_lt (k : client_blocks.BlockKindCore) : kindCode k < 18446744073709551616 := by
  cases k with
  | Item s =>
    simp only [kindCode]
    scalar_tac
  | DeletedItem s =>
    simp only [kindCode]
    scalar_tac
  | Gc => simp [kindCode]
  | Skip => simp [kindCode]

@[step]
theorem kind_code_spec (k : client_blocks.BlockKindCore) :
    client_blocks.kind_code k ⦃ c => c.val = kindCode k ⦄ := by
  unfold client_blocks.kind_code
  cases k with
  | Item slot =>
    simp only [client_blocks.SLOTS]
    step with UScalar.cast_inBounds_spec UScalarTy.U64 slot (by scalar_tac) as ⟨i, hi⟩
    step as ⟨c, hc⟩
    simp only [kindCode]
    scalar_tac
  | DeletedItem slot =>
    simp only [client_blocks.SLOTS]
    step with UScalar.cast_inBounds_spec UScalarTy.U64 slot (by scalar_tac) as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨c, hc⟩
    simp only [kindCode]
    scalar_tac
  | Gc => simp [spec_ok, kindCode]
  | Skip => simp [spec_ok, kindCode]

/-- `pack` answers the number of the block. -/
theorem pack_code (b : client_blocks.BlockRefCore) :
    client_blocks.pack b ⦃ w => w.val = wordCode b ⦄ := by
  unfold client_blocks.pack
  simp only [client_blocks.CLOCKS]
  have hk := kindCode_lt b.kind
  step as ⟨k, hk1⟩
  step with UScalar.cast_inBounds_spec UScalarTy.U128 k (by scalar_tac) as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with UScalar.cast_inBounds_spec UScalarTy.U128 b.clock (by scalar_tac) as ⟨i2, hi2⟩
  step as ⟨w, hw⟩
  simp only [wordCode]
  scalar_tac

/-- `clock_of` answers what is left of the word below `2 ^ 64`. -/
theorem clock_of_val (w : Std.U128) :
    client_blocks.clock_of w ⦃ c => c.val = w.val % 18446744073709551616 ⦄ := by
  unfold client_blocks.clock_of
  simp only [client_blocks.CLOCKS]
  step as ⟨i, hi⟩
  have hi' : i.val = w.val % 18446744073709551616 := by scalar_tac
  have hlt : i.val < 18446744073709551616 := by omega
  scalar_tac

/-- `kind_of` answers the kind whose number the word holds above `2 ^ 64`,
when it holds the number of a kind there; and a kind for every word. -/
theorem kind_of_val (w : Std.U128) :
    client_blocks.kind_of w ⦃ k =>
      ∀ k0 : client_blocks.BlockKindCore,
        w.val / 18446744073709551616 = kindCode k0 → k = k0 ⦄ := by
  unfold client_blocks.kind_of
  simp only [client_blocks.CLOCKS, client_blocks.SLOTS]
  step as ⟨i, hi⟩
  have hi' : i.val = w.val / 18446744073709551616 := by scalar_tac
  have hwb : w.val < 340282366920938463463374607431768211456 := by scalar_tac
  step with UScalar.cast_inBounds_spec UScalarTy.U64 i (by scalar_tac) as ⟨kind, hkind⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = kind.val / 4294967296 := by scalar_tac
  step with UScalar.cast_inBounds_spec UScalarTy.U32 i1 (by scalar_tac) as ⟨slot, hslot⟩
  step as ⟨tag, htag⟩
  have htag' : tag.val = kind.val % 4294967296 := by scalar_tac
  by_cases h0 : tag = 0#u64
  · have h0' : (tag = 0#u64) = True := eq_true h0
    simp only [h0', ↓reduceIte, spec_ok]
    have ht : tag.val = 0 := by scalar_tac
    intro k0 hk0
    cases k0 with
    | Item s =>
      simp only [kindCode] at hk0
      have e : slot = s := by
        apply UScalar.eq_of_val_eq
        scalar_tac
      rw [e]
    | DeletedItem s =>
      simp only [kindCode] at hk0
      exfalso
      omega
    | Gc =>
      simp only [kindCode] at hk0
      exfalso
      omega
    | Skip =>
      simp only [kindCode] at hk0
      exfalso
      omega
  · simp only [h0, ↓reduceIte]
    have ht0 : tag.val ≠ 0 := by scalar_tac
    by_cases h1 : tag = 1#u64
    · have h1' : (tag = 1#u64) = True := eq_true h1
      simp only [h1', ↓reduceIte, spec_ok]
      have ht : tag.val = 1 := by scalar_tac
      intro k0 hk0
      cases k0 with
      | Item s =>
        simp only [kindCode] at hk0
        exfalso
        omega
      | DeletedItem s =>
        simp only [kindCode] at hk0
        have e : slot = s := by
          apply UScalar.eq_of_val_eq
          scalar_tac
        rw [e]
      | Gc =>
        simp only [kindCode] at hk0
        exfalso
        omega
      | Skip =>
        simp only [kindCode] at hk0
        exfalso
        omega
    · simp only [h1, ↓reduceIte]
      have ht1 : tag.val ≠ 1 := by scalar_tac
      by_cases h2 : tag = 2#u64
      · have h2' : (tag = 2#u64) = True := eq_true h2
        simp only [h2', ↓reduceIte, spec_ok]
        have ht : tag.val = 2 := by scalar_tac
        intro k0 hk0
        cases k0 with
        | Item s =>
          simp only [kindCode] at hk0
          exfalso
          omega
        | DeletedItem s =>
          simp only [kindCode] at hk0
          exfalso
          omega
        | Gc => rfl
        | Skip =>
          simp only [kindCode] at hk0
          exfalso
          omega
      · simp only [h2, ↓reduceIte, spec_ok]
        have ht2 : tag.val ≠ 2 := by scalar_tac
        intro k0 hk0
        cases k0 with
        | Item s =>
          simp only [kindCode] at hk0
          exfalso
          omega
        | DeletedItem s =>
          simp only [kindCode] at hk0
          exfalso
          omega
        | Gc =>
          simp only [kindCode] at hk0
          exfalso
          omega
        | Skip => rfl

/-- The block a word is read as: what `unpack` answers. Every word is the
word of a block. -/
def blockOf (w : Std.U128) : client_blocks.BlockRefCore :=
  match (client_blocks.unpack w).match with
  | .ok b => b
  | _ => { clock := 0#u64, kind := client_blocks.BlockKindCore.Skip }

theorem blockOf_eq {w : Std.U128} {c : Std.U64} {k : client_blocks.BlockKindCore}
    (hc : client_blocks.clock_of w = ok c) (hk : client_blocks.kind_of w = ok k) :
    client_blocks.unpack w = ok { clock := c, kind := k } ∧
      blockOf w = { clock := c, kind := k } := by
  have h : client_blocks.unpack w = ok { clock := c, kind := k } := by
    simp [client_blocks.unpack, hc, hk]
  refine ⟨h, ?_⟩
  unfold blockOf
  rw [h, Result.match.ok]

/-- `clock_of`, `kind_of` and `unpack` answer the block of the word, its clock
and its kind. -/
theorem unpack_parts (w : Std.U128) :
    client_blocks.clock_of w = ok (blockOf w).clock ∧
      client_blocks.kind_of w = ok (blockOf w).kind ∧
      client_blocks.unpack w = ok (blockOf w) := by
  obtain ⟨c, hc, _⟩ := ok_of_spec (clock_of_val w)
  obtain ⟨k, hk, _⟩ := ok_of_spec (kind_of_val w)
  obtain ⟨h, hb⟩ := blockOf_eq hc hk
  rw [hb]
  exact ⟨hc, hk, h⟩

@[step]
theorem clock_of_spec (w : Std.U128) :
    client_blocks.clock_of w ⦃ c => c = (blockOf w).clock ⦄ := by
  rw [(unpack_parts w).1]
  exact (spec_ok _).mpr rfl

@[step]
theorem kind_of_spec (w : Std.U128) :
    client_blocks.kind_of w ⦃ k => k = (blockOf w).kind ⦄ := by
  rw [(unpack_parts w).2.1]
  exact (spec_ok _).mpr rfl

@[step]
theorem unpack_spec (w : Std.U128) :
    client_blocks.unpack w ⦃ b => b = blockOf w ⦄ := by
  rw [(unpack_parts w).2.2]
  exact (spec_ok _).mpr rfl

/-- A word that holds the number of a block is read as that block. -/
theorem blockOf_of_code {w : Std.U128} {b : client_blocks.BlockRefCore}
    (h : w.val = wordCode b) : blockOf w = b := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (clock_of_val w)
  obtain ⟨k, hk, hkv⟩ := ok_of_spec (kind_of_val w)
  have hkc := kindCode_lt b.kind
  have hcl : b.clock.val < 18446744073709551616 := by scalar_tac
  have e1 : c = b.clock := by
    apply UScalar.eq_of_val_eq
    rw [hcv, h]
    unfold wordCode
    omega
  have e2 : k = b.kind := by
    apply hkv b.kind
    rw [h]
    unfold wordCode
    omega
  rw [(blockOf_eq hc hk).2, e1, e2]

/-- `pack` answers a word that is read as the block: `unpack (pack b) = b`. -/
@[step]
theorem pack_spec (b : client_blocks.BlockRefCore) :
    client_blocks.pack b ⦃ w => blockOf w = b ⦄ :=
  spec_mono (pack_code b) (fun _ h => blockOf_of_code h)

/-- The block in a slot; the block of the word 0 past the last slot. -/
def blockAt (l : List Std.U128) (p : Nat) : client_blocks.BlockRefCore :=
  match l[p]? with
  | some w => blockOf w
  | none => blockOf 0#u128

theorem blockAt_of_get? {l : List Std.U128} {p : Nat} {w : Std.U128} (h : l[p]? = some w) :
    blockAt l p = blockOf w := by
  unfold blockAt
  rw [h]

theorem blockAt_congr {l l' : List Std.U128} {p q : Nat} (h : l[p]? = l'[q]?) :
    blockAt l p = blockAt l' q := by
  unfold blockAt
  rw [h]

/-! ## Bounds and clamping -/

@[step]
theorem at_most_spec (n most : Std.Usize) :
    client_blocks.at_most n most ⦃ r => r.val = min n.val most.val ⦄ := by
  unfold client_blocks.at_most
  by_cases h : n > most
  · simp only [h, ↓reduceIte, spec_ok]
    scalar_tac
  · simp only [h, ↓reduceIte, spec_ok]
    scalar_tac

@[step]
theorem eff_len_spec (chunk : Slice Std.U128) :
    client_blocks.eff_len chunk ⦃ r => r.val = min chunk.val.length 256 ⦄ := by
  unfold client_blocks.eff_len
  simp only [client_blocks.CHUNK_CAP]
  step as ⟨r, hr⟩
  rw [Slice.len_val] at hr
  scalar_tac

/-! ## The chunked timeline model -/

/-- Effective words of one chunk, clamped to `CHUNK_CAP` (256). -/
def chunkWords (v : alloc.vec.Vec Std.U128) : List Std.U128 := v.val.take 256

/-- Concatenation of all chunks' effective words. -/
def allWords (chunks : List (alloc.vec.Vec Std.U128)) : List Std.U128 :=
  chunks.flatMap chunkWords

/-- Words of a timeline, capped at `MAX_BLOCKS` (4,294,967,295). -/
def wordsOf (cb : client_blocks.ClientBlocksCore) : List Std.U128 :=
  (allWords cb.chunks.val).take 4294967295

/-- The blocks of a timeline, in the order of their clocks. Total on every
value of the fields: no representation invariant is needed. -/
def blocksOf (cb : client_blocks.ClientBlocksCore) : List client_blocks.BlockRefCore :=
  (wordsOf cb).map blockOf

/-- Total effective words strictly before chunk `k`. -/
def prefixLen (chunks : List (alloc.vec.Vec Std.U128)) (k : Nat) : Nat :=
  (allWords (chunks.take k)).length

theorem length_chunkWords (v : alloc.vec.Vec Std.U128) :
    (chunkWords v).length = min v.val.length 256 := by
  simp [chunkWords, Nat.min_comm]

theorem length_chunkWords_le (v : alloc.vec.Vec Std.U128) :
    (chunkWords v).length ≤ 256 := by
  rw [length_chunkWords]
  omega

theorem get?_take_ge {α : Type} (l : List α) {n i : Nat} (h : n ≤ i) :
    (l.take n)[i]? = none :=
  get?_none (by rw [List.length_take]; omega)

theorem get?_chunkWords (v : alloc.vec.Vec Std.U128) (o : Nat) :
    (chunkWords v)[o]? = if o < 256 then v.val[o]? else none := by
  unfold chunkWords
  by_cases h : o < 256
  · rw [ite_eq_left h, List.getElem?_take_of_lt h]
  · rw [ite_eq_right h, get?_take_ge _ (by omega)]

theorem get?_chunkWords_lt {v : alloc.vec.Vec Std.U128} {o : Nat}
    (h : o < (chunkWords v).length) :
    (chunkWords v)[o]? = v.val[o]? := by
  have h256 : o < 256 := Nat.lt_of_lt_of_le h (length_chunkWords_le v)
  rw [get?_chunkWords, ite_eq_left h256]

theorem allWords_nil : allWords [] = [] := rfl

theorem allWords_cons (v : alloc.vec.Vec Std.U128) (rest : List (alloc.vec.Vec Std.U128)) :
    allWords (v :: rest) = chunkWords v ++ allWords rest := rfl

theorem allWords_append (a b : List (alloc.vec.Vec Std.U128)) :
    allWords (a ++ b) = allWords a ++ allWords b := by
  simp [allWords, List.flatMap_append]

theorem length_allWords_append (a b : List (alloc.vec.Vec Std.U128)) :
    (allWords (a ++ b)).length = (allWords a).length + (allWords b).length := by
  rw [allWords_append, List.length_append]

theorem allWords_split (chunks : List (alloc.vec.Vec Std.U128)) (k : Nat) :
    allWords chunks = allWords (chunks.take k) ++ allWords (chunks.drop k) := by
  rw [← allWords_append, List.take_append_drop]

theorem allWords_split_at {chunks : List (alloc.vec.Vec Std.U128)} {c : Nat}
    {v : alloc.vec.Vec Std.U128} (hc : chunks[c]? = some v) :
    allWords chunks =
      allWords (chunks.take c) ++ chunkWords v ++ allWords (chunks.drop (c + 1)) := by
  have hlt : c < chunks.length := get?_lt hc
  have hdrop : chunks.drop c = v :: chunks.drop (c + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    have hv : chunks[c] = v := by
      have := List.getElem?_eq_getElem hlt
      rw [hc] at this
      exact Option.some.inj this.symm
    rw [hv]
  rw [allWords_split chunks c, hdrop, allWords_cons, List.append_assoc]

theorem prefixLen_zero (chunks : List (alloc.vec.Vec Std.U128)) :
    prefixLen chunks 0 = 0 := rfl

theorem prefixLen_all (chunks : List (alloc.vec.Vec Std.U128)) {k : Nat}
    (hk : chunks.length ≤ k) :
    prefixLen chunks k = (allWords chunks).length := by
  unfold prefixLen
  rw [List.take_of_length_le hk]

theorem prefixLen_succ {chunks : List (alloc.vec.Vec Std.U128)} {c : Nat}
    {v : alloc.vec.Vec Std.U128} (hc : chunks[c]? = some v) :
    prefixLen chunks (c + 1) = prefixLen chunks c + (chunkWords v).length := by
  unfold prefixLen
  rw [take_succ_get hc, length_allWords_append]
  simp [allWords]

theorem prefixLen_le_mul : ∀ (chunks : List (alloc.vec.Vec Std.U128)) (k : Nat),
    prefixLen chunks k ≤ k * 256
  | chunks, 0 => by simp [prefixLen_zero]
  | chunks, k + 1 => by
    have ih := prefixLen_le_mul chunks k
    by_cases hk : k < chunks.length
    · obtain ⟨v, hv⟩ := get?_some hk
      rw [prefixLen_succ hv]
      have hle := length_chunkWords_le v
      omega
    · have hge : chunks.length ≤ k := Nat.le_of_not_lt hk
      have e1 : prefixLen chunks (k + 1) = (allWords chunks).length :=
        prefixLen_all chunks (by omega)
      have e2 : prefixLen chunks k = (allWords chunks).length :=
        prefixLen_all chunks hge
      omega

theorem prefixLen_mono (chunks : List (alloc.vec.Vec Std.U128)) {a b : Nat} (hab : a ≤ b) :
    prefixLen chunks a ≤ prefixLen chunks b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases e : a = b + 1
    · rw [e]
    · have hle : a ≤ b := by omega
      have h1 := ih hle
      by_cases hb : b < chunks.length
      · obtain ⟨v, hv⟩ := get?_some hb
        rw [prefixLen_succ hv]
        omega
      · rw [prefixLen_all chunks (by omega : chunks.length ≤ b + 1),
            ← prefixLen_all chunks (Nat.le_of_not_lt hb)]
        exact h1

theorem prefixLen_le_allWords (chunks : List (alloc.vec.Vec Std.U128)) (k : Nat) :
    prefixLen chunks k ≤ (allWords chunks).length := by
  have h := allWords_split chunks k
  have hl : (allWords chunks).length =
      (allWords (chunks.take k)).length + (allWords (chunks.drop k)).length := by
    rw [h, List.length_append]
  unfold prefixLen
  omega

theorem prefixLen_eq_between {chunks : List (alloc.vec.Vec Std.U128)} {a b : Nat}
    (hab : a ≤ b)
    (hemp : ∀ k, a ≤ k → k < b → ∀ v, chunks[k]? = some v → (chunkWords v).length = 0) :
    prefixLen chunks a = prefixLen chunks b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases e : a = b + 1
    · rw [e]
    · have h1 := ih (by omega) (fun k hk1 hk2 => hemp k hk1 (by omega))
      by_cases hb : b < chunks.length
      · obtain ⟨v, hv⟩ := get?_some hb
        rw [prefixLen_succ hv, hemp b (by omega) (by omega) v hv, Nat.add_zero]
        exact h1
      · rw [prefixLen_all chunks (by omega : chunks.length ≤ b + 1),
            ← prefixLen_all chunks (Nat.le_of_not_lt hb)]
        exact h1

theorem get?_allWords_at {chunks : List (alloc.vec.Vec Std.U128)} {c o : Nat}
    {v : alloc.vec.Vec Std.U128} (hc : chunks[c]? = some v) (ho : o < (chunkWords v).length) :
    (allWords chunks)[prefixLen chunks c + o]? = v.val[o]? := by
  rw [allWords_split_at hc, List.append_assoc]
  unfold prefixLen
  rw [get?_append_right, get?_append_left ho, get?_chunkWords_lt ho]

theorem get?_allWords_at_some {chunks : List (alloc.vec.Vec Std.U128)} {c o : Nat}
    {v : alloc.vec.Vec Std.U128} {w : Std.U128} (hc : chunks[c]? = some v)
    (ho : o < (chunkWords v).length) (hw : v.val[o]? = some w) :
    (allWords chunks)[prefixLen chunks c + o]? = some w := by
  rw [get?_allWords_at hc ho, hw]

theorem length_wordsOf (cb : client_blocks.ClientBlocksCore) :
    (wordsOf cb).length = min (allWords cb.chunks.val).length 4294967295 := by
  simp [wordsOf, Nat.min_comm]

theorem length_blocksOf (cb : client_blocks.ClientBlocksCore) :
    (blocksOf cb).length = min (allWords cb.chunks.val).length 4294967295 := by
  simp [blocksOf, length_wordsOf]

theorem length_blocksOf_le (cb : client_blocks.ClientBlocksCore) :
    (blocksOf cb).length ≤ 4294967295 := by
  rw [length_blocksOf]
  omega

theorem get?_wordsOf (cb : client_blocks.ClientBlocksCore) (i : Nat) :
    (wordsOf cb)[i]? = if i < 4294967295 then (allWords cb.chunks.val)[i]? else none := by
  unfold wordsOf
  by_cases h : i < 4294967295
  · rw [ite_eq_left h, List.getElem?_take_of_lt h]
  · rw [ite_eq_right h, get?_take_ge _ (by omega)]

theorem get?_blocksOf (cb : client_blocks.ClientBlocksCore) (i : Nat) :
    (blocksOf cb)[i]? = ((wordsOf cb)[i]?).map blockOf := by
  simp [blocksOf]

theorem get?_blocksOf_at {cb : client_blocks.ClientBlocksCore} {c o : Nat}
    {v : alloc.vec.Vec Std.U128} {w : Std.U128} (hc : cb.chunks.val[c]? = some v)
    (ho : o < (chunkWords v).length) (hcap : prefixLen cb.chunks.val c + o < 4294967295)
    (hw : v.val[o]? = some w) :
    (blocksOf cb)[prefixLen cb.chunks.val c + o]? = some (blockOf w) := by
  rw [get?_blocksOf, get?_wordsOf, ite_eq_left hcap, get?_allWords_at_some hc ho hw]
  rfl

/-- Every index `< (allWords chunks).length` lies in some chunk `(c, o)`. -/
theorem exists_chunk_of_allWords :
    ∀ (chunks : List (alloc.vec.Vec Std.U128)) (i : Nat), i < (allWords chunks).length →
      ∃ c o v, chunks[c]? = some v ∧ o < (chunkWords v).length ∧ prefixLen chunks c + o = i
  | [], i, hi => by simp [allWords] at hi
  | v :: rest, i, hi => by
    rw [allWords_cons, List.length_append] at hi
    by_cases h : i < (chunkWords v).length
    · exact ⟨0, i, v, rfl, h, by simp [prefixLen_zero]⟩
    · obtain ⟨c, o, w, hcw, ho, hidx⟩ :=
        exists_chunk_of_allWords rest (i - (chunkWords v).length) (by omega)
      refine ⟨c + 1, o, w, hcw, ho, ?_⟩
      show (allWords ((v :: rest).take (c + 1))).length + o = i
      rw [List.take_succ_cons, allWords_cons, List.length_append]
      unfold prefixLen at hidx
      omega

theorem allWords_chunk_idx_lt {chunks : List (alloc.vec.Vec Std.U128)} {c1 o1 c2 o2 : Nat}
    {v1 v2 : alloc.vec.Vec Std.U128} (hc1 : chunks[c1]? = some v1) (_hc2 : chunks[c2]? = some v2)
    (ho1 : o1 < (chunkWords v1).length) (hlt : c1 < c2) :
    prefixLen chunks c1 + o1 < prefixLen chunks c2 + o2 := by
  have h1 := prefixLen_succ hc1
  have h2 := prefixLen_mono chunks (by omega : c1 + 1 ≤ c2)
  omega

theorem allWords_of_empty_chunks {chunks : List (alloc.vec.Vec Std.U128)}
    (h : ∀ (c : Nat) (v : alloc.vec.Vec Std.U128), chunks[c]? = some v → (chunkWords v).length = 0) :
    allWords chunks = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [← prefixLen_all chunks (Nat.le_refl _),
      ← prefixLen_eq_between (Nat.zero_le chunks.length) (fun k _ _ v hv => h k v hv),
      prefixLen_zero]

/-! ## A run of words moved by one slot -/

theorem slide_up_loop_spec (s0 s : Slice Std.U128) (j : Std.Usize)
    (hinv : s.val.length = s0.val.length ∧ j.val < s0.val.length ∧
      ∀ p : Nat, s.val[p]? =
        if j.val < p ∧ p < s0.val.length then s0.val[p - 1]? else s0.val[p]?) :
    client_blocks.slide_up_loop s j ⦃ r =>
      r.val.length = s0.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if 0 < p ∧ p < s0.val.length then s0.val[p - 1]? else s0.val[p]? ⦄ := by
  unfold client_blocks.slide_up_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Slice Std.U128 × Std.Usize) => k.val)
    (fun ((w, k) : Slice Std.U128 × Std.Usize) =>
      w.val.length = s0.val.length ∧ k.val < s0.val.length ∧
      ∀ p : Nat, w.val[p]? =
        if k.val < p ∧ p < s0.val.length then s0.val[p - 1]? else s0.val[p]?)
    (fun (r : Slice Std.U128) => r.val.length = s0.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if 0 < p ∧ p < s0.val.length then s0.val[p - 1]? else s0.val[p]?)
    _ (s, j) ?_ hinv
  intro ⟨w, k⟩ ⟨hwl, hk, hw⟩
  unfold client_blocks.slide_up_loop.body
  simp only
  by_cases hpos : k > 0#usize
  · simp only [hpos, ↓reduceIte]
    have hkv : 0 < k.val := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = k.val - 1 := by scalar_tac
    have hil : i.val < w.val.length := by omega
    step as ⟨x, hx⟩
    have hxg : w.val[i.val]? = some x := get?_at hil hx
    have hkl : k.val < w.val.length := by omega
    step as ⟨w1, hw1⟩
    have hset : w1.val = w.val.set k.val x := by
      rw [hw1]
      simp
    refine ⟨?_, by omega, ?_, by omega⟩
    · rw [hset, List.length_set]
      exact hwl
    · intro p
      rw [hset, get?_set, hiv]
      by_cases hp : p = k.val
      · rw [ite_eq_left ⟨hp, hkl⟩, ite_eq_left ⟨by omega, by omega⟩, hp]
        have hsrc := hw i.val
        rw [ite_eq_right (by omega), hxg] at hsrc
        rw [hsrc, hiv]
      · rw [ite_eq_right (fun hc => hp hc.1), hw p]
        by_cases hc : k.val < p ∧ p < s0.val.length
        · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · simp only [hpos, ↓reduceIte, spec_ok]
    have hk0 : k.val = 0 := by scalar_tac
    refine ⟨hwl, ?_⟩
    intro p
    rw [hw p, hk0]

/-- `slide_up`: every word but the first is the word that was before it. -/
@[step]
theorem slide_up_spec (s : Slice Std.U128) :
    client_blocks.slide_up s ⦃ r =>
      r.val.length = s.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if 0 < p ∧ p < s.val.length then s.val[p - 1]? else s.val[p]? ⦄ := by
  unfold client_blocks.slide_up
  step as ⟨b, hb⟩
  by_cases he : s.val.length = 0
  · have hbt : b = true := Eq.mpr hb he
    simp only [hbt, ↓reduceIte, spec_ok]
    refine ⟨trivial, ?_⟩
    intro p
    rw [ite_eq_right (by omega)]
  · have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (Eq.mp hb rfl) he
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    step as ⟨j, hj⟩
    have hjv : j.val = s.val.length - 1 := by scalar_tac
    refine slide_up_loop_spec s s j ⟨rfl, by omega, ?_⟩
    intro p
    rw [ite_eq_right (by omega)]

theorem slide_down_loop_spec (s0 s : Slice Std.U128) (stop i : Std.Usize)
    (hstop : stop.val + 1 = s0.val.length)
    (hinv : s.val.length = s0.val.length ∧ i.val ≤ stop.val ∧
      ∀ p : Nat, s.val[p]? = if p < i.val then s0.val[p + 1]? else s0.val[p]?) :
    client_blocks.slide_down_loop s stop i ⦃ r =>
      r.val.length = s0.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if p + 1 < s0.val.length then s0.val[p + 1]? else s0.val[p]? ⦄ := by
  unfold client_blocks.slide_down_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Slice Std.U128 × Std.Usize) => stop.val - k.val)
    (fun ((w, k) : Slice Std.U128 × Std.Usize) =>
      w.val.length = s0.val.length ∧ k.val ≤ stop.val ∧
      ∀ p : Nat, w.val[p]? = if p < k.val then s0.val[p + 1]? else s0.val[p]?)
    (fun (r : Slice Std.U128) => r.val.length = s0.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if p + 1 < s0.val.length then s0.val[p + 1]? else s0.val[p]?)
    _ (s, i) ?_ hinv
  intro ⟨w, k⟩ ⟨hwl, hk, hw⟩
  unfold client_blocks.slide_down_loop.body
  simp only
  by_cases hlt : k < stop
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < stop.val := by scalar_tac
    step as ⟨k1, hk1⟩
    have hk1v : k1.val = k.val + 1 := by scalar_tac
    have hk1l : k1.val < w.val.length := by omega
    step as ⟨x, hx⟩
    have hxg : w.val[k1.val]? = some x := get?_at hk1l hx
    have hkl : k.val < w.val.length := by omega
    step as ⟨w1, hw1⟩
    have hset : w1.val = w.val.set k.val x := by
      rw [hw1]
      simp
    refine ⟨?_, by omega, ?_, by omega⟩
    · rw [hset, List.length_set]
      exact hwl
    · intro p
      rw [hset, get?_set, hk1v]
      by_cases hp : p = k.val
      · rw [ite_eq_left ⟨hp, hkl⟩, ite_eq_left (by omega), hp]
        have hsrc := hw k1.val
        rw [ite_eq_right (by omega), hxg] at hsrc
        rw [hsrc, hk1v]
      · rw [ite_eq_right (fun hc => hp hc.1), hw p]
        by_cases hc : p < k.val
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hks : k.val = stop.val := by scalar_tac
    refine ⟨hwl, ?_⟩
    intro p
    rw [hw p, hks]
    by_cases hc : p < stop.val
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- `slide_down`: every word but the last is the word that was after it. -/
@[step]
theorem slide_down_spec (s : Slice Std.U128) :
    client_blocks.slide_down s ⦃ r =>
      r.val.length = s.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if p + 1 < s.val.length then s.val[p + 1]? else s.val[p]? ⦄ := by
  unfold client_blocks.slide_down
  step as ⟨b, hb⟩
  by_cases he : s.val.length = 0
  · have hbt : b = true := Eq.mpr hb he
    simp only [hbt, ↓reduceIte, spec_ok]
    refine ⟨trivial, ?_⟩
    intro p
    rw [ite_eq_right (by omega)]
  · have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (Eq.mp hb rfl) he
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    step as ⟨stop, hstop⟩
    have hsv : stop.val + 1 = s.val.length := by scalar_tac
    refine slide_down_loop_spec s s stop 0#usize hsv ⟨rfl, by scalar_tac, ?_⟩
    intro p
    rw [ite_eq_right (by scalar_tac)]

/-! ## The tag of a kind -/

/-- The tag of a kind: one number a kind of block. -/
def tagOfKind : client_blocks.BlockKindCore → Nat
  | .Item _ => 0
  | .DeletedItem _ => 1
  | .Gc => 2
  | .Skip => 3

/-- The tag a word keeps the kind of its block under: every tag above 2 is
the tag of a gap. -/
def wordTag (w : Std.U128) : Nat := min (w.val / 18446744073709551616 % 4294967296) 3

theorem kind_of_tag (w : Std.U128) :
    client_blocks.kind_of w ⦃ k => tagOfKind k = wordTag w ⦄ := by
  unfold client_blocks.kind_of
  simp only [client_blocks.CLOCKS, client_blocks.SLOTS]
  step as ⟨i, hi⟩
  have hi' : i.val = w.val / 18446744073709551616 := by scalar_tac
  have hwb : w.val < 340282366920938463463374607431768211456 := by scalar_tac
  step with UScalar.cast_inBounds_spec UScalarTy.U64 i (by scalar_tac) as ⟨kind, hkind⟩
  have hkv : kind.val = w.val / 18446744073709551616 := by scalar_tac
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = kind.val / 4294967296 := by scalar_tac
  step with UScalar.cast_inBounds_spec UScalarTy.U32 i1 (by scalar_tac) as ⟨slot, hslot⟩
  step as ⟨tag, htag⟩
  have htag' : tag.val = kind.val % 4294967296 := by scalar_tac
  unfold wordTag
  by_cases h0 : tag = 0#u64
  · have h0' : (tag = 0#u64) = True := eq_true h0
    simp only [h0', ↓reduceIte, spec_ok]
    have ht : tag.val = 0 := by scalar_tac
    show (0 : Nat) = _
    omega
  · simp only [h0, ↓reduceIte]
    have ht0 : tag.val ≠ 0 := by scalar_tac
    by_cases h1 : tag = 1#u64
    · have h1' : (tag = 1#u64) = True := eq_true h1
      simp only [h1', ↓reduceIte, spec_ok]
      have ht : tag.val = 1 := by scalar_tac
      show (1 : Nat) = _
      omega
    · simp only [h1, ↓reduceIte]
      have ht1 : tag.val ≠ 1 := by scalar_tac
      by_cases h2 : tag = 2#u64
      · have h2' : (tag = 2#u64) = True := eq_true h2
        simp only [h2', ↓reduceIte, spec_ok]
        have ht : tag.val = 2 := by scalar_tac
        show (2 : Nat) = _
        omega
      · simp only [h2, ↓reduceIte, spec_ok]
        have ht2 : tag.val ≠ 2 := by scalar_tac
        show (3 : Nat) = _
        omega

/-- The tag of the kind a word reads as is the tag the word keeps. -/
theorem wordTag_eq (w : Std.U128) : tagOfKind (blockOf w).kind = wordTag w := by
  obtain ⟨k, hk, hkt⟩ := ok_of_spec (kind_of_tag w)
  have h := (unpack_parts w).2.1
  rw [hk] at h
  have e : k = (blockOf w).kind := by simpa using h
  rw [← e]
  exact hkt

@[step]
theorem tag_of_spec (w : Std.U128) :
    client_blocks.tag_of w ⦃ t => t.val = tagOfKind (blockOf w).kind ⦄ := by
  rw [wordTag_eq]
  unfold client_blocks.tag_of wordTag
  simp only [client_blocks.CLOCKS, client_blocks.SLOTS]
  step as ⟨i, hi⟩
  have hi' : i.val = w.val / 18446744073709551616 := by scalar_tac
  have hwb : w.val < 340282366920938463463374607431768211456 := by scalar_tac
  step with UScalar.cast_inBounds_spec UScalarTy.U64 i (by scalar_tac) as ⟨kind, hkind⟩
  have hkv : kind.val = w.val / 18446744073709551616 := by scalar_tac
  step as ⟨tag, htag⟩
  have htag' : tag.val = kind.val % 4294967296 := by scalar_tac
  by_cases h3 : tag > 3#u64
  · simp only [h3, ↓reduceIte, spec_ok]
    have ht : 3 < tag.val := by scalar_tac
    scalar_tac
  · simp only [h3, ↓reduceIte, spec_ok]
    have ht : tag.val ≤ 3 := by scalar_tac
    scalar_tac

/-- `deleted_word`: whether the block of a word is anything but a live item. -/
@[step]
theorem deleted_word_spec (w : Std.U128) :
    client_blocks.deleted_word w ⦃ r =>
      (r = true ↔ tagOfKind (blockOf w).kind ≠ 0) ⦄ := by
  unfold client_blocks.deleted_word
  step as ⟨i, hi⟩
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h hc
    apply h
    apply UScalar.eq_of_val_eq
    rw [hi, hc]
    scalar_tac
  · intro h hc
    apply h
    rw [← hi, hc]
    scalar_tac

theorem same_kind_slice_loop_spec (words : Slice Std.U128) (tag : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ words.val.length) :
    client_blocks.same_kind_slice_loop words tag i ⦃ r =>
      r = true ↔ ∀ j, i.val ≤ j → j < words.val.length →
        ∀ w, words.val[j]? = some w → tagOfKind (blockOf w).kind = tag.val ⦄ := by
  unfold client_blocks.same_kind_slice_loop
  refine loop.spec_decr_nat
    (fun (k : Std.Usize) => words.val.length - k.val)
    (fun (k : Std.Usize) =>
      i.val ≤ k.val ∧ k.val ≤ words.val.length ∧
      ∀ j, i.val ≤ j → j < k.val → ∀ w, words.val[j]? = some w →
        tagOfKind (blockOf w).kind = tag.val)
    (fun (r : Bool) =>
      r = true ↔ ∀ j, i.val ≤ j → j < words.val.length →
        ∀ w, words.val[j]? = some w → tagOfKind (blockOf w).kind = tag.val)
    _ i ?_ ⟨Nat.le_refl _, hi, fun _ h1 h2 => by omega⟩
  intro k ⟨hik, hkl, hprev⟩
  unfold client_blocks.same_kind_slice_loop.body
  simp only
  by_cases hlt : k < Slice.len words
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < words.val.length := by
      have := Slice.len_val words
      scalar_tac
    step as ⟨w, hw⟩
    have hgw : words.val[k.val]? = some w := get?_at hkv hw
    step as ⟨t, ht⟩
    by_cases hne : (t != tag) = true
    · rw [ite_eq_left hne]
      simp only [spec_ok]
      have htne : t.val ≠ tag.val := by
        intro hc
        have heq : t = tag := UScalar.eq_of_val_eq hc
        simp [heq] at hne
      constructor
      · intro hc; cases hc
      · intro hall
        exact absurd (hall k.val hik hkv w hgw) (by rw [← ht]; exact htne)
    · rw [ite_eq_right hne]
      have hteq : t.val = tag.val := by simpa using hne
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj1 hj2 w' hw'
      by_cases ej : j = k.val
      · rw [ej, hgw] at hw'
        cases hw'
        rw [← ht, hteq]
      · exact hprev j hj1 (by scalar_tac) w' hw'
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = words.val.length := by
      have := Slice.len_val words
      scalar_tac
    constructor
    · intro _ j hj1 hj2 w hw
      exact hprev j hj1 (by omega) w hw
    · intro _; trivial

@[step]
theorem same_kind_slice_spec (words : Slice Std.U128) (tag : Std.U64) :
    client_blocks.same_kind_slice words tag ⦃ r =>
      r = true ↔ ∀ j, j < words.val.length →
        ∀ w, words.val[j]? = some w → tagOfKind (blockOf w).kind = tag.val ⦄ := by
  unfold client_blocks.same_kind_slice
  refine spec_mono (same_kind_slice_loop_spec words tag 0#usize (by scalar_tac)) ?_
  intro r hr
  rw [hr]
  constructor
  · intro h j hj w hw
    exact h j (by scalar_tac) hj w hw
  · intro h j _ hj w hw
    exact h j hj w hw

theorem same_kind_chunks_loop_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (to_ : Std.Usize) (tag : Std.U64) (c : Std.Usize)
    (hcb : c.val ≤ to_.val) (htb : to_.val ≤ chunks.val.length) :
    client_blocks.same_kind_chunks_loop chunks to_ tag c ⦃ r =>
      r = true ↔ ∀ k, c.val ≤ k → k < to_.val →
        ∀ v, chunks.val[k]? = some v →
        ∀ o, o < (chunkWords v).length →
        ∀ w, v.val[o]? = some w → tagOfKind (blockOf w).kind = tag.val ⦄ := by
  unfold client_blocks.same_kind_chunks_loop
  refine loop.spec_decr_nat
    (fun (k : Std.Usize) => to_.val - k.val)
    (fun (k : Std.Usize) =>
      c.val ≤ k.val ∧ k.val ≤ to_.val ∧
      ∀ j, c.val ≤ j → j < k.val → ∀ v, chunks.val[j]? = some v →
        ∀ o, o < (chunkWords v).length → ∀ w, v.val[o]? = some w →
        tagOfKind (blockOf w).kind = tag.val)
    (fun (r : Bool) =>
      r = true ↔ ∀ j, c.val ≤ j → j < to_.val → ∀ v, chunks.val[j]? = some v →
        ∀ o, o < (chunkWords v).length → ∀ w, v.val[o]? = some w →
        tagOfKind (blockOf w).kind = tag.val)
    _ c ?_ ⟨Nat.le_refl _, hcb, fun _ h1 h2 => by omega⟩
  intro k ⟨hck, hkt, hprev⟩
  unfold client_blocks.same_kind_chunks_loop.body
  simp only
  by_cases hlt : k < to_
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : chunks.val[k.val]? = some v := get?_at hkv hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by
      rw [length_chunkWords]; simpa using hclen
    have hclle : clen.val ≤ v.val.length := by
      have := length_chunkWords v; omega
    step as ⟨s1, hs1⟩
    have hs1v : s1.val = v.val.slice 0 clen.val := by
      simpa using hs1
    have hs1len : s1.val.length = (chunkWords v).length := by
      rw [hs1v, List.slice_length]; omega
    step as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      have hcur := hb.mp hbt
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj1 hj2 v' hv' o ho w hw
      by_cases ej : j = k.val
      · rw [ej, hgv] at hv'
        cases hv'
        have hs1g : s1.val[o]? = some w := by
          rw [hs1v, get?_slice v.val 0 clen.val o hclle, ite_eq_left (by omega)]
          simpa using hw
        exact hcur o (by omega) w hs1g
      · exact hprev j hj1 (by scalar_tac) v' hv' o ho w hw
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro hc; cases hc
      · intro hall
        apply hbt
        apply hb.mpr
        intro o ho w hw
        rw [hs1v, get?_slice v.val 0 clen.val o hclle, ite_eq_left (by omega)] at hw
        simp only [Nat.zero_add] at hw
        exact hall k.val hck (by scalar_tac) v hgv o (by omega) w hw
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = to_.val := by scalar_tac
    constructor
    · intro _ j hj1 hj2
      exact hprev j hj1 (by omega)
    · intro _; trivial

@[step]
theorem same_kind_chunks_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (from_ to_ : Std.Usize) (tag : Std.U64)
    (hft : from_.val ≤ to_.val) (htb : to_.val ≤ chunks.val.length) :
    client_blocks.same_kind_chunks chunks from_ to_ tag ⦃ r =>
      r = true ↔ ∀ k, from_.val ≤ k → k < to_.val →
        ∀ v, chunks.val[k]? = some v →
        ∀ o, o < (chunkWords v).length →
        ∀ w, v.val[o]? = some w → tagOfKind (blockOf w).kind = tag.val ⦄ :=
  same_kind_chunks_loop_spec chunks to_ tag from_ hft htb

/-! ## Non-empty chunk scans and prefix sums -/

theorem next_non_empty_loop_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (limit i : Std.Usize) (hil : i.val ≤ limit.val) (hlb : limit.val ≤ chunks.val.length) :
    client_blocks.next_non_empty_loop chunks limit i ⦃ o =>
      (o = none ∧ ∀ k, i.val ≤ k → k < limit.val →
        ∀ v, chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
      (∃ c v, o = some c ∧ i.val ≤ c.val ∧ c.val < limit.val ∧
        chunks.val[c.val]? = some v ∧ 0 < (chunkWords v).length ∧
        ∀ k, i.val ≤ k → k < c.val →
          ∀ v', chunks.val[k]? = some v' → (chunkWords v').length = 0) ⦄ := by
  unfold client_blocks.next_non_empty_loop
  refine loop.spec_decr_nat
    (fun (k : Std.Usize) => limit.val - k.val)
    (fun (k : Std.Usize) =>
      i.val ≤ k.val ∧ k.val ≤ limit.val ∧
      ∀ j, i.val ≤ j → j < k.val → ∀ v, chunks.val[j]? = some v → (chunkWords v).length = 0)
    (fun (o : Option Std.Usize) =>
      (o = none ∧ ∀ k, i.val ≤ k → k < limit.val →
        ∀ v, chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
      (∃ c v, o = some c ∧ i.val ≤ c.val ∧ c.val < limit.val ∧
        chunks.val[c.val]? = some v ∧ 0 < (chunkWords v).length ∧
        ∀ k, i.val ≤ k → k < c.val →
          ∀ v', chunks.val[k]? = some v' → (chunkWords v').length = 0))
    _ i ?_ ⟨Nat.le_refl _, hil, fun _ h1 h2 => by omega⟩
  intro k ⟨hik, hkl, hprev⟩
  unfold client_blocks.next_non_empty_loop.body
  simp only
  by_cases hlt : k < limit
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : chunks.val[k.val]? = some v := get?_at hkv hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    by_cases hpos : clen > 0#usize
    · simp only [hpos, ↓reduceIte, spec_ok]
      right
      exact ⟨k, v, rfl, hik, by scalar_tac, hgv, by scalar_tac, hprev⟩
    · simp only [hpos, ↓reduceIte]
      have hz : (chunkWords v).length = 0 := by scalar_tac
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj1 hj2 v' hv'
      by_cases ej : j = k.val
      · rw [ej, hgv] at hv'; cases hv'; exact hz
      · exact hprev j hj1 (by scalar_tac) v' hv'
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = limit.val := by scalar_tac
    left
    exact ⟨trivial, fun j hj1 hj2 => hprev j hj1 (by omega)⟩

@[step]
theorem next_non_empty_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (from_ limit : Std.Usize) (hfl : from_.val ≤ limit.val) (hlb : limit.val ≤ chunks.val.length) :
    client_blocks.next_non_empty chunks from_ limit ⦃ o =>
      (o = none ∧ ∀ k, from_.val ≤ k → k < limit.val →
        ∀ v, chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
      (∃ c v, o = some c ∧ from_.val ≤ c.val ∧ c.val < limit.val ∧
        chunks.val[c.val]? = some v ∧ 0 < (chunkWords v).length ∧
        ∀ k, from_.val ≤ k → k < c.val →
          ∀ v', chunks.val[k]? = some v' → (chunkWords v').length = 0) ⦄ :=
  next_non_empty_loop_spec chunks limit from_ hfl hlb

theorem prev_non_empty_loop_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (limit : Std.Usize) (hlb : limit.val ≤ chunks.val.length) :
    client_blocks.prev_non_empty_loop chunks limit ⦃ o =>
      (o = none ∧ ∀ k, k < limit.val →
        ∀ v, chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
      (∃ c v, o = some c ∧ c.val < limit.val ∧
        chunks.val[c.val]? = some v ∧ 0 < (chunkWords v).length ∧
        ∀ k, c.val < k → k < limit.val →
          ∀ v', chunks.val[k]? = some v' → (chunkWords v').length = 0) ⦄ := by
  unfold client_blocks.prev_non_empty_loop
  refine loop.spec_decr_nat
    (fun (k : Std.Usize) => k.val)
    (fun (k : Std.Usize) =>
      k.val ≤ limit.val ∧
      ∀ j, k.val ≤ j → j < limit.val → ∀ v, chunks.val[j]? = some v → (chunkWords v).length = 0)
    (fun (o : Option Std.Usize) =>
      (o = none ∧ ∀ k, k < limit.val →
        ∀ v, chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
      (∃ c v, o = some c ∧ c.val < limit.val ∧
        chunks.val[c.val]? = some v ∧ 0 < (chunkWords v).length ∧
        ∀ k, c.val < k → k < limit.val →
          ∀ v', chunks.val[k]? = some v' → (chunkWords v').length = 0))
    _ limit ?_ ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩
  intro k ⟨hkl, hprev⟩
  unfold client_blocks.prev_non_empty_loop.body
  simp only
  by_cases hpos : k > 0#usize
  · simp only [hpos, ↓reduceIte]
    have hkp : 0 < k.val := by scalar_tac
    step as ⟨k1, hk1⟩
    have hk1v : k1.val = k.val - 1 := by scalar_tac
    have hk1l : k1.val < chunks.val.length := by omega
    step as ⟨v, hv⟩
    have hgv : chunks.val[k1.val]? = some v := get?_at hk1l hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    by_cases hne : clen > 0#usize
    · simp only [hne, ↓reduceIte, spec_ok]
      right
      exact ⟨k1, v, rfl, by omega, hgv, by scalar_tac, fun j hj1 hj2 => hprev j (by omega) hj2⟩
    · simp only [hne, ↓reduceIte, spec_ok]
      have hz : (chunkWords v).length = 0 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      intro j hj1 hj2 v' hv'
      by_cases ej : j = k1.val
      · rw [ej, hgv] at hv'; cases hv'; exact hz
      · exact hprev j (by omega) hj2 v' hv'
  · simp only [hpos, ↓reduceIte, spec_ok]
    have hk0 : k.val = 0 := by scalar_tac
    left
    exact ⟨trivial, fun j hj => hprev j (by omega) hj⟩

@[step]
theorem prev_non_empty_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (limit : Std.Usize) (hlb : limit.val ≤ chunks.val.length) :
    client_blocks.prev_non_empty chunks limit ⦃ o =>
      (o = none ∧ ∀ k, k < limit.val →
        ∀ v, chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
      (∃ c v, o = some c ∧ c.val < limit.val ∧
        chunks.val[c.val]? = some v ∧ 0 < (chunkWords v).length ∧
        ∀ k, c.val < k → k < limit.val →
          ∀ v', chunks.val[k]? = some v' → (chunkWords v').length = 0) ⦄ :=
  prev_non_empty_loop_spec chunks limit hlb

theorem sum_prefix_len_loop_spec (chunks : Slice (alloc.vec.Vec Std.U128))
    (end_ total i : Std.Usize)
    (heb : end_.val ≤ chunks.val.length)
    (hinv : i.val ≤ end_.val ∧ total.val = prefixLen chunks.val i.val ∧ total.val < 4294967295) :
    client_blocks.sum_prefix_len_loop chunks end_ total i ⦃ r =>
      r.val = min (prefixLen chunks.val end_.val) 4294967295 ⦄ := by
  unfold client_blocks.sum_prefix_len_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Std.Usize × Std.Usize) => end_.val - k.val)
    (fun ((t, k) : Std.Usize × Std.Usize) =>
      k.val ≤ end_.val ∧ t.val = prefixLen chunks.val k.val ∧ t.val < 4294967295)
    (fun (r : Std.Usize) => r.val = min (prefixLen chunks.val end_.val) 4294967295)
    _ (total, i) ?_ hinv
  intro ⟨t, k⟩ ⟨hke, ht, hltmax⟩
  unfold client_blocks.sum_prefix_len_loop.body
  simp only [client_blocks.MAX_BLOCKS]
  by_cases hlt : k < end_
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : chunks.val[k.val]? = some v := get?_at hkv hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    have hsucc : prefixLen chunks.val (k.val + 1) = t.val + clen.val := by
      rw [prefixLen_succ hgv, ht, hclv]
    step as ⟨rem, hrem⟩
    by_cases hge : rem <= clen
    · simp only [hge, ↓reduceIte, spec_ok]
      have h1 : 4294967295 ≤ prefixLen chunks.val (k.val + 1) := by
        rw [hsucc]; scalar_tac
      have h2 := prefixLen_mono chunks.val (by scalar_tac : k.val + 1 ≤ end_.val)
      scalar_tac
    · simp only [hge, ↓reduceIte]
      have hsumlt : t.val + clen.val < 4294967295 := by scalar_tac
      have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      rw [hk1v, hsucc]
      scalar_tac
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hkeq : k.val = end_.val := by scalar_tac
    rw [hkeq] at ht
    rw [ht]
    omega

@[step]
theorem sum_prefix_len_spec (chunks : Slice (alloc.vec.Vec Std.U128)) (end_ : Std.Usize)
    (heb : end_.val ≤ chunks.val.length) :
    client_blocks.sum_prefix_len chunks end_ ⦃ r =>
      r.val = min (prefixLen chunks.val end_.val) 4294967295 ⦄ := by
  unfold client_blocks.sum_prefix_len
  exact sum_prefix_len_loop_spec chunks end_ 0#usize 0#usize heb
    ⟨by scalar_tac, by simp [prefixLen_zero], by scalar_tac⟩

/-! ## The search on a slice and in a chunk -/

/-- The partition point of words whose blocks follow each other. -/
theorem count_before_loop_spec (words : Slice Std.U128) (clock : Std.U64) (lo hi : Std.Usize)
    (hs : ∀ p q : Nat, p < q → q < words.val.length →
      (blockAt words.val p).clock.val < (blockAt words.val q).clock.val)
    (hinv : lo.val ≤ hi.val ∧ hi.val ≤ words.val.length ∧
      (∀ j : Nat, j < lo.val → (blockAt words.val j).clock.val ≤ clock.val) ∧
      (∀ j : Nat, hi.val ≤ j → j < words.val.length →
        clock.val < (blockAt words.val j).clock.val)) :
    client_blocks.count_before_loop words clock lo hi ⦃ r =>
      r.val ≤ words.val.length ∧
      (∀ j : Nat, j < r.val → (blockAt words.val j).clock.val ≤ clock.val) ∧
      (∀ j : Nat, r.val ≤ j → j < words.val.length →
        clock.val < (blockAt words.val j).clock.val) ⦄ := by
  unfold client_blocks.count_before_loop
  refine loop.spec_decr_nat
    (fun ((l, h) : Std.Usize × Std.Usize) => h.val - l.val)
    (fun ((l, h) : Std.Usize × Std.Usize) => l.val ≤ h.val ∧ h.val ≤ words.val.length ∧
      (∀ j : Nat, j < l.val → (blockAt words.val j).clock.val ≤ clock.val) ∧
      (∀ j : Nat, h.val ≤ j → j < words.val.length →
        clock.val < (blockAt words.val j).clock.val))
    (fun (r : Std.Usize) => r.val ≤ words.val.length ∧
      (∀ j : Nat, j < r.val → (blockAt words.val j).clock.val ≤ clock.val) ∧
      (∀ j : Nat, r.val ≤ j → j < words.val.length →
        clock.val < (blockAt words.val j).clock.val))
    _ (lo, hi) ?_ hinv
  intro ⟨l, h⟩ ⟨hlh, hhh, hbelow, habove⟩
  unfold client_blocks.count_before_loop.body
  simp only
  by_cases hlt : l < h
  · simp only [hlt, ↓reduceIte]
    step as ⟨i, hi'⟩
    step as ⟨i1, hi1⟩
    step as ⟨mid, hmid⟩
    have hmidlo : l.val ≤ mid.val := by scalar_tac
    have hmidhi : mid.val < h.val := by scalar_tac
    step as ⟨w, hw⟩
    have hg : words.val[mid.val]? = some w := get?_at (by omega) hw
    have hbm : blockAt words.val mid.val = blockOf w := blockAt_of_get? hg
    step as ⟨c, hc⟩
    by_cases hle : c <= clock
    · simp only [hle, ↓reduceIte]
      step as ⟨l1, hl1⟩
      have hle' : (blockAt words.val mid.val).clock.val ≤ clock.val := by
        rw [hbm, ← hc]
        scalar_tac
      refine ⟨by scalar_tac, hhh, ?_, habove, by scalar_tac⟩
      intro j hj
      by_cases hjm : j = mid.val
      · rw [hjm]
        exact hle'
      · have := hs j mid.val (by scalar_tac) (by omega)
        omega
    · simp only [hle, ↓reduceIte, spec_ok]
      have hgt : clock.val < (blockAt words.val mid.val).clock.val := by
        rw [hbm, ← hc]
        scalar_tac
      refine ⟨hmidlo, by omega, hbelow, ?_, by omega⟩
      intro j hj1 hj2
      by_cases hjm : j = mid.val
      · rw [hjm]
        exact hgt
      · have := hs mid.val j (by omega) hj2
        omega
  · simp only [hlt, ↓reduceIte, spec_ok]
    have heq : l.val = h.val := by scalar_tac
    refine ⟨by omega, hbelow, ?_⟩
    intro j hj1 hj2
    exact habove j (by omega) hj2

/-- `count_before`: how many of the words, whose blocks follow each other,
are of a block that starts at or before the clock. -/
theorem count_before_spec (words : Slice Std.U128) (clock : Std.U64)
    (hs : ∀ p q : Nat, p < q → q < words.val.length →
      (blockAt words.val p).clock.val < (blockAt words.val q).clock.val) :
    client_blocks.count_before words clock ⦃ r =>
      r.val ≤ words.val.length ∧
      (∀ j : Nat, j < r.val → (blockAt words.val j).clock.val ≤ clock.val) ∧
      (∀ j : Nat, r.val ≤ j → j < words.val.length →
        clock.val < (blockAt words.val j).clock.val) ⦄ := by
  unfold client_blocks.count_before
  have hl : (Slice.len words).val = words.val.length := by
    rw [Slice.len_val]
  have z : (0#usize : Std.Usize).val = 0 := by scalar_tac
  refine count_before_loop_spec words clock 0#usize (Slice.len words) hs
    ⟨by omega, by omega, ?_, ?_⟩
  · intro j hj
    omega
  · intro j hj1 hj2
    omega

/-- `search_in_chunk`: finds the last word in `words[0..avail]` (where
`avail = min (min words.length 256) (MAX_BLOCKS - base)`) whose clock is
`≤ clock`, returning `some (base + off)`, or `none` if none exists. -/
theorem search_in_chunk_spec (words : Slice Std.U128) (base : Std.Usize) (clock : Std.U64)
    (hbase : base.val ≤ 4294967295)
    (hs : ∀ p q : Nat, p < q → q < min (min words.val.length 256) (4294967295 - base.val) →
      (blockAt words.val p).clock.val < (blockAt words.val q).clock.val) :
    client_blocks.search_in_chunk words base clock ⦃ o =>
      let avail := min (min words.val.length 256) (4294967295 - base.val)
      (o = none ∧ ∀ j, j < avail → clock.val < (blockAt words.val j).clock.val) ∨
      (∃ r, o = some r ∧ base.val ≤ r.val ∧ r.val < base.val + avail ∧
        (blockAt words.val (r.val - base.val)).clock.val ≤ clock.val ∧
        (∀ j, r.val - base.val < j → j < avail → clock.val < (blockAt words.val j).clock.val)) ⦄ := by
  unfold client_blocks.search_in_chunk
  simp only [client_blocks.MAX_BLOCKS]
  step as ⟨el, hel⟩
  step as ⟨rem, hrem⟩
  step as ⟨avail, havail⟩
  have hav : avail.val = min (min words.val.length 256) (4294967295 - base.val) := by
    scalar_tac
  have havle : avail.val ≤ words.val.length := by omega
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  by_cases h0 : avail = 0#usize
  · simp only [h0, ↓reduceIte, spec_ok]
    have haz : avail.val = 0 := by scalar_tac
    left
    exact ⟨trivial, fun j hj => by omega⟩
  · simp only [h0, ↓reduceIte]
    have hapos : 0 < avail.val := by scalar_tac
    step as ⟨last, hlast⟩
    have hlastv : last.val = avail.val - 1 := by scalar_tac
    step as ⟨w, hw⟩
    have hgw : words.val[last.val]? = some w := get?_at (by omega) hw
    have hbm : blockAt words.val last.val = blockOf w := blockAt_of_get? hgw
    step as ⟨c, hc⟩
    by_cases hle : c <= clock
    · simp only [hle, ↓reduceIte]
      step as ⟨i5, hi5⟩
      step as ⟨r, hr⟩
      have hrv : r.val = base.val + avail.val - 1 := by scalar_tac
      right
      refine ⟨r, rfl, by omega, by omega, ?_, fun j hj1 hj2 => by omega⟩
      have : r.val - base.val = last.val := by omega
      rw [this, hbm, ← hc]
      scalar_tac
    · simp only [hle, ↓reduceIte]
      step as ⟨s, hs_slice⟩
      have hsv : s.val = words.val.slice 0 avail.val := by simpa using hs_slice
      have hslen : s.val.length = avail.val := by rw [hsv, List.slice_length]; omega
      have hsb : ∀ p, p < avail.val → blockAt s.val p = blockAt words.val p := by
        intro p hp
        apply blockAt_congr
        rw [hsv, get?_slice words.val 0 avail.val p havle, ite_eq_left (by omega)]
        simp
      have hs' : ∀ p q, p < q → q < s.val.length →
          (blockAt s.val p).clock.val < (blockAt s.val q).clock.val := by
        intro p q hpq hq
        rw [hsb p (by omega), hsb q (by omega)]
        exact hs p q hpq (by omega)
      step with count_before_spec s clock hs' as ⟨after, hafle, hbelow, habove⟩
      by_cases ha0 : after = 0#usize
      · simp only [ha0, ↓reduceIte, spec_ok]
        have haz : after.val = 0 := by scalar_tac
        left
        refine ⟨trivial, fun j hj => ?_⟩
        rw [← hsb j (by omega)]
        exact habove j (by omega) (by omega)
      · simp only [ha0, ↓reduceIte]
        have hap : 0 < after.val := by scalar_tac
        step as ⟨i5, hi5⟩
        step as ⟨r, hr⟩
        have hrv : r.val = base.val + after.val - 1 := by scalar_tac
        right
        refine ⟨r, rfl, by omega, by omega, ?_, ?_⟩
        · have heq : r.val - base.val = after.val - 1 := by omega
          rw [heq, ← hsb (after.val - 1) (by omega)]
          exact hbelow (after.val - 1) (by omega)
        · intro j hj1 hj2
          rw [← hsb j (by omega)]
          exact habove j (by omega) (by omega)

end YoctoCore.Properties.Ring
