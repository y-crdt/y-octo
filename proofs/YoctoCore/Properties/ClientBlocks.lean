/-
`y_octo_core::client_blocks`: the block timeline of one client.

Every function is total on every input (the Hoare triples below have no
precondition but the invariant where one is named), and `append`,
`extend_last`, `split_boundary`, `split_boundary_at`, `shift_boundary_at`,
`merge_range`, `merge_range_at`, `merge_adjacent`, `mark_deleted`,
`mark_deleted_at`, `mark_gc`, `mark_gc_at` and `remap_slots` keep the
invariant I1 (`WF`): block starts strictly increase below `end_clock`, so no
block is empty and the blocks follow each other without a gap.

The blocks of a timeline are kept in a two-level chunked vector of packed
words (`Ring.lean`, `RingMoves.lean`, `RingEdits.lean`). The theorems here
are about `blocksOf cb`, the list of blocks the fields of `cb` are read as,
whatever their values: none of them assumes anything about the representation.
-/
import Aeneas
import YoctoCore.Code.Types
import YoctoCore.Code.Funs
import YoctoCore.Properties.YataModel
import YoctoCore.Properties.Ring
import YoctoCore.Properties.RingMoves
import YoctoCore.Properties.RingEdits

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open YoctoCore.Code
open YoctoCore.Properties.ListAux YoctoCore.Properties.YataModel
open YoctoCore.Properties.Ring

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace YoctoCore.Properties.ClientBlocks

/-! ## The model of a timeline -/

def toKind : client_blocks.BlockKindCore → MKind
  | .Item i => MKind.item i.val
  | .DeletedItem i => MKind.deleted i.val
  | .Gc => MKind.gc
  | .Skip => MKind.skip

def toBlock (b : client_blocks.BlockRefCore) : MBlock := ⟨b.clock.val, toKind b.kind⟩

def toBlocks (cb : client_blocks.ClientBlocksCore) : List MBlock := (blocksOf cb).map toBlock

/-- I1 on a timeline. -/
structure WF (cb : client_blocks.ClientBlocksCore) : Prop where
  timeline : TimelineWF (toBlocks cb) cb.end_clock.val

/-- The slot of an item block. -/
def kindSlot : client_blocks.BlockKindCore → Option Std.U32
  | .Item i => some i
  | .DeletedItem i => some i
  | .Gc => none
  | .Skip => none

theorem kindSlot_val (k : client_blocks.BlockKindCore) :
    (kindSlot k).map (fun i : Std.U32 => i.val) = (toKind k).slot := by
  cases k <;> rfl

theorem toBlocks_get? (cb : client_blocks.ClientBlocksCore) (i : Nat) :
    (toBlocks cb)[i]? = ((blocksOf cb)[i]?).map toBlock :=
  get?_map _ _ _

theorem toBlocks_length (cb : client_blocks.ClientBlocksCore) :
    (toBlocks cb).length = (blocksOf cb).length := by
  simp [toBlocks]

/-! ## Kinds -/

@[step]
theorem kind_deleted_spec (k : client_blocks.BlockKindCore) :
    client_blocks.BlockKindCore.deleted k ⦃ b => b = (toKind k).dead ⦄ := by
  unfold client_blocks.BlockKindCore.deleted
  cases k <;> simp [toKind, MKind.dead]

@[step]
theorem kind_item_spec (k : client_blocks.BlockKindCore) :
    client_blocks.BlockKindCore.item k ⦃ o => o = kindSlot k ⦄ := by
  unfold client_blocks.BlockKindCore.item
  cases k <;> simp [kindSlot]

/-- Two kinds are the same kind: both live items, both deleted items, both
collected ranges or both gaps. -/
def sameKind : client_blocks.BlockKindCore → client_blocks.BlockKindCore → Bool
  | .Item _, .Item _ => true
  | .DeletedItem _, .DeletedItem _ => true
  | .Gc, .Gc => true
  | .Skip, .Skip => true
  | _, _ => false

@[step]
theorem kind_same_kind_spec (a b : client_blocks.BlockKindCore) :
    client_blocks.BlockKindCore.same_kind a b ⦃ r => r = sameKind a b ⦄ := by
  unfold client_blocks.BlockKindCore.same_kind
  cases a <;> cases b <;> simp [sameKind]

/-! ## Lists of blocks -/

theorem get?_of_getElem {α : Type} {l : List α} {i : Nat} {x : α} (h : i < l.length)
    (hx : x = l[i]) : l[i]? = some x := by
  rw [hx]
  exact List.getElem?_eq_getElem h

theorem endAt_toBlocks_some {cb : client_blocks.ClientBlocksCore} {p : Nat}
    {b : client_blocks.BlockRefCore} (h : (blocksOf cb)[p + 1]? = some b) :
    endAt (toBlocks cb) cb.end_clock.val p = b.clock.val := by
  simp [endAt, toBlocks_get?, h, toBlock]

theorem endAt_toBlocks_none {cb : client_blocks.ClientBlocksCore} {p : Nat}
    (h : (blocksOf cb)[p + 1]? = none) :
    endAt (toBlocks cb) cb.end_clock.val p = cb.end_clock.val := by
  simp [endAt, toBlocks_get?, h]

theorem endAt_of_block_end {cb : client_blocks.ClientBlocksCore} {p : Nat} {e : Std.U64}
    (hsome : ∀ b, (blocksOf cb)[p + 1]? = some b → e = b.clock)
    (hnone : (blocksOf cb)[p + 1]? = none → e = cb.end_clock) :
    e.val = endAt (toBlocks cb) cb.end_clock.val p := by
  cases h : (blocksOf cb)[p + 1]? with
  | none => rw [hnone h, endAt_toBlocks_none h]
  | some b => rw [hsome b h, endAt_toBlocks_some h]

theorem toBlocks_of_append {cb cb' : client_blocks.ClientBlocksCore}
    {b : client_blocks.BlockRefCore} (h : (blocksOf cb') = (blocksOf cb) ++ [b]) :
    toBlocks cb' = toBlocks cb ++ [toBlock b] := by
  simp [toBlocks, h]

theorem toBlocks_of_insAt {cb cb' : client_blocks.ClientBlocksCore} {i : Nat}
    {b : client_blocks.BlockRefCore} (h : (blocksOf cb') = insAt (blocksOf cb) i b) :
    toBlocks cb' = insAt (toBlocks cb) i (toBlock b) := by
  unfold toBlocks
  rw [h, map_insAt]

theorem toBlocks_of_set {cb cb' : client_blocks.ClientBlocksCore} {i : Nat}
    {b : client_blocks.BlockRefCore} (h : (blocksOf cb') = (blocksOf cb).set i b) :
    toBlocks cb' = upd (toBlocks cb) i (fun _ => toBlock b) := by
  unfold toBlocks
  rw [h, set_eq_upd, map_upd toBlock _ _ _ (fun _ => toBlock b) (fun _ => rfl)]

theorem toBlocks_of_delAt {cb cb' : client_blocks.ClientBlocksCore} {i : Nat}
    (h : (blocksOf cb') = delAt (blocksOf cb) i) : toBlocks cb' = delAt (toBlocks cb) i := by
  unfold toBlocks
  rw [h, map_delAt]

/-! ## `new`, `end_clock`, `len`, `is_empty`, `continues`, chunk accessors, `last_word`, `extend_last` -/

@[step]
theorem new_spec :
    client_blocks.ClientBlocksCore.new ⦃ cb => blocksOf cb = [] ∧ cb.end_clock.val = 0 ∧ WF cb ⦄ := by
  unfold client_blocks.ClientBlocksCore.new
  simp only [spec_ok]
  have e : blocksOf { chunks := alloc.vec.Vec.new (alloc.vec.Vec Std.U128), end_clock := 0#u64 } = [] := by
    simp [blocksOf, wordsOf, allWords]
  refine ⟨e, by simp, ⟨⟨?_, ?_⟩⟩⟩
  · intro p q a b _ ha _
    simp [toBlocks, e] at ha
  · intro p a ha
    simp [toBlocks, e] at ha

@[step]
theorem end_clock_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.impl.end_clock cb ⦃ c => c = cb.end_clock ⦄ := by
  unfold client_blocks.ClientBlocksCore.impl.end_clock
  simp [spec_ok]

@[step]
theorem len_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.len cb ⦃ n => n.val = (blocksOf cb).length ⦄ := by
  unfold client_blocks.ClientBlocksCore.len
  by_cases h0 : alloc.vec.Vec.len cb.chunks = 0#usize
  · simp only [h0, ↓reduceIte, spec_ok]
    have hnil : cb.chunks.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    rw [length_blocksOf, hnil]; simp [allWords]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : alloc.vec.Vec.len cb.chunks = 1#usize
    · simp only [h1, ↓reduceIte]
      have hlen1 : cb.chunks.val.length = 1 := by scalar_tac
      step as ⟨v, hv⟩
      have hgv : cb.chunks.val[0]? = some v := by
        have h0 : (0#usize : Std.Usize).val < cb.chunks.val.length := by simp; omega
        have := get?_at h0 hv
        simpa using this
      have hlist : cb.chunks.val = [v] := by
        cases h : cb.chunks.val with
        | nil => simp [h] at hlen1
        | cons a t =>
          rw [h] at hlen1 hgv
          have htl : t.length = 0 := by simp only [List.length_cons] at hlen1; omega
          have ht : t = [] := List.eq_nil_of_length_eq_zero htl
          simp [ht] at hgv ⊢; exact hgv
      step as ⟨clen, hclen⟩
      rw [length_blocksOf, hlist]
      simp only [allWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, length_chunkWords]
      have : clen.val = min v.val.length 256 := by simpa using hclen
      omega
    · simp only [h1, ↓reduceIte]
      step with sum_prefix_len_spec (alloc.vec.Vec.deref cb.chunks) (alloc.vec.Vec.len cb.chunks) (by simp)
        as ⟨r, hr⟩
      rw [length_blocksOf, ← prefixLen_all cb.chunks.val (Nat.le_refl _)]
      simpa using hr

theorem is_empty_loop_spec (cb : client_blocks.ClientBlocksCore) (i : Std.Usize)
    (hinv : i.val ≤ cb.chunks.val.length ∧
      ∀ k, k < i.val → ∀ v, cb.chunks.val[k]? = some v → (chunkWords v).length = 0) :
    client_blocks.ClientBlocksCore.is_empty_loop cb i ⦃ b =>
      b = true ↔ blocksOf cb = [] ⦄ := by
  unfold client_blocks.ClientBlocksCore.is_empty_loop
  refine loop.spec_decr_nat
    (fun (k : Std.Usize) => cb.chunks.val.length - k.val)
    (fun (k : Std.Usize) => k.val ≤ cb.chunks.val.length ∧
      ∀ j, j < k.val → ∀ v, cb.chunks.val[j]? = some v → (chunkWords v).length = 0)
    (fun (b : Bool) => b = true ↔ blocksOf cb = [])
    _ i ?_ hinv
  intro k ⟨hkl, hprev⟩
  unfold client_blocks.ClientBlocksCore.is_empty_loop.body
  simp only
  by_cases hlt : k < alloc.vec.Vec.len cb.chunks
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < cb.chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : cb.chunks.val[k.val]? = some v := get?_at hkv hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    by_cases hpos : clen > 0#usize
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hcwpos : 0 < (chunkWords v).length := by scalar_tac
      have hallpos : 0 < (allWords cb.chunks.val).length := by
        rw [allWords_split_at hgv, List.length_append, List.length_append]; omega
      constructor
      · intro h; cases h
      · intro hemp
        have : (blocksOf cb).length = 0 := by rw [hemp]; rfl
        rw [length_blocksOf] at this
        omega
    · simp only [hpos, ↓reduceIte]
      have hz : (chunkWords v).length = 0 := by scalar_tac
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj v' hv'
      by_cases ej : j = k.val
      · rw [ej, hgv] at hv'; cases hv'; exact hz
      · exact hprev j (by scalar_tac) v' hv'
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = cb.chunks.val.length := by scalar_tac
    have hall : allWords cb.chunks.val = [] :=
      allWords_of_empty_chunks (fun c v hcv => hprev c (by have := get?_lt hcv; omega) v hcv)
    constructor
    · intro _; simp [blocksOf, wordsOf, hall]
    · intro _; trivial

@[step]
theorem is_empty_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.is_empty cb ⦃ b => b = true ↔ blocksOf cb = [] ⦄ :=
  is_empty_loop_spec cb 0#usize ⟨by scalar_tac, fun _ h => by scalar_tac⟩

@[step]
theorem continues_spec (cb : client_blocks.ClientBlocksCore) (clock : Std.U64) :
    client_blocks.ClientBlocksCore.continues cb clock ⦃ b =>
      b = true ↔ (blocksOf cb = [] ∨ clock = cb.end_clock) ⦄ := by
  unfold client_blocks.ClientBlocksCore.continues
  step as ⟨b, hb⟩
  by_cases he : blocksOf cb = []
  · have hbt : b = true := hb.mpr he
    simp [spec_ok, hbt, he]
  · have hbf : b = false := by
      cases b with
      | true => exact absurd (hb.mp rfl) he
      | false => rfl
    simp [spec_ok, hbf, he]

@[step]
theorem chunk_count_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.chunk_count cb ⦃ n => n.val = cb.chunks.val.length ⦄ := by
  unfold client_blocks.ClientBlocksCore.chunk_count
  simp [spec_ok]

@[step]
theorem chunk_words_spec (cb : client_blocks.ClientBlocksCore) (chunk : Std.Usize) :
    client_blocks.ClientBlocksCore.chunk_words cb chunk ⦃ s =>
      match cb.chunks.val[chunk.val]? with
      | some v => s.val = chunkWords v
      | none => s.val = [] ⦄ := by
  unfold client_blocks.ClientBlocksCore.chunk_words
  by_cases hlt : chunk < alloc.vec.Vec.len cb.chunks
  · simp only [hlt, ↓reduceIte]
    have hclt : chunk.val < cb.chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : cb.chunks.val[chunk.val]? = some v := get?_at hclt hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    have hclle : clen.val ≤ v.val.length := by have := length_chunkWords v; omega
    step as ⟨s, hs⟩
    rw [hgv]
    apply ext_get?
    intro p
    have hsv : s.val = v.val.slice 0 clen.val := by simpa using hs
    rw [hsv, get?_slice v.val 0 clen.val p hclle, get?_chunkWords]
    by_cases hp : p < (chunkWords v).length
    · rw [ite_eq_left (by omega), Nat.zero_add,
          ite_eq_left (Nat.lt_of_lt_of_le hp (length_chunkWords_le v))]
    · rw [ite_eq_right (by omega)]
      by_cases hp2 : p < 256
      · rw [ite_eq_left hp2]
        have hge : v.val.length ≤ p := by have := length_chunkWords v; omega
        exact (get?_none hge).symm
      · rw [ite_eq_right hp2]
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hnone : cb.chunks.val[chunk.val]? = none := get?_none (by scalar_tac)
    rw [hnone]
    simp [Array.to_slice, Std.Array.empty]

@[step]
theorem last_word_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.last_word cb ⦃ o =>
      (o = none ∧ blocksOf cb = []) ∨
      (∃ w, o = some w ∧ 0 < (blocksOf cb).length ∧
        (blocksOf cb)[(blocksOf cb).length - 1]? = some (blockOf w)) ⦄ := by
  have hprev_case : (allWords cb.chunks.val).length < 4294967295 →
      (do
        let s := alloc.vec.Vec.deref cb.chunks
        let i1 := alloc.vec.Vec.len cb.chunks
        let o ← client_blocks.prev_non_empty s i1
        match o with
        | none => ok none
        | some c =>
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U128)) cb.chunks c
          let s1 := alloc.vec.Vec.deref v
          let clen ← client_blocks.eff_len s1
          let i2 ← clen - 1#usize
          let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i2
          ok (some i3)) ⦃ o =>
        (o = none ∧ blocksOf cb = []) ∨
        (∃ w, o = some w ∧ 0 < (blocksOf cb).length ∧
          (blocksOf cb)[(blocksOf cb).length - 1]? = some (blockOf w)) ⦄ := by
    intro hall_lt
    step with prev_non_empty_spec (alloc.vec.Vec.deref cb.chunks) (alloc.vec.Vec.len cb.chunks) (by simp)
      as ⟨o, ho⟩
    rcases ho with ⟨rfl, hemp⟩ | ⟨c, v, rfl, hclt, hgv, hpos, hemp⟩
    · simp only [spec_ok]
      left
      refine ⟨trivial, ?_⟩
      have hall : allWords cb.chunks.val = [] :=
        allWords_of_empty_chunks (fun k u hu => hemp k (by have := get?_lt hu; simpa using this) u (by simpa using hu))
      simp [blocksOf, wordsOf, hall]
    · simp only []
      have hgv' : cb.chunks.val[c.val]? = some v := by simpa using hgv
      have hclt' : c.val < cb.chunks.val.length := get?_lt hgv'
      step as ⟨v1, hv1⟩
      have hv1eq : v1 = v := by
        have := get?_at hclt' hv1; rw [hgv'] at this; exact Option.some.inj this.symm
      step as ⟨clen, hclen⟩
      have hclv : clen.val = (chunkWords v).length := by rw [hv1eq] at hclen; rw [length_chunkWords]; simpa using hclen
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (chunkWords v).length - 1 := by scalar_tac
      have hi2lt : i2.val < v1.val.length := by rw [hv1eq]; have := length_chunkWords v; omega
      step as ⟨w, hw⟩
      have hgw : v.val[i2.val]? = some w := by rw [← hv1eq]; exact get?_at hi2lt hw
      have hlen_eq : (allWords cb.chunks.val).length = prefixLen cb.chunks.val c.val + (chunkWords v).length := by
        rw [← prefixLen_all cb.chunks.val (Nat.le_refl _),
            ← prefixLen_eq_between (by omega : c.val + 1 ≤ cb.chunks.val.length)
              (fun k hk1 hk2 u hu => hemp k (by omega) (by simpa using hk2) u (by simpa using hu)),
            prefixLen_succ hgv']
      have hbl_eq : (blocksOf cb).length = prefixLen cb.chunks.val c.val + (chunkWords v).length := by
        rw [length_blocksOf, hlen_eq]; omega
      right
      refine ⟨w, rfl, by omega, ?_⟩
      have e : (blocksOf cb).length - 1 = prefixLen cb.chunks.val c.val + i2.val := by omega
      rw [e]
      exact get?_blocksOf_at hgv' (by omega) (by omega) hgw
  unfold client_blocks.ClientBlocksCore.last_word
  simp only [client_blocks.MAX_FAST_CHUNKS, client_blocks.MAX_BLOCKS]
  by_cases hfast : alloc.vec.Vec.len cb.chunks >= 16777214#usize
  · simp only [hfast, ↓reduceIte]
    step as ⟨o, ho⟩
    rcases ho with ⟨rfl, hall_lt⟩ | ⟨cap_c, cap_base, cv, rfl, hcv, hbase, hblt, hge⟩
    · exact hprev_case hall_lt
    · simp only []
      have hclt : cap_c.val < cb.chunks.val.length := get?_lt hcv
      step as ⟨v1, hv1⟩
      have hv1eq : v1 = cv := by
        have := get?_at hclt hv1; rw [hcv] at this; exact Option.some.inj this.symm
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = 4294967294 - cap_base.val := by scalar_tac
      have hi2cw : i2.val < (chunkWords cv).length := by omega
      have hi2lt : i2.val < v1.val.length := by rw [hv1eq]; have := length_chunkWords cv; omega
      step as ⟨w, hw⟩
      have hgw : cv.val[i2.val]? = some w := by rw [← hv1eq]; exact get?_at hi2lt hw
      have hall_ge : 4294967295 ≤ (allWords cb.chunks.val).length := by
        have h1 := prefixLen_succ hcv
        have h2 := prefixLen_le_allWords cb.chunks.val (cap_c.val + 1)
        omega
      have hbl_eq : (blocksOf cb).length = 4294967295 := by rw [length_blocksOf]; omega
      right
      refine ⟨w, rfl, by omega, ?_⟩
      have e : (blocksOf cb).length - 1 = prefixLen cb.chunks.val cap_c.val + i2.val := by omega
      rw [e]
      exact get?_blocksOf_at hcv hi2cw (by omega) hgw
  · simp only [hfast, ↓reduceIte]
    exact hprev_case (allWords_lt_max_of_fast (by scalar_tac))

structure ExtendLastPost (cb : client_blocks.ClientBlocksCore) (len : Std.U64)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    0 < len.val ∧ blocksOf cb ≠ [] ∧ blocksOf cb' = blocksOf cb ∧
      cb'.end_clock.val = cb.end_clock.val + len.val
  accepts : 0 < len.val → blocksOf cb ≠ [] →
    cb.end_clock.val + len.val ≤ Std.U64.max → r = core.result.Result.Ok ()

@[step]
theorem extend_last_spec (cb : client_blocks.ClientBlocksCore) (len : Std.U64) :
    client_blocks.ClientBlocksCore.extend_last cb len ⦃ r cb' =>
      ExtendLastPost cb len r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.extend_last
  have hMax : (core.num.U64.MAX : Std.U64).val = 2 ^ 64 - 1 := by decide
  have hRMax : Std.U64.rMax = 2 ^ 64 - 1 := by decide
  by_cases hz : len = 0#u64
  · simp only [hz, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun h _ _ => by scalar_tac⟩
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < len.val := by scalar_tac
    step as ⟨b, hb⟩
    by_cases he : b = true
    · simp only [he, ↓reduceIte, spec_ok, uncurry'_pair]
      exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ hne _ => absurd (hb.mp he) hne⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hne : blocksOf cb ≠ [] := fun h => he (hb.mpr h)
      step as ⟨rem, hrem⟩
      have hremv : rem.val = 2 ^ 64 - 1 - cb.end_clock.val := by rw [hrem, hRMax]
      by_cases hov : len > rem
      · simp only [hov, ↓reduceIte, spec_ok, uncurry'_pair]
        refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ _ hfit => ?_⟩
        exfalso; scalar_tac
      · simp only [hov, ↓reduceIte]
        step as ⟨ec, hec⟩
        refine ⟨(fun _ h => nomatch h), fun _ => ⟨hpos, hne, rfl, by scalar_tac⟩, fun _ _ _ => rfl⟩

theorem extend_last_wf {cb cb' : client_blocks.ClientBlocksCore} {len : Std.U64}
    {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : ExtendLastPost cb len r cb') : WF cb' := by
  cases r with
  | Err e => rw [h.err e rfl]; exact hwf
  | Ok u =>
    obtain ⟨hpos, _, hbl, he⟩ := h.ok rfl
    refine ⟨⟨?_, ?_⟩⟩
    · intro p q a b hpq ha hb
      simp only [toBlocks, hbl] at ha hb
      exact hwf.timeline.sorted p q a b hpq ha hb
    · intro p a ha
      simp only [toBlocks, hbl] at ha
      have := hwf.timeline.below p a ha
      omega

/-! ## Indexed reads: `word_at`, `get`, `clock_at`, `block_at`, `word_end_at`, `range` -/

@[step]
theorem word_at_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.word_at cb index ⦃ o =>
      (o = none ∧ (blocksOf cb).length ≤ index.val) ∨
        ∃ w : Std.U128, o = some w ∧ (blocksOf cb)[index.val]? = some (blockOf w) ⦄ := by
  unfold client_blocks.ClientBlocksCore.word_at
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hge⟩ | ⟨c, off, v, rfl, hgv, hoff, hsum, hmax⟩
  · simp only [spec_ok]
    left; exact ⟨trivial, hge⟩
  · simp only []
    have hclt : c.val < cb.chunks.val.length := get?_lt hgv
    step as ⟨v1, hv1⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hgv] at this; exact Option.some.inj this.symm
    have ho1lt : off.val < v1.val.length := by rw [hv1eq]; have := length_chunkWords v; omega
    step as ⟨w, hw⟩
    have hgw : v.val[off.val]? = some w := by rw [← hv1eq]; exact get?_at ho1lt hw
    right
    refine ⟨w, rfl, ?_⟩
    rw [← hsum]
    exact get?_blocksOf_at hgv hoff (by omega) hgw

@[step]
theorem get_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.get cb index ⦃ o => o = (blocksOf cb)[index.val]? ⦄ := by
  unfold client_blocks.ClientBlocksCore.get
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hge⟩ | ⟨w, rfl, hw⟩
  · simp only [spec_ok]
    exact (get?_none hge).symm
  · dsimp only
    step as ⟨b, hb⟩
    rw [hw, hb]

@[step]
theorem clock_at_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.clock_at cb index ⦃ o =>
      (o = none ∧ (blocksOf cb).length ≤ index.val) ∨
        ∃ b : client_blocks.BlockRefCore, o = some b.clock ∧
          (blocksOf cb)[index.val]? = some b ⦄ := by
  unfold client_blocks.ClientBlocksCore.clock_at
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hge⟩ | ⟨w, rfl, hw⟩
  · simp only [spec_ok]
    left; exact ⟨trivial, hge⟩
  · dsimp only
    step as ⟨c, hc⟩
    right; exact ⟨blockOf w, by rw [hc], hw⟩

@[step]
theorem block_at_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize)
    (h : index.val < (blocksOf cb).length) :
    client_blocks.ClientBlocksCore.block_at cb index ⦃ b => b = (blocksOf cb)[index.val] ⦄ := by
  unfold client_blocks.ClientBlocksCore.block_at
  step as ⟨o, ho⟩
  rw [ho, List.getElem?_eq_getElem h]
  simp only [spec_ok]

@[step]
theorem word_end_at_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.word_end_at cb index ⦃ o =>
      (o = none ∧ (blocksOf cb).length ≤ index.val) ∨
        ∃ (w : Std.U128) (e : Std.U64), o = some (w, e) ∧
          (blocksOf cb)[index.val]? = some (blockOf w) ∧
          e.val = endAt (toBlocks cb) cb.end_clock.val index.val ⦄ := by
  unfold client_blocks.ClientBlocksCore.word_end_at
  simp only [client_blocks.MAX_BLOCKS]
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hge⟩ | ⟨c, off, v, rfl, hgv, hoff, hsum, hmax⟩
  · simp only [spec_ok]
    left; exact ⟨trivial, hge⟩
  · simp only []
    have hclt : c.val < cb.chunks.val.length := get?_lt hgv
    have ho256 : off.val < 256 := Nat.lt_of_lt_of_le hoff (length_chunkWords_le v)
    step as ⟨v1, hv1⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hgv] at this; exact Option.some.inj this.symm
    have ho1lt : off.val < v1.val.length := by rw [hv1eq]; have := length_chunkWords v; omega
    step as ⟨word, hword⟩
    have hgword : v.val[off.val]? = some word := by rw [← hv1eq]; exact get?_at ho1lt hword
    have hb : (blocksOf cb)[index.val]? = some (blockOf word) := by
      rw [← hsum]; exact get?_blocksOf_at hgv hoff (by omega) hgword
    step as ⟨i, hi⟩
    have hiv : i.val = index.val + 1 := by scalar_tac
    by_cases hcap : i >= 4294967295#usize
    · simp only [hcap, ↓reduceIte, spec_ok]
      have hnone : (blocksOf cb)[index.val + 1]? = none :=
        get?_none (by have := length_blocksOf_le cb; scalar_tac)
      right
      exact ⟨word, cb.end_clock, rfl, hb, (endAt_toBlocks_none hnone).symm⟩
    · simp only [hcap, ↓reduceIte]
      have hcap1 : prefixLen cb.chunks.val c.val + off.val + 1 < 4294967295 := by scalar_tac
      step as ⟨next_off, hnoff⟩
      have hnoffv : next_off.val = off.val + 1 := by scalar_tac
      step as ⟨clen, hclen⟩
      have hclv : clen.val = (chunkWords v).length := by rw [hv1eq] at hclen; rw [length_chunkWords]; simpa using hclen
      by_cases hnofflt : next_off < clen
      · simp only [hnofflt, ↓reduceIte]
        have hnext_cw : off.val + 1 < (chunkWords v).length := by scalar_tac
        have hnext_v : next_off.val < v1.val.length := by rw [hv1eq]; have := length_chunkWords v; omega
        step as ⟨w2, hw2⟩
        have hgw2 : v.val[off.val + 1]? = some w2 := by rw [← hnoffv, ← hv1eq]; exact get?_at hnext_v hw2
        step as ⟨e, he⟩
        have hb1 : (blocksOf cb)[index.val + 1]? = some (blockOf w2) := by
          rw [← hsum]; exact next_block_in_chunk hgv hnext_cw hcap1 hgw2
        right
        exact ⟨word, e, rfl, hb, by rw [he, endAt_toBlocks_some hb1]⟩
      · simp only [hnofflt, ↓reduceIte]
        have hnext_eq : off.val + 1 = (chunkWords v).length := by scalar_tac
        have hclt_max : c.val < Std.Usize.max := by have := cb.chunks.property; omega
        step as ⟨i2, hi2⟩
        have hi2v : i2.val = c.val + 1 := by scalar_tac
        step with next_non_empty_spec (alloc.vec.Vec.deref cb.chunks) i2 (alloc.vec.Vec.len cb.chunks)
          (by simp; omega) (by simp) as ⟨o1, ho1⟩
        rcases ho1 with ⟨rfl, hemp⟩ | ⟨nc, vnc, rfl, hle, hnclt, hgvnc, hpos, hemp⟩
        · simp only [spec_ok]
          have hnone : (blocksOf cb)[index.val + 1]? = none := by
            rw [← hsum]
            exact next_block_none_end hgv hnext_eq (fun k hk1 hk2 => by simpa using hemp k (by omega) (by simpa using hk2))
          right
          exact ⟨word, cb.end_clock, rfl, hb, (endAt_toBlocks_none hnone).symm⟩
        · simp only []
          have hgvnc' : cb.chunks.val[nc.val]? = some vnc := by simpa using hgvnc
          have hnclt' : nc.val < cb.chunks.val.length := get?_lt hgvnc'
          step as ⟨v2, hv2⟩
          have hv2eq : v2 = vnc := by
            have := get?_at hnclt' hv2; rw [hgvnc'] at this; exact Option.some.inj this.symm
          have h0lt : (0#usize : Std.Usize).val < v2.val.length := by
            rw [hv2eq]; have := length_chunkWords vnc; scalar_tac
          step as ⟨w2, hw2⟩
          have hgw2 : vnc.val[0]? = some w2 := by
            have := get?_at h0lt hw2; rw [hv2eq] at this; simpa using this
          step as ⟨e, he⟩
          have hb1 : (blocksOf cb)[index.val + 1]? = some (blockOf w2) := by
            rw [← hsum]
            exact next_block_cross_chunk hgv hnext_eq hcap1 (by omega) hgvnc' hpos
              (fun k hk1 hk2 => by simpa using hemp k (by omega) hk2) hgw2
          right
          exact ⟨word, e, rfl, hb, by rw [he, endAt_toBlocks_some hb1]⟩

@[step]
theorem range_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.range cb index ⦃ o =>
      (o = none ∧ (blocksOf cb).length ≤ index.val) ∨
        ∃ (b : client_blocks.BlockRefCore) (e : Std.U64), o = some (b.clock, e) ∧
          (blocksOf cb)[index.val]? = some b ∧
          e.val = endAt (toBlocks cb) cb.end_clock.val index.val ⦄ := by
  unfold client_blocks.ClientBlocksCore.range
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hge⟩ | ⟨w, e, rfl, hb, he⟩
  · simp only [spec_ok]
    left; exact ⟨trivial, hge⟩
  · dsimp only
    step as ⟨start, hstart⟩
    right
    exact ⟨blockOf w, e, by rw [hstart], hb, he⟩

/-! ## `find`: binary search across chunks and inside the target chunk -/

theorem sorted_chunk {cb : client_blocks.ClientBlocksCore} (hwf : WF cb) {c : Nat}
    {v : alloc.vec.Vec Std.U128} (hc : cb.chunks.val[c]? = some v)
    (hbase : prefixLen cb.chunks.val c ≤ 4294967295)
    {p q : Nat} (hpq : p < q) (hq : q < min (chunkWords v).length (4294967295 - prefixLen cb.chunks.val c)) :
    (blockAt v.val p).clock.val < (blockAt v.val q).clock.val := by
  have hpv : p < v.val.length := by have := length_chunkWords v; omega
  have hqv : q < v.val.length := by have := length_chunkWords v; omega
  obtain ⟨wp, hwp⟩ := get?_some hpv
  obtain ⟨wq, hwq⟩ := get?_some hqv
  rw [blockAt_of_get? hwp, blockAt_of_get? hwq]
  exact hwf.timeline.sorted (prefixLen cb.chunks.val c + p) (prefixLen cb.chunks.val c + q)
    (toBlock (blockOf wp)) (toBlock (blockOf wq)) (by omega)
    (by rw [toBlocks_get?, get?_blocksOf_at hc (by omega) (by omega) hwp]; rfl)
    (by rw [toBlocks_get?, get?_blocksOf_at hc (by omega) (by omega) hwq]; rfl)

theorem sorted_between_chunks {cb : client_blocks.ClientBlocksCore} (hwf : WF cb) {c1 c2 o1 o2 : Nat}
    {v1 v2 : alloc.vec.Vec Std.U128} {w1 w2 : Std.U128}
    (hc1 : cb.chunks.val[c1]? = some v1) (hc2 : cb.chunks.val[c2]? = some v2)
    (ho1 : o1 < (chunkWords v1).length) (ho2 : o2 < (chunkWords v2).length)
    (hlt : c1 < c2) (hcap2 : prefixLen cb.chunks.val c2 + o2 < 4294967295)
    (hw1 : v1.val[o1]? = some w1) (hw2 : v2.val[o2]? = some w2) :
    (blockOf w1).clock.val < (blockOf w2).clock.val := by
  have hidx := allWords_chunk_idx_lt (o2 := o2) hc1 hc2 ho1 hlt
  exact hwf.timeline.sorted (prefixLen cb.chunks.val c1 + o1) (prefixLen cb.chunks.val c2 + o2)
    (toBlock (blockOf w1)) (toBlock (blockOf w2)) hidx
    (by rw [toBlocks_get?, get?_blocksOf_at hc1 ho1 (by omega) hw1]; rfl)
    (by rw [toBlocks_get?, get?_blocksOf_at hc2 ho2 hcap2 hw2]; rfl)

theorem holds_from_search_in_chunk {cb : client_blocks.ClientBlocksCore} (hwf : WF cb)
    {c : Nat} {v : alloc.vec.Vec Std.U128} {clock : Std.U64} {r : Std.Usize}
    (hclock : clock.val < cb.end_clock.val)
    (hc : cb.chunks.val[c]? = some v)
    (hbase : prefixLen cb.chunks.val c < 4294967295)
    (hr1 : prefixLen cb.chunks.val c ≤ r.val)
    (hr2 : r.val < prefixLen cb.chunks.val c + min (chunkWords v).length (4294967295 - prefixLen cb.chunks.val c))
    (hle : (blockAt v.val (r.val - prefixLen cb.chunks.val c)).clock.val ≤ clock.val)
    (hgt_in : ∀ j, r.val - prefixLen cb.chunks.val c < j →
      j < min (chunkWords v).length (4294967295 - prefixLen cb.chunks.val c) →
      clock.val < (blockAt v.val j).clock.val)
    (hgt_after : ∀ c' v' w', c < c' → cb.chunks.val[c']? = some v' → 0 < (chunkWords v').length →
      prefixLen cb.chunks.val c' < 4294967295 → v'.val[0]? = some w' → clock.val < (blockOf w').clock.val) :
    Holds (toBlocks cb) cb.end_clock.val r.val clock.val := by
  have hoff_cw : r.val - prefixLen cb.chunks.val c < (chunkWords v).length := by omega
  have hoff_v : r.val - prefixLen cb.chunks.val c < v.val.length := by have := length_chunkWords v; omega
  obtain ⟨wr, hwr⟩ := get?_some hoff_v
  have hbr : (blocksOf cb)[r.val]? = some (blockOf wr) := by
    have e : prefixLen cb.chunks.val c + (r.val - prefixLen cb.chunks.val c) = r.val := by omega
    rw [← e]
    exact get?_blocksOf_at hc hoff_cw (by omega) hwr
  refine ⟨toBlock (blockOf wr), by rw [toBlocks_get?, hbr]; rfl, ?_, ?_⟩
  · show (blockOf wr).clock.val ≤ clock.val
    rw [← blockAt_of_get? hwr]; exact hle
  · cases hnext : (blocksOf cb)[r.val + 1]? with
    | none => rw [endAt_toBlocks_none hnext]; exact hclock
    | some bn =>
      rw [endAt_toBlocks_some hnext]
      have hr1_lt : r.val + 1 < (blocksOf cb).length := get?_lt hnext
      have hr1_max : r.val + 1 < 4294967295 := by have := length_blocksOf_le cb; omega
      have hr1_all : r.val + 1 < (allWords cb.chunks.val).length := by rw [length_blocksOf] at hr1_lt; omega
      obtain ⟨cn, on_, vn, hcn, hon, hidxn⟩ := exists_chunk_of_allWords cb.chunks.val (r.val + 1) hr1_all
      obtain ⟨wn, hwn⟩ := get?_some (by have := length_chunkWords vn; omega : on_ < vn.val.length)
      have hbn := get?_blocksOf_at hcn hon (by omega) hwn
      rw [hidxn, hnext] at hbn; cases hbn
      by_cases hltc : cn < c
      · exfalso; have := allWords_chunk_idx_lt (o2 := r.val - prefixLen cb.chunks.val c) hcn hc hon hltc; omega
      · by_cases heqc : cn = c
        · subst heqc; rw [hc] at hcn; cases hcn
          have := hgt_in on_ (by omega) (by omega)
          rw [blockAt_of_get? hwn] at this; exact this
        · have hgtc : c < cn := by omega
          obtain ⟨w0, hw0⟩ := get?_some (by have := length_chunkWords vn; omega : 0 < vn.val.length)
          have h0gt := hgt_after cn vn w0 hgtc hcn (by omega) (by omega) hw0
          by_cases ho0 : on_ = 0
          · rw [ho0, hw0] at hwn; cases hwn; exact h0gt
          · have hlt0 := sorted_chunk hwf hcn (by omega) (p := 0) (q := on_) (by omega) (by omega)
            rw [blockAt_of_get? hw0, blockAt_of_get? hwn] at hlt0
            omega

theorem find_chunk_loop_spec (cb : client_blocks.ClientBlocksCore) (clock : Std.U64)
    (lo hi : Std.Usize) (best : Option Std.Usize) (limit : Nat)
    (hwf : WF cb) (hlim_len : limit ≤ cb.chunks.val.length)
    (hlim_cap : prefixLen cb.chunks.val limit ≤ 4294967295)
    (hinv : lo.val ≤ hi.val ∧ hi.val ≤ limit ∧
      (∀ k v w, hi.val ≤ k → k < limit → cb.chunks.val[k]? = some v →
        0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ∧
      ((best = none ∧ ∀ k v, k < lo.val → cb.chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
       (∃ b vb wb, best = some b ∧ b.val < lo.val ∧ cb.chunks.val[b.val]? = some vb ∧
         0 < (chunkWords vb).length ∧ vb.val[0]? = some wb ∧ (blockOf wb).clock.val ≤ clock.val ∧
         ∀ k v, b.val < k → k < lo.val → cb.chunks.val[k]? = some v → (chunkWords v).length = 0))) :
    client_blocks.ClientBlocksCore.find_chunk_loop cb clock lo hi best ⦃ o =>
      (o = none ∧ ∀ k v w, k < limit → cb.chunks.val[k]? = some v →
        0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ∨
      (∃ c vc wc, o = some c ∧ c.val < limit ∧ cb.chunks.val[c.val]? = some vc ∧
        0 < (chunkWords vc).length ∧ vc.val[0]? = some wc ∧ (blockOf wc).clock.val ≤ clock.val ∧
        ∀ k v w, c.val < k → k < limit → cb.chunks.val[k]? = some v →
          0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ⦄ := by
  unfold client_blocks.ClientBlocksCore.find_chunk_loop
  refine loop.spec_decr_nat
    (fun ((l, h, _) : Std.Usize × Std.Usize × Option Std.Usize) => h.val - l.val)
    (fun ((l, h, b) : Std.Usize × Std.Usize × Option Std.Usize) =>
      l.val ≤ h.val ∧ h.val ≤ limit ∧
      (∀ k v w, h.val ≤ k → k < limit → cb.chunks.val[k]? = some v →
        0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ∧
      ((b = none ∧ ∀ k v, k < l.val → cb.chunks.val[k]? = some v → (chunkWords v).length = 0) ∨
       (∃ bc vb wb, b = some bc ∧ bc.val < l.val ∧ cb.chunks.val[bc.val]? = some vb ∧
         0 < (chunkWords vb).length ∧ vb.val[0]? = some wb ∧ (blockOf wb).clock.val ≤ clock.val ∧
         ∀ k v, bc.val < k → k < l.val → cb.chunks.val[k]? = some v → (chunkWords v).length = 0)))
    (fun (o : Option Std.Usize) =>
      (o = none ∧ ∀ k v w, k < limit → cb.chunks.val[k]? = some v →
        0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ∨
      (∃ c vc wc, o = some c ∧ c.val < limit ∧ cb.chunks.val[c.val]? = some vc ∧
        0 < (chunkWords vc).length ∧ vc.val[0]? = some wc ∧ (blockOf wc).clock.val ≤ clock.val ∧
        ∀ k v w, c.val < k → k < limit → cb.chunks.val[k]? = some v →
          0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val))
    _ (lo, hi, best) ?_ hinv
  intro ⟨l, h, b⟩ ⟨hlh, hhl, hhi_gt, hbest⟩
  unfold client_blocks.ClientBlocksCore.find_chunk_loop.body
  simp only
  by_cases hlt : l < h
  · simp only [hlt, ↓reduceIte]
    have hlhv : l.val < h.val := by scalar_tac
    step as ⟨d, hd⟩
    step as ⟨half, hhalf⟩
    step as ⟨mid, hmid⟩
    have hmlo : l.val ≤ mid.val := by scalar_tac
    have hmhi : mid.val < h.val := by scalar_tac
    step with next_non_empty_spec (alloc.vec.Vec.deref cb.chunks) mid h (by omega) (by simp; omega)
      as ⟨o, ho⟩
    rcases ho with ⟨rfl, hemp⟩ | ⟨p, vp, rfl, hmp, hph, hgv, hpos, hemp⟩
    · simp only [spec_ok]
      refine ⟨hmlo, by omega, ?_, hbest, by omega⟩
      intro k v w hk1 hk2 hkv hkp hkw
      by_cases hkh : k < h.val
      · exfalso; have := hemp k hk1 hkh v (by simpa using hkv); omega
      · exact hhi_gt k v w (by omega) hk2 hkv hkp hkw
    · simp only []
      have hgv' : cb.chunks.val[p.val]? = some vp := by simpa using hgv
      have hplt : p.val < cb.chunks.val.length := get?_lt hgv'
      step as ⟨v1, hv1⟩
      have hv1eq : v1 = vp := by
        have := get?_at hplt hv1; rw [hgv'] at this; exact Option.some.inj this.symm
      have h0lt : (0#usize : Std.Usize).val < v1.val.length := by
        rw [hv1eq]; have := length_chunkWords vp; scalar_tac
      step as ⟨wp, hwp⟩
      have hgwp : vp.val[0]? = some wp := by
        have := get?_at h0lt hwp; rw [hv1eq] at this; simpa using this
      step as ⟨cp, hcp⟩
      by_cases hle : cp <= clock
      · simp only [hle, ↓reduceIte]
        have hp_max : p.val < Std.Usize.max := by have := cb.chunks.property; omega
        step as ⟨lo1, hlo1⟩
        have hlo1v : lo1.val = p.val + 1 := by scalar_tac
        refine ⟨by omega, hhl, hhi_gt, Or.inr ⟨p, vp, wp, rfl, by omega, hgv', hpos, hgwp,
          by rw [← hcp]; scalar_tac, fun k _ hk1 hk2 => by omega⟩, by omega⟩
      · simp only [hle, ↓reduceIte, spec_ok]
        have hpgt : clock.val < (blockOf wp).clock.val := by rw [← hcp]; scalar_tac
        refine ⟨hmlo, by omega, ?_, hbest, by omega⟩
        intro k v w hk1 hk2 hkv hkp hkw
        by_cases hkh : k < h.val
        · by_cases hkp' : k < p.val
          · exfalso; have := hemp k hk1 hkp' v (by simpa using hkv); omega
          · by_cases ekp : k = p.val
            · subst ekp; rw [hgv'] at hkv; cases hkv; rw [hgwp] at hkw; cases hkw; exact hpgt
            · have hp_cap : prefixLen cb.chunks.val k + 0 < 4294967295 := by
                have h1 := prefixLen_succ hkv
                have h2 := prefixLen_mono cb.chunks.val (by omega : k + 1 ≤ limit)
                omega
              have := sorted_between_chunks hwf hgv' hkv hpos hkp (by omega) hp_cap hgwp hkw
              omega
        · exact hhi_gt k v w (by omega) hk2 hkv hkp hkw
  · simp only [hlt, ↓reduceIte, spec_ok]
    have heq : l.val = h.val := by scalar_tac
    rcases hbest with ⟨rfl, hemp⟩ | ⟨bc, vb, wb, rfl, hbl, hgvb, hpos, hgwb, hble, hemp⟩
    · left
      refine ⟨rfl, fun k v w hk hkv hkp hkw => ?_⟩
      by_cases hkl : k < l.val
      · exfalso; have := hemp k v hkl hkv; omega
      · exact hhi_gt k v w (by omega) hk hkv hkp hkw
    · right
      refine ⟨bc, vb, wb, rfl, by omega, hgvb, hpos, hgwb, hble, fun k v w hk1 hk2 hkv hkp hkw => ?_⟩
      by_cases hkl : k < l.val
      · exfalso; have := hemp k v hk1 hkl hkv; omega
      · exact hhi_gt k v w (by omega) hk2 hkv hkp hkw

theorem find_chunk_spec (cb : client_blocks.ClientBlocksCore) (clock : Std.U64) (limit_c : Std.Usize)
    (hwf : WF cb) (hlim_len : limit_c.val ≤ cb.chunks.val.length)
    (hlim_cap : prefixLen cb.chunks.val limit_c.val ≤ 4294967295) :
    client_blocks.ClientBlocksCore.find_chunk cb clock limit_c ⦃ o =>
      (o = none ∧ ∀ k v w, k < limit_c.val → cb.chunks.val[k]? = some v →
        0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ∨
      (∃ c vc wc, o = some c ∧ c.val < limit_c.val ∧ cb.chunks.val[c.val]? = some vc ∧
        0 < (chunkWords vc).length ∧ vc.val[0]? = some wc ∧ (blockOf wc).clock.val ≤ clock.val ∧
        ∀ k v w, c.val < k → k < limit_c.val → cb.chunks.val[k]? = some v →
          0 < (chunkWords v).length → v.val[0]? = some w → clock.val < (blockOf w).clock.val) ⦄ :=
  find_chunk_loop_spec cb clock 0#usize limit_c none limit_c.val hwf hlim_len hlim_cap
    ⟨by scalar_tac, Nat.le_refl _, fun _ _ _ h1 h2 => by omega, Or.inl ⟨rfl, fun _ _ h => by scalar_tac⟩⟩

theorem no_holds_of_all_gt {cb : client_blocks.ClientBlocksCore} {clock : Std.U64}
    (hgt : ∀ c v o w, cb.chunks.val[c]? = some v → o < (chunkWords v).length →
      prefixLen cb.chunks.val c + o < 4294967295 → v.val[o]? = some w →
      clock.val < (blockOf w).clock.val) :
    ∀ p, ¬ Holds (toBlocks cb) cb.end_clock.val p clock.val := by
  rintro p ⟨a, ha, hle, _⟩
  rw [toBlocks_get?] at ha
  cases hb : (blocksOf cb)[p]? with
  | none => rw [hb] at ha; cases ha
  | some blk =>
    rw [hb] at ha; cases ha
    have hplt : p < (blocksOf cb).length := get?_lt hb
    have hpmax : p < 4294967295 := by have := length_blocksOf_le cb; omega
    have hpall : p < (allWords cb.chunks.val).length := by rw [length_blocksOf] at hplt; omega
    obtain ⟨c, o, v, hc, ho, hidx⟩ := exists_chunk_of_allWords cb.chunks.val p hpall
    obtain ⟨w, hw⟩ := get?_some (by have := length_chunkWords v; omega : o < v.val.length)
    have hbw := get?_blocksOf_at hc ho (by omega) hw
    rw [hidx, hb] at hbw; cases hbw
    have := hgt c v o w hc ho (by omega) hw
    have hle' : (blockOf w).clock.val ≤ clock.val := hle
    omega

theorem find_capped_spec (cb : client_blocks.ClientBlocksCore) (cap_c cap_base : Std.Usize)
    (clock : Std.U64) (cv : alloc.vec.Vec Std.U128)
    (hwf : WF cb) (hclock : clock.val < cb.end_clock.val)
    (hcv : cb.chunks.val[cap_c.val]? = some cv)
    (hbase : cap_base.val = prefixLen cb.chunks.val cap_c.val)
    (hblt : cap_base.val < 4294967295)
    (hge : 4294967295 ≤ cap_base.val + (chunkWords cv).length) :
    client_blocks.ClientBlocksCore.find_capped cb cap_c cap_base clock ⦃ o =>
      (o = none ∧ ∀ p, ¬ Holds (toBlocks cb) cb.end_clock.val p clock.val) ∨
        ∃ p : Std.Usize, o = some p ∧ Holds (toBlocks cb) cb.end_clock.val p.val clock.val ⦄ := by
  unfold client_blocks.ClientBlocksCore.find_capped
  have hclt : cap_c.val < cb.chunks.val.length := get?_lt hcv
  have hpos_cv : 0 < (chunkWords cv).length := by omega
  have h0_cv : (0#usize : Std.Usize).val < cv.val.length := by have := length_chunkWords cv; scalar_tac
  step as ⟨v1, hv1⟩
  have hv1eq : v1 = cv := by
    have := get?_at hclt hv1; rw [hcv] at this; exact Option.some.inj this.symm
  step as ⟨w0, hw0⟩
  have hgw0 : cv.val[0]? = some w0 := by
    have := get?_at (by rw [hv1eq]; exact h0_cv) hw0; rw [hv1eq] at this; simpa using this
  step as ⟨c0, hc0⟩
  by_cases hle : c0 <= clock
  · simp only [hle, ↓reduceIte]
    have hsorted : ∀ p q, p < q → q < min (min (alloc.vec.Vec.deref v1).val.length 256) (4294967295 - cap_base.val) →
        (blockAt (alloc.vec.Vec.deref v1).val p).clock.val < (blockAt (alloc.vec.Vec.deref v1).val q).clock.val := by
      intro p q hpq hq
      simp only [vec_deref_val, hv1eq] at hq ⊢
      exact sorted_chunk hwf hcv (by omega) hpq (by rw [length_chunkWords]; omega)
    step with search_in_chunk_spec (alloc.vec.Vec.deref v1) cap_base clock (by omega) hsorted as ⟨o, ho⟩
    simp only [vec_deref_val, hv1eq] at ho
    rcases ho with ⟨rfl, hgt⟩ | ⟨r, rfl, hr1, hr2, hrle, hrgt⟩
    · exfalso
      have h0gt := hgt 0 (by omega)
      rw [blockAt_of_get? hgw0] at h0gt
      have h0le : (blockOf w0).clock.val ≤ clock.val := by rw [← hc0]; scalar_tac
      omega
    · right
      refine ⟨r, rfl, holds_from_search_in_chunk hwf hclock hcv (by rw [← hbase]; exact hblt) (by omega)
        (by rw [length_chunkWords]; omega) (by rw [← hbase]; exact hrle)
        (fun j hj1 hj2 => by rw [← hbase] at hj1 hj2; exact hrgt j (by omega) (by rw [length_chunkWords] at hj2; omega))
        (fun c' v' w' hlt' hc' _ hcap' _ => ?_)⟩
      exfalso
      have h1 := prefixLen_succ hcv
      have h2 := prefixLen_mono cb.chunks.val (by omega : cap_c.val + 1 ≤ c')
      omega
  · simp only [hle, ↓reduceIte]
    have h0gt : clock.val < (blockOf w0).clock.val := by rw [← hc0]; scalar_tac
    step with find_chunk_spec cb clock cap_c hwf (by omega) (by omega) as ⟨o, ho⟩
    rcases ho with ⟨rfl, hall_gt⟩ | ⟨c, vc, wc, rfl, hcltc, hgvc, hposc, hgwc, hcle, hgt_mid⟩
    · simp only [spec_ok]
      left
      refine ⟨trivial, no_holds_of_all_gt ?_⟩
      intro k vk ok wk hkv hok hcapk hwk
      obtain ⟨wk0, hwk0⟩ := get?_some (by have := length_chunkWords vk; omega : 0 < vk.val.length)
      have hgt0 : clock.val < (blockOf wk0).clock.val := by
        by_cases hkc : k < cap_c.val
        · exact hall_gt k vk wk0 hkc hkv (by omega) hwk0
        · by_cases ekc : k = cap_c.val
          · subst ekc; rw [hcv] at hkv; cases hkv; rw [hgw0] at hwk0; cases hwk0; exact h0gt
          · exfalso
            have h1 := prefixLen_succ hcv
            have h2 := prefixLen_mono cb.chunks.val (by omega : cap_c.val + 1 ≤ k)
            omega
      by_cases eok : ok = 0
      · rw [eok, hwk0] at hwk; cases hwk; exact hgt0
      · have := sorted_chunk hwf hkv (by omega) (p := 0) (q := ok) (by omega) (by omega)
        rw [blockAt_of_get? hwk0, blockAt_of_get? hwk] at this; omega
    · simp only []
      have hclt' : c.val < cb.chunks.val.length := get?_lt hgvc
      have hcpref : prefixLen cb.chunks.val c.val < 4294967295 := by
        have := prefixLen_mono cb.chunks.val (by omega : c.val ≤ cap_c.val); omega
      step with sum_prefix_len_spec (alloc.vec.Vec.deref cb.chunks) c (by simp; omega) as ⟨base, hbasec⟩
      have hbv : base.val = prefixLen cb.chunks.val c.val := by
        have : base.val = min (prefixLen cb.chunks.val c.val) 4294967295 := by simpa using hbasec
        omega
      step as ⟨v2, hv2⟩
      have hv2eq : v2 = vc := by
        have := get?_at hclt' hv2; rw [hgvc] at this; exact Option.some.inj this.symm
      have hsorted : ∀ p q, p < q → q < min (min (alloc.vec.Vec.deref v2).val.length 256) (4294967295 - base.val) →
          (blockAt (alloc.vec.Vec.deref v2).val p).clock.val < (blockAt (alloc.vec.Vec.deref v2).val q).clock.val := by
        intro p q hpq hq
        simp only [vec_deref_val, hv2eq] at hq ⊢
        exact sorted_chunk hwf hgvc (by omega) hpq (by rw [length_chunkWords]; omega)
      step with search_in_chunk_spec (alloc.vec.Vec.deref v2) base clock (by omega) hsorted as ⟨o2, ho2⟩
      simp only [vec_deref_val, hv2eq] at ho2
      rcases ho2 with ⟨rfl, hgt⟩ | ⟨r, rfl, hr1, hr2, hrle, hrgt⟩
      · exfalso
        have hgt0 := hgt 0 (by rw [← length_chunkWords]; omega)
        rw [blockAt_of_get? hgwc] at hgt0; omega
      · right
        refine ⟨r, rfl, holds_from_search_in_chunk hwf hclock hgvc hcpref (by omega)
          (by rw [length_chunkWords]; omega) (by rw [← hbv]; exact hrle)
          (fun j hj1 hj2 => by rw [← hbv] at hj1 hj2; exact hrgt j (by omega) (by rw [length_chunkWords] at hj2; omega))
          (fun c' v' w' hlt' hc' hpos' hcap' hw' => ?_)⟩
        by_cases hltcap : c' < cap_c.val
        · exact hgt_mid c' v' w' hlt' hltcap hc' hpos' hw'
        · by_cases eqcap : c' = cap_c.val
          · subst eqcap; rw [hcv] at hc'; cases hc'; rw [hgw0] at hw'; cases hw'; exact h0gt
          · exfalso
            have h1 := prefixLen_succ hcv
            have h2 := prefixLen_mono cb.chunks.val (by omega : cap_c.val + 1 ≤ c')
            omega

@[step]
theorem find_spec (cb : client_blocks.ClientBlocksCore) (clock : Std.U64) (hwf : WF cb) :
    client_blocks.ClientBlocksCore.find cb clock ⦃ o =>
      (o = none ∧ ∀ p, ¬ Holds (toBlocks cb) cb.end_clock.val p clock.val) ∨
        ∃ p : Std.Usize, o = some p ∧ Holds (toBlocks cb) cb.end_clock.val p.val clock.val ⦄ := by
  unfold client_blocks.ClientBlocksCore.find
  simp only [client_blocks.MAX_FAST_CHUNKS]
  by_cases hge : clock >= cb.end_clock
  · simp only [hge, ↓reduceIte, spec_ok]
    left
    refine ⟨trivial, ?_⟩
    rintro p ⟨a, _, _, hlt⟩
    have := hwf.timeline.end_le_stop p
    have : cb.end_clock.val ≤ clock.val := by scalar_tac
    omega
  · simp only [hge, ↓reduceIte]
    have hclock : clock.val < cb.end_clock.val := by scalar_tac
    by_cases hn0 : alloc.vec.Vec.len cb.chunks = 0#usize
    · simp only [hn0, ↓reduceIte, spec_ok]
      have hnil : cb.chunks.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
      left
      refine ⟨trivial, ?_⟩
      rintro p ⟨a, ha, _, _⟩
      simp [toBlocks, blocksOf, wordsOf, allWords, hnil] at ha
    · simp only [hn0, ↓reduceIte]
      by_cases hn1 : alloc.vec.Vec.len cb.chunks = 1#usize
      · simp only [hn1, ↓reduceIte]
        have hlen1 : cb.chunks.val.length = 1 := by scalar_tac
        step as ⟨v, hv⟩
        have hgv : cb.chunks.val[0]? = some v := by
          have h0 : (0#usize : Std.Usize).val < cb.chunks.val.length := by simp; omega
          have := get?_at h0 hv
          simpa using this
        have hsorted : ∀ p q, p < q → q < min (min (alloc.vec.Vec.deref v).val.length 256) (4294967295 - (0#usize : Std.Usize).val) →
            (blockAt (alloc.vec.Vec.deref v).val p).clock.val < (blockAt (alloc.vec.Vec.deref v).val q).clock.val := by
          intro p q hpq hq
          simp only [vec_deref_val] at hq ⊢
          have := sorted_chunk hwf hgv (by simp [prefixLen_zero]) hpq
            (by rw [length_chunkWords, prefixLen_zero]; scalar_tac)
          exact this
        step with search_in_chunk_spec (alloc.vec.Vec.deref v) 0#usize clock (by scalar_tac) hsorted as ⟨o, ho⟩
        simp only [vec_deref_val] at ho
        rcases ho with ⟨rfl, hgt⟩ | ⟨r, rfl, hr1, hr2, hrle, hrgt⟩
        · left
          refine ⟨rfl, no_holds_of_all_gt ?_⟩
          intro c u ok wk hcu hok hcapk hwk
          have hc0 : c = 0 := by have := get?_lt hcu; omega
          subst hc0; rw [hgv] at hcu; cases hcu
          have := hgt ok (by rw [← length_chunkWords]; scalar_tac)
          rw [blockAt_of_get? hwk] at this; exact this
        · right
          simp only [Nat.zero_add, Nat.sub_zero] at hr1 hr2 hrle hrgt
          refine ⟨r, rfl, holds_from_search_in_chunk hwf hclock hgv (by simp [prefixLen_zero])
            (by simp [prefixLen_zero]) (by rw [prefixLen_zero, length_chunkWords]; omega)
            (by rw [prefixLen_zero]; exact hrle)
            (fun j hj1 hj2 => by rw [prefixLen_zero] at hj1 hj2; exact hrgt j hj1 (by rw [length_chunkWords] at hj2; omega))
            (fun c' _ _ hlt' hc' _ _ _ => by have := get?_lt hc'; omega)⟩
      · simp only [hn1, ↓reduceIte]
        have huncapped : (allWords cb.chunks.val).length < 4294967295 →
            (do
              let s := alloc.vec.Vec.deref cb.chunks
              let o ← client_blocks.prev_non_empty s (alloc.vec.Vec.len cb.chunks)
              match o with
              | none => ok none
              | some c =>
                let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U128)) cb.chunks c
                let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v 0#usize
                let i1 ← client_blocks.clock_of i
                if i1 <= clock
                then
                  let s1 := alloc.vec.Vec.deref cb.chunks
                  let base ← client_blocks.sum_prefix_len s1 c
                  let s2 := alloc.vec.Vec.deref v
                  client_blocks.search_in_chunk s2 base clock
                else
                  let o1 ← client_blocks.ClientBlocksCore.find_chunk cb clock c
                  match o1 with
                  | none => ok none
                  | some c1 =>
                    let s1 := alloc.vec.Vec.deref cb.chunks
                    let base ← client_blocks.sum_prefix_len s1 c1
                    let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U128)) cb.chunks c1
                    let s2 := alloc.vec.Vec.deref v1
                    client_blocks.search_in_chunk s2 base clock) ⦃ o =>
              (o = none ∧ ∀ p, ¬ Holds (toBlocks cb) cb.end_clock.val p clock.val) ∨
                ∃ p : Std.Usize, o = some p ∧ Holds (toBlocks cb) cb.end_clock.val p.val clock.val ⦄ := by
          intro hall_lt
          step with prev_non_empty_spec (alloc.vec.Vec.deref cb.chunks) (alloc.vec.Vec.len cb.chunks) (by simp)
            as ⟨o, ho⟩
          rcases ho with ⟨rfl, hemp⟩ | ⟨last_c, vlast, rfl, hclt, hgv, hpos, hemp⟩
          · simp only [spec_ok]
            left
            refine ⟨trivial, no_holds_of_all_gt ?_⟩
            intro c u ok _ hcu hok _ _
            exfalso; have := hemp c (by have := get?_lt hcu; simpa using this) u (by simpa using hcu); omega
          · simp only []
            have hgv' : cb.chunks.val[last_c.val]? = some vlast := by simpa using hgv
            have hclt' : last_c.val < cb.chunks.val.length := get?_lt hgv'
            have h0lt : (0#usize : Std.Usize).val < vlast.val.length := by have := length_chunkWords vlast; scalar_tac
            step as ⟨v1, hv1⟩
            have hv1eq : v1 = vlast := by
              have := get?_at hclt' hv1; rw [hgv'] at this; exact Option.some.inj this.symm
            step as ⟨w0, hw0⟩
            have hgw0 : vlast.val[0]? = some w0 := by
              have := get?_at (by rw [hv1eq]; exact h0lt) hw0; rw [hv1eq] at this; simpa using this
            step as ⟨c0, hc0⟩
            by_cases hle : c0 <= clock
            · simp only [hle, ↓reduceIte]
              have hpref_lt : prefixLen cb.chunks.val last_c.val < 4294967295 := by
                have := prefixLen_le_allWords cb.chunks.val last_c.val; omega
              step with sum_prefix_len_spec (alloc.vec.Vec.deref cb.chunks) last_c (by simp; omega) as ⟨base, hbase⟩
              have hbv : base.val = prefixLen cb.chunks.val last_c.val := by
                have : base.val = min (prefixLen cb.chunks.val last_c.val) 4294967295 := by simpa using hbase
                omega
              have hsorted : ∀ p q, p < q → q < min (min (alloc.vec.Vec.deref v1).val.length 256) (4294967295 - base.val) →
                  (blockAt (alloc.vec.Vec.deref v1).val p).clock.val < (blockAt (alloc.vec.Vec.deref v1).val q).clock.val := by
                intro p q hpq hq
                simp only [vec_deref_val, hv1eq] at hq ⊢
                exact sorted_chunk hwf hgv' (by omega) hpq (by rw [length_chunkWords]; omega)
              step with search_in_chunk_spec (alloc.vec.Vec.deref v1) base clock (by omega) hsorted as ⟨o2, ho2⟩
              simp only [vec_deref_val, hv1eq] at ho2
              rcases ho2 with ⟨rfl, hgt⟩ | ⟨r, rfl, hr1, hr2, hrle, hrgt⟩
              · exfalso
                have hgt0 := hgt 0 (by rw [← length_chunkWords]; omega)
                rw [blockAt_of_get? hgw0] at hgt0
                have hle0 : (blockOf w0).clock.val ≤ clock.val := by rw [← hc0]; scalar_tac
                omega
              · right
                refine ⟨r, rfl, holds_from_search_in_chunk hwf hclock hgv' hpref_lt (by omega)
                  (by rw [length_chunkWords]; omega) (by rw [← hbv]; exact hrle)
                  (fun j hj1 hj2 => by rw [← hbv] at hj1 hj2; exact hrgt j (by omega) (by rw [length_chunkWords] at hj2; omega))
                  (fun c' v' _ hlt' hc' hpos' _ _ => ?_)⟩
                exfalso
                have := hemp c' hlt' (by have := get?_lt hc'; simpa using this) v' (by simpa using hc'); omega
            · simp only [hle, ↓reduceIte]
              have h0gt : clock.val < (blockOf w0).clock.val := by rw [← hc0]; scalar_tac
              have hlim_cap : prefixLen cb.chunks.val last_c.val ≤ 4294967295 := by
                have := prefixLen_le_allWords cb.chunks.val last_c.val; omega
              step with find_chunk_spec cb clock last_c hwf (by omega) hlim_cap as ⟨o1, ho1⟩
              rcases ho1 with ⟨rfl, hall_gt⟩ | ⟨c1, vc1, wc1, rfl, hc1lt, hgvc1, hpos1, hgwc1, hc1le, hgt_mid⟩
              · simp only [spec_ok]
                left
                refine ⟨trivial, no_holds_of_all_gt ?_⟩
                intro k vk ok wk hkv hok hcapk hwk
                obtain ⟨wk0, hwk0⟩ := get?_some (by have := length_chunkWords vk; omega : 0 < vk.val.length)
                have hgt0 : clock.val < (blockOf wk0).clock.val := by
                  by_cases hkl : k < last_c.val
                  · exact hall_gt k vk wk0 hkl hkv (by omega) hwk0
                  · by_cases ekl : k = last_c.val
                    · subst ekl; rw [hgv'] at hkv; cases hkv; rw [hgw0] at hwk0; cases hwk0; exact h0gt
                    · exfalso
                      have := hemp k (by omega) (by have := get?_lt hkv; simpa using this) vk (by simpa using hkv); omega
                by_cases eok : ok = 0
                · rw [eok, hwk0] at hwk; cases hwk; exact hgt0
                · have := sorted_chunk hwf hkv (by omega) (p := 0) (q := ok) (by omega) (by omega)
                  rw [blockAt_of_get? hwk0, blockAt_of_get? hwk] at this; omega
              · simp only []
                have hc1lt' : c1.val < cb.chunks.val.length := get?_lt hgvc1
                have hcpref : prefixLen cb.chunks.val c1.val < 4294967295 := by
                  have := prefixLen_le_allWords cb.chunks.val c1.val; omega
                step with sum_prefix_len_spec (alloc.vec.Vec.deref cb.chunks) c1 (by simp; omega) as ⟨base, hbasec⟩
                have hbv : base.val = prefixLen cb.chunks.val c1.val := by
                  have : base.val = min (prefixLen cb.chunks.val c1.val) 4294967295 := by simpa using hbasec
                  omega
                step as ⟨v2, hv2⟩
                have hv2eq : v2 = vc1 := by
                  have := get?_at hc1lt' hv2; rw [hgvc1] at this; exact Option.some.inj this.symm
                have hsorted : ∀ p q, p < q → q < min (min (alloc.vec.Vec.deref v2).val.length 256) (4294967295 - base.val) →
                    (blockAt (alloc.vec.Vec.deref v2).val p).clock.val < (blockAt (alloc.vec.Vec.deref v2).val q).clock.val := by
                  intro p q hpq hq
                  simp only [vec_deref_val, hv2eq] at hq ⊢
                  exact sorted_chunk hwf hgvc1 (by omega) hpq (by rw [length_chunkWords]; omega)
                step with search_in_chunk_spec (alloc.vec.Vec.deref v2) base clock (by omega) hsorted as ⟨o2, ho2⟩
                simp only [vec_deref_val, hv2eq] at ho2
                rcases ho2 with ⟨rfl, hgt⟩ | ⟨r, rfl, hr1, hr2, hrle, hrgt⟩
                · exfalso
                  have hgt0 := hgt 0 (by rw [← length_chunkWords]; omega)
                  rw [blockAt_of_get? hgwc1] at hgt0; omega
                · right
                  refine ⟨r, rfl, holds_from_search_in_chunk hwf hclock hgvc1 hcpref (by omega)
                    (by rw [length_chunkWords]; omega) (by rw [← hbv]; exact hrle)
                    (fun j hj1 hj2 => by rw [← hbv] at hj1 hj2; exact hrgt j (by omega) (by rw [length_chunkWords] at hj2; omega))
                    (fun c' v' w' hlt' hc' hpos' _ hw' => ?_)⟩
                  by_cases hltl : c' < last_c.val
                  · exact hgt_mid c' v' w' hlt' hltl hc' hpos' hw'
                  · by_cases eql : c' = last_c.val
                    · subst eql; rw [hgv'] at hc'; cases hc'; rw [hgw0] at hw'; cases hw'; exact h0gt
                    · exfalso
                      have := hemp c' (by omega) (by have := get?_lt hc'; simpa using this) v' (by simpa using hc'); omega
        by_cases hfast : alloc.vec.Vec.len cb.chunks >= 16777214#usize
        · simp only [hfast, ↓reduceIte]
          step as ⟨o, ho⟩
          rcases ho with ⟨rfl, hall_lt⟩ | ⟨cap_c, cap_base, cv, rfl, hcv, hbase, hblt, hge'⟩
          · exact huncapped hall_lt
          · exact find_capped_spec cb cap_c cap_base clock cv hwf hclock hcv hbase hblt hge'
        · simp only [hfast, ↓reduceIte]
          exact huncapped (allWords_lt_max_of_fast (by scalar_tac))

/-! ## `append` -/

structure AppendPost (cb : client_blocks.ClientBlocksCore) (block : client_blocks.BlockRefCore)
    (len : Std.U64) (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    0 < len.val ∧ ((blocksOf cb) = [] ∨ block.clock = cb.end_clock) ∧
      (blocksOf cb') = (blocksOf cb) ++ [block] ∧ cb'.end_clock.val = block.clock.val + len.val
  accepts : 0 < len.val → ((blocksOf cb) = [] ∨ block.clock = cb.end_clock) →
    block.clock.val + len.val ≤ Std.U64.max → (blocksOf cb).length < 4294967295 →
    r = core.result.Result.Ok ()

@[step]
theorem append_spec (cb : client_blocks.ClientBlocksCore) (block : client_blocks.BlockRefCore)
    (len : Std.U64) :
    client_blocks.ClientBlocksCore.append cb block len ⦃ r cb' => AppendPost cb block len r cb' ⦄ := by
  have hMax : (core.num.U64.MAX : Std.U64).val = 2 ^ 64 - 1 := by decide
  have hRMax : Std.U64.rMax = 2 ^ 64 - 1 := by decide
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  have htail : 0 < len.val → (blocksOf cb = [] ∨ block.clock = cb.end_clock) →
      (do
        let i ← core.num.U64.MAX - block.clock
        if len > i
        then ok (core.result.Result.Err client_blocks.StoreError.ClockOverflow, cb)
        else
          let i1 := alloc.vec.Vec.len cb.chunks
          if i1 >= client_blocks.MAX_FAST_CHUNKS
          then
            let i2 ← client_blocks.ClientBlocksCore.len cb
            if i2 >= client_blocks.MAX_BLOCKS
            then ok (core.result.Result.Err client_blocks.StoreError.Capacity, cb)
            else
              let self1 ← client_blocks.ClientBlocksCore.compact_empty_chunks cb
              let word ← client_blocks.pack block
              let self2 ← client_blocks.ClientBlocksCore.push_word self1 word
              let i3 ← block.clock + len
              ok (core.result.Result.Ok (), { self2 with end_clock := i3 })
          else
            let word ← client_blocks.pack block
            let self1 ← client_blocks.ClientBlocksCore.push_word cb word
            let i2 ← block.clock + len
            ok (core.result.Result.Ok (), { self1 with end_clock := i2 })) ⦃ r cb' =>
        AppendPost cb block len r cb' ⦄ := by
    intro hpos hcont
    simp only [client_blocks.MAX_FAST_CHUNKS, client_blocks.MAX_BLOCKS]
    step as ⟨i, hi⟩
    have hI : i.val = 2 ^ 64 - 1 - block.clock.val := by rw [hi, hRMax]
    by_cases hov : len > i
    · simp only [hov, ↓reduceIte, spec_ok, uncurry'_pair]
      refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ _ hfit _ => ?_⟩
      exfalso; scalar_tac
    · simp only [hov, ↓reduceIte]
      have hfit : block.clock.val + len.val ≤ 2 ^ 64 - 1 := by scalar_tac
      by_cases hfast : alloc.vec.Vec.len cb.chunks >= 16777214#usize
      · simp only [hfast, ↓reduceIte]
        step as ⟨n, hn⟩
        by_cases hfull : n >= 4294967295#usize
        · simp only [hfull, ↓reduceIte, spec_ok, uncurry'_pair]
          refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ _ _ hlt => ?_⟩
          exfalso; scalar_tac
        · simp only [hfull, ↓reduceIte]
          have hbl_lt : (blocksOf cb).length < 4294967295 := by scalar_tac
          have hall_lt : (allWords cb.chunks.val).length < 4294967295 := by
            rw [length_blocksOf] at hbl_lt; omega
          step as ⟨self1, haw1, hch1len, _⟩
          step as ⟨word, hword⟩
          step with push_word_spec self1 word (by omega) as ⟨self2, haw2, _⟩
          step as ⟨ec, hec⟩
          refine ⟨(fun _ h => nomatch h), fun _ => ⟨hpos, hcont, ?_, by scalar_tac⟩, fun _ _ _ _ => rfl⟩
          unfold blocksOf wordsOf
          rw [haw2, haw1, List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega),
              List.take_of_length_le (by omega), List.map_append, List.map_singleton, hword]
      · simp only [hfast, ↓reduceIte]
        have hch_lt : cb.chunks.val.length < 16777214 := by scalar_tac
        have hall_lt : (allWords cb.chunks.val).length < 4294967295 := allWords_lt_max_of_fast hch_lt
        step as ⟨word, hword⟩
        step with push_word_spec cb word (by omega) as ⟨self1, haw1, _⟩
        step as ⟨ec, hec⟩
        refine ⟨(fun _ h => nomatch h), fun _ => ⟨hpos, hcont, ?_, by scalar_tac⟩, fun _ _ _ _ => rfl⟩
        unfold blocksOf wordsOf
        rw [haw1, List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega),
            List.take_of_length_le (by omega), List.map_append, List.map_singleton, hword]
  unfold client_blocks.ClientBlocksCore.append
  by_cases hz : len = 0#u64
  · simp only [hz, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun h _ _ _ => by scalar_tac⟩
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < len.val := by scalar_tac
    step as ⟨empty, hempty⟩
    by_cases he : empty = true
    · simp only [he, ↓reduceIte]
      exact htail hpos (Or.inl (hempty.mp he))
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hne : blocksOf cb ≠ [] := fun h => he (hempty.mpr h)
      by_cases hneq : (block.clock != cb.end_clock) = true
      · rw [ite_eq_left hneq]
        simp only [spec_ok, uncurry'_pair]
        have hcn : block.clock ≠ cb.end_clock := by simpa using hneq
        refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ hc _ _ => ?_⟩
        rcases hc with h1 | h2
        · exact absurd h1 hne
        · exact absurd h2 hcn
      · rw [ite_eq_right hneq]
        have hceq : block.clock = cb.end_clock := UScalar.eq_of_val_eq (by simpa using hneq)
        exact htail hpos (Or.inr hceq)

theorem append_wf {cb cb' : client_blocks.ClientBlocksCore} {block : client_blocks.BlockRefCore}
    {len : Std.U64} {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : AppendPost cb block len r cb') : WF cb' := by
  cases r with
  | Err e => rw [h.err e rfl]; exact hwf
  | Ok u =>
    obtain ⟨hpos, hc, hb, he⟩ := h.ok rfl
    constructor
    rw [toBlocks_of_append hb, he]
    refine hwf.timeline.append ?_ ?_
    · rcases hc with hc | hc
      · left; simp [toBlocks, hc]
      · right; show cb.end_clock.val = block.clock.val; rw [hc]
    · show block.clock.val < block.clock.val + len.val; omega

/-! ## `split_boundary_at` and `split_boundary` -/

structure SplitBoundaryPost (cb : client_blocks.ClientBlocksCore) (index : Std.Usize)
    (clock : Std.U64) (kind : client_blocks.BlockKindCore)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    ∃ b, (blocksOf cb)[index.val]? = some b ∧ b.clock.val < clock.val ∧
      clock.val < endAt (toBlocks cb) cb.end_clock.val index.val ∧
      (blocksOf cb') = insAt (blocksOf cb) (index.val + 1)
        ({ clock := clock, kind := kind } : client_blocks.BlockRefCore) ∧
      cb'.end_clock = cb.end_clock

structure SplitBoundaryAtPost (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize)
    (clock : Std.U64) (kind : client_blocks.BlockKindCore)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    ∃ v b, cb.chunks.val[chunk.val]? = some v ∧ off.val < (chunkWords v).length ∧
      prefixLen cb.chunks.val chunk.val + off.val < 4294967295 ∧
      (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val]? = some b ∧
      b.clock.val < clock.val ∧
      clock.val < endAt (toBlocks cb) cb.end_clock.val (prefixLen cb.chunks.val chunk.val + off.val) ∧
      blocksOf cb' = insAt (blocksOf cb) (prefixLen cb.chunks.val chunk.val + off.val + 1)
        ({ clock := clock, kind := kind } : client_blocks.BlockRefCore) ∧
      cb'.end_clock = cb.end_clock

@[step]
theorem split_boundary_at_spec (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize)
    (clock : Std.U64) (kind : client_blocks.BlockKindCore) :
    client_blocks.ClientBlocksCore.split_boundary_at cb chunk off clock kind ⦃ r cb' =>
      SplitBoundaryAtPost cb chunk off clock kind r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.split_boundary_at
  simp only [client_blocks.MAX_FAST_CHUNKS, client_blocks.MAX_BLOCKS]
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  step as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    obtain ⟨v, hcv, hoff, hcap⟩ := hb.mp hbt
    have hclt : chunk.val < cb.chunks.val.length := get?_lt hcv
    have ho256 : off.val < 256 := Nat.lt_of_lt_of_le hoff (length_chunkWords_le v)
    step as ⟨v1, hv1⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hcv] at this; exact Option.some.inj this.symm
    have ho1lt : off.val < v1.val.length := by rw [hv1eq]; have := length_chunkWords v; omega
    step as ⟨w0, hw0⟩
    have hgw0 : v.val[off.val]? = some w0 := by rw [← hv1eq]; exact get?_at ho1lt hw0
    have hblk := get?_blocksOf_at hcv hoff hcap hgw0
    step as ⟨start, hstart⟩
    step with block_end_at_spec cb chunk off v hcv hoff hcap as ⟨e, he_some, he_none⟩
    have hend : e.val = endAt (toBlocks cb) cb.end_clock.val (prefixLen cb.chunks.val chunk.val + off.val) :=
      endAt_of_block_end he_some he_none
    by_cases h1 : clock <= start
    · simp only [h1, ↓reduceIte, spec_ok, uncurry'_pair]
      exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
    · simp only [h1, ↓reduceIte]
      have hgt1 : (blockOf w0).clock.val < clock.val := by rw [hstart] at h1; scalar_tac
      by_cases h2 : clock >= e
      · simp only [h2, ↓reduceIte, spec_ok, uncurry'_pair]
        exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
      · simp only [h2, ↓reduceIte]
        have hlt2 : clock.val < endAt (toBlocks cb) cb.end_clock.val (prefixLen cb.chunks.val chunk.val + off.val) := by
          rw [← hend]; scalar_tac
        have hins_step : (allWords cb.chunks.val).length < 4294967295 →
            cb.chunks.val.length < Std.Usize.max →
            (do
              let word ← client_blocks.pack { clock := clock, kind := kind }
              let i4 ← off + 1#usize
              let self1 ← client_blocks.ClientBlocksCore.insert_at_chunk cb chunk i4 word
              ok (core.result.Result.Ok (), self1)) ⦃ r cb' =>
              SplitBoundaryAtPost cb chunk off clock kind r cb' ⦄ := by
          intro hall_lt hch_lt
          step as ⟨word, hword⟩
          step as ⟨ins, hins⟩
          have hinsv : ins.val = off.val + 1 := by scalar_tac
          step with insert_at_chunk_spec cb chunk ins word v hcv (by omega) hch_lt as ⟨cb1, haw1, hend1⟩
          refine ⟨(fun _ h => nomatch h), fun _ => ⟨v, blockOf w0, hcv, hoff, hcap, hblk, hgt1, hlt2, ?_, hend1⟩⟩
          unfold blocksOf wordsOf
          rw [haw1, hinsv,
              List.take_of_length_le (by rw [length_insAt]; omega),
              List.take_of_length_le (by omega), map_insAt, hword, Nat.add_assoc]
        by_cases hfast : alloc.vec.Vec.len cb.chunks >= 16777214#usize
        · simp only [hfast, ↓reduceIte]
          step as ⟨n, hn⟩
          by_cases hfull : n >= 4294967295#usize
          · simp only [hfull, ↓reduceIte, spec_ok, uncurry'_pair]
            exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
          · simp only [hfull, ↓reduceIte]
            by_cases hchmax : alloc.vec.Vec.len cb.chunks >= 4294967295#usize
            · simp only [hchmax, ↓reduceIte, spec_ok, uncurry'_pair]
              exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
            · simp only [hchmax, ↓reduceIte]
              have hall_lt : (allWords cb.chunks.val).length < 4294967295 := by
                have : (blocksOf cb).length < 4294967295 := by scalar_tac
                rw [length_blocksOf] at this; omega
              exact hins_step hall_lt (by scalar_tac)
        · simp only [hfast, ↓reduceIte]
          have hch_lt : cb.chunks.val.length < 16777214 := by scalar_tac
          exact hins_step (allWords_lt_max_of_fast hch_lt) (by omega)
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, fun h => nomatch h⟩

theorem split_boundary_at_wf {cb cb' : client_blocks.ClientBlocksCore} {chunk off : Std.Usize}
    {clock : Std.U64} {kind : client_blocks.BlockKindCore}
    {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : SplitBoundaryAtPost cb chunk off clock kind r cb') :
    WF cb' ∧ cb'.end_clock = cb.end_clock := by
  cases r with
  | Err e => rw [h.err e rfl]; exact ⟨hwf, rfl⟩
  | Ok u =>
    obtain ⟨_, b, _, _, _, hb, h1, h2, hbl, he⟩ := h.ok rfl
    refine ⟨⟨?_⟩, he⟩
    rw [toBlocks_of_insAt hbl, he]
    exact hwf.timeline.insert (b := toBlock b) (by rw [toBlocks_get?, hb]; rfl) h1 h2

@[step]
theorem split_boundary_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize)
    (clock : Std.U64) (kind : client_blocks.BlockKindCore) :
    client_blocks.ClientBlocksCore.split_boundary cb index clock kind ⦃ r cb' =>
      SplitBoundaryPost cb index clock kind r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.split_boundary
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, _⟩ | ⟨c, off, v, rfl, hcv, hoff, hsum, hmax⟩
  · simp only [spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
  · simp only []
    refine spec_mono (split_boundary_at_spec cb c off clock kind) ?_
    rintro ⟨r, cb'⟩ hr
    refine ⟨hr.err, fun hok => ?_⟩
    obtain ⟨_, b, _, _, _, hb, h1, h2, hbl, he⟩ := hr.ok hok
    rw [hsum] at hb h2 hbl
    exact ⟨b, hb, h1, h2, hbl, he⟩

theorem split_boundary_wf {cb cb' : client_blocks.ClientBlocksCore} {index : Std.Usize}
    {clock : Std.U64} {kind : client_blocks.BlockKindCore}
    {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : SplitBoundaryPost cb index clock kind r cb') : WF cb' ∧ cb'.end_clock = cb.end_clock := by
  cases r with
  | Err e => rw [h.err e rfl]; exact ⟨hwf, rfl⟩
  | Ok u =>
    obtain ⟨b, hb, h1, h2, hbl, he⟩ := h.ok rfl
    refine ⟨⟨?_⟩, he⟩
    rw [toBlocks_of_insAt hbl, he]
    exact hwf.timeline.insert (b := toBlock b) (by rw [toBlocks_get?, hb]; rfl) h1 h2

/-! ## `shift_boundary_at` -/

structure ShiftBoundaryAtPost (cb : client_blocks.ClientBlocksCore) (c1 o1 c2 o2 : Std.Usize)
    (clock : Std.U64) (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    ∃ b1 b2,
      prefixLen cb.chunks.val c2.val + o2.val = prefixLen cb.chunks.val c1.val + o1.val + 1 ∧
      (blocksOf cb)[prefixLen cb.chunks.val c1.val + o1.val]? = some b1 ∧
      (blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val]? = some b2 ∧
      b1.clock.val < clock.val ∧
      clock.val < endAt (toBlocks cb) cb.end_clock.val (prefixLen cb.chunks.val c2.val + o2.val) ∧
      blocksOf cb' = (blocksOf cb).set (prefixLen cb.chunks.val c2.val + o2.val)
        { clock := clock, kind := b2.kind } ∧
      cb'.end_clock = cb.end_clock

@[step]
theorem shift_boundary_at_spec (cb : client_blocks.ClientBlocksCore) (c1 o1 c2 o2 : Std.Usize)
    (clock : Std.U64) :
    client_blocks.ClientBlocksCore.shift_boundary_at cb c1 o1 c2 o2 clock ⦃ r cb' =>
      ShiftBoundaryAtPost cb c1 o1 c2 o2 clock r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.shift_boundary_at
  step as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    obtain ⟨v1, hc1, ho1, hcap1⟩ := hb.mp hbt
    step as ⟨b1, hb1⟩
    by_cases hb1t : b1 = true
    · simp only [hb1t, ↓reduceIte]
      obtain ⟨v2, hc2, ho2, hcap2⟩ := hb1.mp hb1t
      have hc1lt : c1.val < cb.chunks.val.length := get?_lt hc1
      have hc2lt : c2.val < cb.chunks.val.length := get?_lt hc2
      have ho1_256 : o1.val < 256 := Nat.lt_of_lt_of_le ho1 (length_chunkWords_le v1)
      have hcall : prefixLen cb.chunks.val c2.val + o2.val = prefixLen cb.chunks.val c1.val + o1.val + 1 →
          client_blocks.ClientBlocksCore.shift_boundary_inner cb c1 o1 c2 o2 clock ⦃ r cb' =>
            ShiftBoundaryAtPost cb c1 o1 c2 o2 clock r cb' ⦄ := by
        intro hadj
        obtain ⟨w1, hw1⟩ := get?_some (by have := length_chunkWords v1; omega : o1.val < v1.val.length)
        obtain ⟨w2, hw2⟩ := get?_some (by have := length_chunkWords v2; omega : o2.val < v2.val.length)
        have hblk1 := get?_blocksOf_at hc1 ho1 hcap1 hw1
        have hblk2 := get?_blocksOf_at hc2 ho2 hcap2 hw2
        refine spec_mono (shift_boundary_inner_spec cb c1 o1 c2 o2 clock v1 v2 (blockOf w1) (blockOf w2)
          hc1 ho1 hc2 ho2 hadj hcap2 hblk1 hblk2) ?_
        rintro ⟨r, cb'⟩ ⟨herr, hok, _⟩
        refine ⟨herr, fun h => ?_⟩
        obtain ⟨hgt1, hlt_some, hlt_none, hbl', hend'⟩ := hok h
        have hlt2 : clock.val < endAt (toBlocks cb) cb.end_clock.val (prefixLen cb.chunks.val c2.val + o2.val) := by
          cases hn : (blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val + 1]? with
          | none => rw [endAt_toBlocks_none hn]; exact hlt_none hn
          | some b3 => rw [endAt_toBlocks_some hn]; exact hlt_some b3 hn
        exact ⟨blockOf w1, blockOf w2, hadj, hblk1, hblk2, hgt1, hlt2, hbl', hend'⟩
      step as ⟨u1, hu1⟩
      have hu1eq : u1 = v1 := by
        have := get?_at hc1lt hu1; rw [hc1] at this; exact Option.some.inj this.symm
      step as ⟨l1, hl1⟩
      have hl1v : l1.val = (chunkWords v1).length := by rw [hu1eq] at hl1; rw [length_chunkWords]; simpa using hl1
      by_cases heqc : c1 = c2
      · simp only [heqc, ↓reduceIte]
        step as ⟨i, hi⟩
        have hiv : i.val = o1.val + 1 := by scalar_tac
        by_cases hne : (o2 != i) = true
        · rw [ite_eq_left hne]; simp only [spec_ok, uncurry'_pair]
          exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
        · rw [ite_eq_right hne]
          have ho2eq : o2.val = o1.val + 1 := by
            have : o2 = i := UScalar.eq_of_val_eq (by simpa using hne); rw [this, hiv]
          have hc' := hcall (by rw [heqc, ho2eq]; omega)
          simpa [heqc] using hc'
      · simp only [heqc, ↓reduceIte]
        by_cases hle : c2 <= c1
        · simp only [hle, ↓reduceIte, spec_ok, uncurry'_pair]
          exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
        · simp only [hle, ↓reduceIte]
          have hc12 : c1.val < c2.val := by scalar_tac
          step as ⟨i, hi⟩
          have hiv : i.val = o1.val + 1 := by scalar_tac
          by_cases hne1 : (i != l1) = true
          · rw [ite_eq_left hne1]; simp only [spec_ok, uncurry'_pair]
            exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
          · rw [ite_eq_right hne1]
            have ho1end : o1.val + 1 = (chunkWords v1).length := by
              have : i = l1 := UScalar.eq_of_val_eq (by simpa using hne1); rw [← hiv, this, hl1v]
            by_cases hne2 : (o2 != 0#usize) = true
            · rw [ite_eq_left hne2]; simp only [spec_ok, uncurry'_pair]
              exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
            · rw [ite_eq_right hne2]
              have ho2z : o2.val = 0 := by
                have : o2 = 0#usize := UScalar.eq_of_val_eq (by simpa using hne2); rw [this]; scalar_tac
              have hc1_max : c1.val < Std.Usize.max := by have := cb.chunks.property; omega
              step as ⟨i1, hi1⟩
              have hi1v : i1.val = c1.val + 1 := by scalar_tac
              step with next_non_empty_spec (alloc.vec.Vec.deref cb.chunks) i1 c2 (by omega) (by simp; omega)
                as ⟨o, ho⟩
              unfold core.option.Option.is_some
              rcases ho with ⟨rfl, hemp⟩ | ⟨nc, vnc, rfl, _, _, _, _, _⟩
              · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                have hp1 : prefixLen cb.chunks.val (c1.val + 1) = prefixLen cb.chunks.val c1.val + o1.val + 1 := by
                  rw [prefixLen_succ hc1]; omega
                have hp2 : prefixLen cb.chunks.val (c1.val + 1) = prefixLen cb.chunks.val c2.val :=
                  prefixLen_eq_between (by omega) (fun k hk1 hk2 u hu => hemp k (by omega) hk2 u (by simpa using hu))
                exact hcall (by omega)
              · simp only [Option.isSome_some, ↓reduceIte, spec_ok, uncurry'_pair]
                exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
    · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
      exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, fun h => nomatch h⟩

theorem shift_boundary_at_wf {cb cb' : client_blocks.ClientBlocksCore} {c1 o1 c2 o2 : Std.Usize}
    {clock : Std.U64} {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : ShiftBoundaryAtPost cb c1 o1 c2 o2 clock r cb') :
    WF cb' ∧ cb'.end_clock = cb.end_clock := by
  cases r with
  | Err e => rw [h.err e rfl]; exact ⟨hwf, rfl⟩
  | Ok u =>
    obtain ⟨b1, b2, hadj, hb1, hb2, hgt1, hlt2, hbl, he⟩ := h.ok rfl
    refine ⟨⟨⟨?_, ?_⟩⟩, he⟩
    · intro p q a b hpq ha hb
      let idx := prefixLen cb.chunks.val c2.val + o2.val
      have hlen : idx < (toBlocks cb).length := by rw [toBlocks_length]; exact get?_lt hb2
      rw [toBlocks_of_set hbl, ← set_eq_upd, get?_set] at ha hb
      by_cases hp : p = idx
      · rw [ite_eq_left ⟨hp, hlen⟩] at ha; cases ha
        rw [ite_eq_right (by omega)] at hb
        have hlt_q : clock.val < b.clock := by
          cases hnext : (blocksOf cb)[idx + 1]? with
          | none =>
            have hge := List.getElem?_eq_none_iff.mp hnext
            have := get?_lt hb; rw [toBlocks_length] at this; omega
          | some b3 =>
            rw [endAt_toBlocks_some hnext] at hlt2
            by_cases eq3 : q = idx + 1
            · rw [eq3, toBlocks_get?, hnext] at hb; cases hb; exact hlt2
            · have := hwf.timeline.sorted (idx + 1) q (toBlock b3) b (by omega)
                (by rw [toBlocks_get?, hnext]; rfl) hb
              exact Nat.lt_trans hlt2 this
        exact hlt_q
      · rw [ite_eq_right (fun hc => hp hc.1)] at ha
        by_cases hq : q = idx
        · rw [ite_eq_left ⟨hq, hlen⟩] at hb; cases hb
          have hlt_p : a.clock < clock.val := by
            by_cases ep1 : p = prefixLen cb.chunks.val c1.val + o1.val
            · rw [ep1, toBlocks_get?, hb1] at ha; cases ha; exact hgt1
            · have := hwf.timeline.sorted p (prefixLen cb.chunks.val c1.val + o1.val) a (toBlock b1)
                (by omega) ha (by rw [toBlocks_get?, hb1]; rfl)
              exact Nat.lt_trans this hgt1
          exact hlt_p
        · rw [ite_eq_right (fun hc => hq hc.1)] at hb
          exact hwf.timeline.sorted p q a b hpq ha hb
    · intro p a ha
      let idx := prefixLen cb.chunks.val c2.val + o2.val
      have hlen : idx < (toBlocks cb).length := by rw [toBlocks_length]; exact get?_lt hb2
      rw [toBlocks_of_set hbl, ← set_eq_upd, get?_set] at ha
      rw [he]
      by_cases hp : p = idx
      · rw [ite_eq_left ⟨hp, hlen⟩] at ha; cases ha
        have hle_end := hwf.timeline.end_le_stop idx
        dsimp only [idx] at hle_end
        show clock.val < cb.end_clock.val; omega
      · rw [ite_eq_right (fun hc => hp hc.1)] at ha
        exact hwf.timeline.below p a ha

/-! ## `mark_deleted_at`, `mark_deleted`, `mark_gc_at`, `mark_gc` -/

theorem blocksOf_set_at {cb : client_blocks.ClientBlocksCore} {c o : Nat}
    {v v' : alloc.vec.Vec Std.U128} {ch' : alloc.vec.Vec (alloc.vec.Vec Std.U128)} {w : Std.U128}
    (hc : cb.chunks.val[c]? = some v) (ho : o < (chunkWords v).length)
    (hcap : prefixLen cb.chunks.val c + o < 4294967295)
    (hv' : v'.val = v.val.set o w) (hch' : ch'.val = cb.chunks.val.set c v') :
    blocksOf { cb with chunks := ch' } = (blocksOf cb).set (prefixLen cb.chunks.val c + o) (blockOf w) := by
  have hov : o < v.val.length := by have := length_chunkWords v; omega
  have hcw' : chunkWords v' = (chunkWords v).set o w := by
    unfold chunkWords
    rw [hv']
    apply ext_get?; intro j
    by_cases hj : j < 256
    · rw [List.getElem?_take_of_lt hj, get?_set, get?_set, List.getElem?_take_of_lt hj]
      by_cases ej : j = o
      · rw [ite_eq_left ⟨ej, hov⟩, ite_eq_left ⟨ej, by rw [List.length_take]; have := length_chunkWords v; omega⟩]
      · rw [ite_eq_right (fun h => ej h.1), ite_eq_right (fun h => ej h.1)]
    · rw [get?_take_ge _ (by omega), get?_set, ite_eq_right (by have := length_chunkWords_le v; omega),
          get?_take_ge _ (by omega)]
  have haw' : allWords ch'.val = (allWords cb.chunks.val).set (prefixLen cb.chunks.val c + o) w := by
    rw [hch']; exact allWords_set_word hc ho hcw'
  obtain ⟨w0, hw0⟩ := get?_some hov
  have hall_lt : prefixLen cb.chunks.val c + o < (allWords cb.chunks.val).length :=
    get?_lt (get?_allWords_at_some hc ho hw0)
  apply ext_get?; intro p
  rw [get?_blocksOf, get?_wordsOf, haw', get?_set, get?_set, length_blocksOf]
  by_cases hp : p = prefixLen cb.chunks.val c + o
  · rw [ite_eq_left (by omega), ite_eq_left ⟨hp, hall_lt⟩, ite_eq_left ⟨hp, by omega⟩]; rfl
  · by_cases hpcap : p < 4294967295
    · rw [ite_eq_left hpcap, ite_eq_right (fun h => hp h.1), ite_eq_right (fun h => hp h.1),
          get?_blocksOf, get?_wordsOf, ite_eq_left hpcap]
    · rw [ite_eq_right hpcap, ite_eq_right (fun h => hp h.1),
          get?_blocksOf, get?_wordsOf, ite_eq_right hpcap]

structure MarkDeletedPost (cb : client_blocks.ClientBlocksCore) (index : Std.Usize)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    ∃ b i, (blocksOf cb)[index.val]? = some b ∧ kindSlot b.kind = some i ∧
      (blocksOf cb') = (blocksOf cb).set index.val
        ({ clock := b.clock, kind := client_blocks.BlockKindCore.DeletedItem i } :
          client_blocks.BlockRefCore) ∧
      cb'.end_clock = cb.end_clock
  accepts : ∀ b e, (blocksOf cb)[index.val]? = some b → r = core.result.Result.Err e →
    kindSlot b.kind = none

structure MarkDeletedAtPost (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    ∃ v b i, cb.chunks.val[chunk.val]? = some v ∧ off.val < (chunkWords v).length ∧
      prefixLen cb.chunks.val chunk.val + off.val < 4294967295 ∧
      (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val]? = some b ∧
      kindSlot b.kind = some i ∧
      blocksOf cb' = (blocksOf cb).set (prefixLen cb.chunks.val chunk.val + off.val)
        { clock := b.clock, kind := client_blocks.BlockKindCore.DeletedItem i } ∧
      cb'.end_clock = cb.end_clock
  accepts : ∀ v b e, cb.chunks.val[chunk.val]? = some v → off.val < (chunkWords v).length →
    prefixLen cb.chunks.val chunk.val + off.val < 4294967295 →
    (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val]? = some b →
    r = core.result.Result.Err e → kindSlot b.kind = none

@[step]
theorem mark_deleted_at_spec (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize) :
    client_blocks.ClientBlocksCore.mark_deleted_at cb chunk off ⦃ r cb' =>
      MarkDeletedAtPost cb chunk off r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.mark_deleted_at
  step as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    obtain ⟨v, hcv, hoff, hcap⟩ := hb.mp hbt
    have hclt : chunk.val < cb.chunks.val.length := get?_lt hcv
    have hov : off.val < v.val.length := by have := length_chunkWords v; omega
    step as ⟨v1, hv1⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hcv] at this; exact Option.some.inj this.symm
    step as ⟨w, hw⟩
    have hgw : v.val[off.val]? = some w := by rw [← hv1eq]; exact get?_at (by rw [hv1eq]; exact hov) hw
    have hblk := get?_blocksOf_at hcv hoff hcap hgw
    step as ⟨block, hblock⟩
    cases hk : block.kind with
    | Item idx =>
      dsimp only
      step as ⟨w1, hw1⟩
      step as ⟨vm, back, hvm, hback⟩
      have hvmeq : vm = v := by
        have := get?_at hclt hvm; rw [hcv] at this; exact Option.some.inj this.symm
      step as ⟨_, back1, _, hback1⟩
      let v2 := back1 w1
      have hv2 : v2.val = v.val.set off.val w1 := by
        have : v2.val = vm.val.set off.val w1 := by dsimp only [v2]; rw [hback1]; simp
        rw [this, hvmeq]
      let ch' := back v2
      have hch' : ch'.val = cb.chunks.val.set chunk.val v2 := by dsimp only [ch']; rw [hback]; simp
      refine ⟨(fun _ h => nomatch h), fun _ => ⟨v, blockOf w, idx, hcv, hoff, hcap, hblk,
        by rw [← hblock, hk]; rfl, ?_, rfl⟩, fun _ _ _ _ _ _ _ h => nomatch h⟩
      rw [blocksOf_set_at hcv hoff hcap hv2 hch', hw1, hblock]
    | DeletedItem idx =>
      simp only [spec_ok, uncurry'_pair]
      refine ⟨(fun _ h => nomatch h), fun _ => ⟨v, blockOf w, idx, hcv, hoff, hcap, hblk,
        by rw [← hblock, hk]; rfl, ?_, rfl⟩, fun _ _ _ _ _ _ _ h => nomatch h⟩
      have e : ({ clock := (blockOf w).clock, kind := client_blocks.BlockKindCore.DeletedItem idx } :
          client_blocks.BlockRefCore) = blockOf w := by rw [← hblock, ← hk]
      rw [e]; exact (set_eq_self hblk).symm
    | Gc =>
      simp only [spec_ok, uncurry'_pair]
      refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ b' _ _ _ _ hb' _ => ?_⟩
      rw [hblk] at hb'; cases hb'; rw [← hblock, hk]; rfl
    | Skip =>
      simp only [spec_ok, uncurry'_pair]
      refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ b' _ _ _ _ hb' _ => ?_⟩
      rw [hblk] at hb'; cases hb'; rw [← hblock, hk]; rfl
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
    refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun v _ _ hcv hoff hcap _ _ => ?_⟩
    exact absurd (hb.mpr ⟨v, hcv, hoff, hcap⟩) hbt

@[step]
theorem mark_deleted_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.mark_deleted cb index ⦃ r cb' =>
      MarkDeletedPost cb index r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.mark_deleted
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hge⟩ | ⟨c, off, v, rfl, hcv, hoff, hsum, hmax⟩
  · simp only [spec_ok, uncurry'_pair]
    refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun b _ hb _ => ?_⟩
    have := get?_lt hb; omega
  · simp only []
    refine spec_mono (mark_deleted_at_spec cb c off) ?_
    rintro ⟨r, cb'⟩ hr
    refine ⟨hr.err, fun hok => ?_, fun b e hb herr => ?_⟩
    · obtain ⟨_, b, i, _, _, _, hb, hks, hbl, he⟩ := hr.ok hok
      rw [hsum] at hb hbl
      exact ⟨b, i, hb, hks, hbl, he⟩
    · exact hr.accepts v b e hcv hoff (by omega) (by rw [hsum]; exact hb) herr

structure MarkGcPost (cb : client_blocks.ClientBlocksCore) (index : Std.Usize)
    (r : core.result.Result Std.U32 client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : ∀ i, r = core.result.Result.Ok i →
    ∃ b, (blocksOf cb)[index.val]? = some b ∧
      b.kind = client_blocks.BlockKindCore.DeletedItem i ∧
      (blocksOf cb') = (blocksOf cb).set index.val
        ({ clock := b.clock, kind := client_blocks.BlockKindCore.Gc } :
          client_blocks.BlockRefCore) ∧
      cb'.end_clock = cb.end_clock

structure MarkGcAtPost (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize)
    (r : core.result.Result Std.U32 client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : ∀ i, r = core.result.Result.Ok i →
    ∃ v b, cb.chunks.val[chunk.val]? = some v ∧ off.val < (chunkWords v).length ∧
      prefixLen cb.chunks.val chunk.val + off.val < 4294967295 ∧
      (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val]? = some b ∧
      b.kind = client_blocks.BlockKindCore.DeletedItem i ∧
      blocksOf cb' = (blocksOf cb).set (prefixLen cb.chunks.val chunk.val + off.val)
        { clock := b.clock, kind := client_blocks.BlockKindCore.Gc } ∧
      cb'.end_clock = cb.end_clock

@[step]
theorem mark_gc_at_spec (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize) :
    client_blocks.ClientBlocksCore.mark_gc_at cb chunk off ⦃ r cb' =>
      MarkGcAtPost cb chunk off r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.mark_gc_at
  step as ⟨b, hb⟩
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    obtain ⟨v, hcv, hoff, hcap⟩ := hb.mp hbt
    have hclt : chunk.val < cb.chunks.val.length := get?_lt hcv
    have hov : off.val < v.val.length := by have := length_chunkWords v; omega
    step as ⟨v1, hv1⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hcv] at this; exact Option.some.inj this.symm
    step as ⟨w, hw⟩
    have hgw : v.val[off.val]? = some w := by rw [← hv1eq]; exact get?_at (by rw [hv1eq]; exact hov) hw
    have hblk := get?_blocksOf_at hcv hoff hcap hgw
    step as ⟨block, hblock⟩
    cases hk : block.kind with
    | Item idx =>
      simp only [spec_ok, uncurry'_pair]; exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
    | DeletedItem idx =>
      dsimp only
      step as ⟨w1, hw1⟩
      step as ⟨vm, back, hvm, hback⟩
      have hvmeq : vm = v := by
        have := get?_at hclt hvm; rw [hcv] at this; exact Option.some.inj this.symm
      step as ⟨_, back1, _, hback1⟩
      let v2 := back1 w1
      have hv2 : v2.val = v.val.set off.val w1 := by
        have : v2.val = vm.val.set off.val w1 := by dsimp only [v2]; rw [hback1]; simp
        rw [this, hvmeq]
      let ch' := back v2
      have hch' : ch'.val = cb.chunks.val.set chunk.val v2 := by dsimp only [ch']; rw [hback]; simp
      refine ⟨(fun _ h => nomatch h), fun i h => ?_⟩
      cases h
      refine ⟨v, blockOf w, hcv, hoff, hcap, hblk, by rw [← hblock, hk], ?_, rfl⟩
      rw [blocksOf_set_at hcv hoff hcap hv2 hch', hw1, hblock]
    | Gc =>
      simp only [spec_ok, uncurry'_pair]; exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
    | Skip =>
      simp only [spec_ok, uncurry'_pair]; exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩

@[step]
theorem mark_gc_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.mark_gc cb index ⦃ r cb' => MarkGcPost cb index r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.mark_gc
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, _⟩ | ⟨c, off, v, rfl, hcv, hoff, hsum, _⟩
  · simp only [spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  · simp only []
    refine spec_mono (mark_gc_at_spec cb c off) ?_
    rintro ⟨r, cb'⟩ hr
    refine ⟨hr.err, fun i hok => ?_⟩
    obtain ⟨_, b, _, _, _, hb, hk, hbl, he⟩ := hr.ok i hok
    rw [hsum] at hb hbl
    exact ⟨b, hb, hk, hbl, he⟩

theorem set_kind_wf {cb cb' : client_blocks.ClientBlocksCore} {index : Nat}
    {b : client_blocks.BlockRefCore} {kind : client_blocks.BlockKindCore} (hwf : WF cb)
    (hb : (blocksOf cb)[index]? = some b)
    (hbl : (blocksOf cb') = (blocksOf cb).set index
      ({ clock := b.clock, kind := kind } : client_blocks.BlockRefCore))
    (he : cb'.end_clock = cb.end_clock) : WF cb' := by
  constructor
  rw [toBlocks_of_set hbl, he]
  apply hwf.timeline.update
  intro a ha
  rw [toBlocks_get?, hb] at ha
  cases ha; rfl

/-! ## A run of blocks taken away: `take a ++ drop b` -/

theorem get?_take_append_drop {α : Type} (l : List α) {a b : Nat} (hab : a ≤ b)
    (ha : a ≤ l.length) (j : Nat) :
    (l.take a ++ l.drop b)[j]? = if j < a then l[j]? else l[j + (b - a)]? := by
  have hlen : (l.take a).length = a := by rw [List.length_take]; omega
  by_cases hj : j < a
  · rw [ite_eq_left hj, get?_append_left (by rw [hlen]; exact hj)]; simp [hj]
  · obtain ⟨k, rfl⟩ : ∃ k, j = a + k := ⟨j - a, by omega⟩
    rw [ite_eq_right hj]
    have h := get?_append_right (l.take a) (l.drop b) k
    rw [hlen] at h
    rw [h, List.getElem?_drop]
    have e : b + k = a + k + (b - a) := by omega
    rw [e]

theorem timelineWF_take_append_drop {blocks : List MBlock} {stop : Nat}
    (h : TimelineWF blocks stop) {a b : Nat} (hab : a ≤ b) (ha : a ≤ blocks.length) :
    TimelineWF (blocks.take a ++ blocks.drop b) stop := by
  have key : ∀ (p : Nat) (x : MBlock), (blocks.take a ++ blocks.drop b)[p]? = some x →
      (p < a ∧ blocks[p]? = some x) ∨ (a ≤ p ∧ blocks[p + (b - a)]? = some x) := by
    intro p x hx
    rw [get?_take_append_drop blocks hab ha p] at hx
    by_cases hp : p < a
    · rw [ite_eq_left hp] at hx; exact Or.inl ⟨hp, hx⟩
    · rw [ite_eq_right hp] at hx; exact Or.inr ⟨by omega, hx⟩
  constructor
  · intro p q x y hpq hx hy
    rcases key p x hx with ⟨hp, hx'⟩ | ⟨hp, hx'⟩
    · rcases key q y hy with ⟨hq, hy'⟩ | ⟨hq, hy'⟩
      · exact h.sorted p q x y hpq hx' hy'
      · exact h.sorted p (q + (b - a)) x y (by omega) hx' hy'
    · rcases key q y hy with ⟨hq, hy'⟩ | ⟨hq, hy'⟩
      · omega
      · exact h.sorted (p + (b - a)) (q + (b - a)) x y (by omega) hx' hy'
  · intro p x hx
    rcases key p x hx with ⟨_, hx'⟩ | ⟨_, hx'⟩
    · exact h.below p x hx'
    · exact h.below (p + (b - a)) x hx'

theorem toBlocks_of_run {cb cb' : client_blocks.ClientBlocksCore} {a b : Nat}
    (h : (blocksOf cb') = (blocksOf cb).take a ++ (blocksOf cb).drop b) :
    toBlocks cb' = (toBlocks cb).take a ++ (toBlocks cb).drop b := by
  unfold toBlocks; rw [h]; simp

def delAtN {α : Type} (l : List α) (i : Nat) : Nat → List α
  | 0 => l
  | k + 1 => delAtN (delAt l i) i k

theorem get?_delAtN {α : Type} (i : Nat) : ∀ (k : Nat) (l : List α) (j : Nat),
    (delAtN l i k)[j]? = if j < i then l[j]? else l[j + k]?
  | 0, l, j => by simp [delAtN]
  | k + 1, l, j => by
    show (delAtN (delAt l i) i k)[j]? = _
    rw [get?_delAtN i k (delAt l i) j]
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj, get?_delAt_lt l hj]
    · rw [ite_eq_right hj, ite_eq_right hj, get?_delAt_ge l (by omega : i ≤ j + k)]
      have e : j + k + 1 = j + (k + 1) := by omega
      rw [e]

/-! ## `merge_range_at`, `merge_range`, `merge_adjacent` -/

def SameKindRun (l : List client_blocks.BlockRefCore) (first last : Nat) : Prop :=
  ∀ (i : Nat) (a b : client_blocks.BlockRefCore), first ≤ i → i < last → l[i]? = some a →
    l[i + 1]? = some b → sameKind a.kind b.kind = true

theorem sameKind_iff_tag (a b : client_blocks.BlockKindCore) :
    sameKind a b = true ↔ tagOfKind a = tagOfKind b := by
  cases a <;> cases b <;> simp [sameKind, tagOfKind]

theorem sameKindRun_iff_all_tag {l : List client_blocks.BlockRefCore} {first last : Nat}
    {a0 : client_blocks.BlockRefCore} (_hfl : first ≤ last) (hl : last < l.length)
    (ha0 : l[first]? = some a0) :
    SameKindRun l first last ↔
      ∀ p b, first ≤ p → p ≤ last → l[p]? = some b → tagOfKind b.kind = tagOfKind a0.kind := by
  constructor
  · intro hrun p b hp1 hp2 hbp
    obtain ⟨k, rfl⟩ : ∃ k, p = first + k := ⟨p - first, by omega⟩
    induction k generalizing b with
    | zero => rw [Nat.add_zero, ha0] at hbp; cases hbp; rfl
    | succ k ih =>
      obtain ⟨prev, hprev⟩ := get?_some (by omega : first + k < l.length)
      have h1 := ih prev (by omega) (by omega) hprev
      have h2 := (sameKind_iff_tag _ _).mp (hrun (first + k) prev b (by omega) (by omega) hprev hbp)
      rw [← h2, h1]
  · intro hall i a b hi1 hi2 ha hb
    rw [sameKind_iff_tag, hall i a hi1 (by omega) ha, hall (i + 1) b (by omega) (by omega) hb]

structure MergeRangePost (cb : client_blocks.ClientBlocksCore) (first last : Std.Usize)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    first.val ≤ last.val ∧ last.val < (blocksOf cb).length ∧
      SameKindRun (blocksOf cb) first.val last.val ∧
      (blocksOf cb') =
        (blocksOf cb).take (first.val + 1) ++ (blocksOf cb).drop (last.val + 1) ∧
      cb'.end_clock = cb.end_clock
  accepts : first.val ≤ last.val → last.val < (blocksOf cb).length →
    SameKindRun (blocksOf cb) first.val last.val → r = core.result.Result.Ok ()

structure MergeRangeAtPost (cb : client_blocks.ClientBlocksCore) (c1 o1 c2 o2 : Std.Usize)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    let idx1 := prefixLen cb.chunks.val c1.val + o1.val
    let idx2 := prefixLen cb.chunks.val c2.val + o2.val
    idx1 ≤ idx2 ∧ idx2 < (blocksOf cb).length ∧
      SameKindRun (blocksOf cb) idx1 idx2 ∧
      blocksOf cb' = (blocksOf cb).take (idx1 + 1) ++ (blocksOf cb).drop (idx2 + 1) ∧
      cb'.end_clock = cb.end_clock
  accepts : ∀ v1 v2,
    (c1.val < c2.val ∨ (c1.val = c2.val ∧ o1.val ≤ o2.val)) →
    cb.chunks.val[c1.val]? = some v1 → o1.val < (chunkWords v1).length →
    cb.chunks.val[c2.val]? = some v2 → o2.val < (chunkWords v2).length →
    prefixLen cb.chunks.val c2.val + o2.val < 4294967295 →
    SameKindRun (blocksOf cb) (prefixLen cb.chunks.val c1.val + o1.val)
      (prefixLen cb.chunks.val c2.val + o2.val) →
    r = core.result.Result.Ok ()

@[step]
theorem merge_range_at_spec (cb : client_blocks.ClientBlocksCore) (c1 o1 c2 o2 : Std.Usize) :
    client_blocks.ClientBlocksCore.merge_range_at cb c1 o1 c2 o2 ⦃ r cb' =>
      MergeRangeAtPost cb c1 o1 c2 o2 r cb' ⦄ := by
  have hbody : (c1.val < c2.val ∨ (c1.val = c2.val ∧ o1.val ≤ o2.val)) →
      (do
        let i := alloc.vec.Vec.len cb.chunks
        if c1 >= i
        then ok (core.result.Result.Err client_blocks.StoreError.MissingStruct, cb)
        else
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U128)) cb.chunks c1
          let s := alloc.vec.Vec.deref v
          let i1 ← client_blocks.eff_len s
          if o1 >= i1
          then ok (core.result.Result.Err client_blocks.StoreError.MissingStruct, cb)
          else
            let b ← client_blocks.ClientBlocksCore.valid_pos cb c2 o2
            if b
            then
              if c1 = c2
              then
                if o1 = o2
                then ok (core.result.Result.Ok (), cb)
                else
                  if c1 = c2
                  then client_blocks.ClientBlocksCore.merge_same_chunk cb c1 o1 o2
                  else client_blocks.ClientBlocksCore.merge_cross_chunks cb c1 o1 c2 o2
              else
                if c1 = c2
                then client_blocks.ClientBlocksCore.merge_same_chunk cb c1 o1 o2
                else client_blocks.ClientBlocksCore.merge_cross_chunks cb c1 o1 c2 o2
            else ok (core.result.Result.Err client_blocks.StoreError.MissingStruct, cb)) ⦃ r cb' =>
        MergeRangeAtPost cb c1 o1 c2 o2 r cb' ⦄ := by
    intro hord
    by_cases hc1ge : c1 >= alloc.vec.Vec.len cb.chunks
    · simp only [hc1ge, ↓reduceIte, spec_ok, uncurry'_pair]
      refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun v1 _ _ hcv1 _ _ _ _ _ => ?_⟩
      have := get?_lt hcv1; scalar_tac
    · simp only [hc1ge, ↓reduceIte]
      have hc1lt : c1.val < cb.chunks.val.length := by scalar_tac
      step as ⟨v1, hv1⟩
      have hgv1 : cb.chunks.val[c1.val]? = some v1 := get?_at hc1lt hv1
      step as ⟨l1, hl1⟩
      have hl1v : l1.val = (chunkWords v1).length := by rw [length_chunkWords]; simpa using hl1
      by_cases ho1ge : o1 >= l1
      · simp only [ho1ge, ↓reduceIte, spec_ok, uncurry'_pair]
        refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun v1' _ _ hcv1' ho1' _ _ _ _ => ?_⟩
        rw [hgv1] at hcv1'; cases hcv1'; scalar_tac
      · simp only [ho1ge, ↓reduceIte]
        have ho1lt : o1.val < (chunkWords v1).length := by scalar_tac
        step as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          obtain ⟨v2, hgv2, ho2lt, hcap2⟩ := hb.mp hbt
          obtain ⟨w1, hgw1⟩ := get?_some (by have := length_chunkWords v1; omega : o1.val < v1.val.length)
          obtain ⟨w2, hgw2⟩ := get?_some (by have := length_chunkWords v2; omega : o2.val < v2.val.length)
          have hbl2 := get?_blocksOf_at hgv2 ho2lt hcap2 hgw2
          have hlen2 : prefixLen cb.chunks.val c2.val + o2.val < (blocksOf cb).length := get?_lt hbl2
          by_cases heqc : c1 = c2
          · simp only [heqc, ↓reduceIte]
            have hveq : v2 = v1 := by rw [heqc] at hgv1; rw [hgv1] at hgv2; exact Option.some.inj hgv2.symm
            subst hveq
            have ho12le : o1.val ≤ o2.val := by
              rcases hord with h | h
              · rw [heqc] at h; omega
              · exact h.2
            by_cases heqo : o1 = o2
            · simp only [heqo, ↓reduceIte, spec_ok, uncurry'_pair]
              refine ⟨(fun _ h => nomatch h), fun _ => ⟨Nat.le_refl _, hlen2,
                fun _ _ _ h1 h2 => by omega,
                by rw [List.take_append_drop], rfl⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
            · simp only [heqo, ↓reduceIte]
              have ho12lt : o1.val < o2.val := by
                have hne : o1.val ≠ o2.val := fun h => heqo (UScalar.eq_of_val_eq h); omega
              rw [heqc] at hgv1
              have hbl1 := get?_blocksOf_at hgv1 ho1lt (by omega) hgw1
              refine spec_mono (merge_same_chunk_spec cb c2 o1 o2 v2 hgv1 ho12lt ho2lt hcap2) ?_
              rintro ⟨r, cb'⟩ ⟨herr, hok, hacc⟩
              refine ⟨herr, fun h => ?_, fun _ _ _ _ _ _ _ _ hrun => ?_⟩
              · obtain ⟨htags, hbl', hend'⟩ := hok h
                refine ⟨by omega, hlen2, ?_, hbl', hend'⟩
                apply (sameKindRun_iff_all_tag (by omega) hlen2 hbl1).mpr
                intro p blk hp1 hp2 hbp
                have hjlt : p - prefixLen cb.chunks.val c2.val < (chunkWords v2).length := by omega
                obtain ⟨wp, hwp⟩ := get?_some (by have := length_chunkWords v2; omega :
                  p - prefixLen cb.chunks.val c2.val < v2.val.length)
                have hbp' := get?_blocksOf_at hgv1 hjlt (by omega) hwp
                have e : prefixLen cb.chunks.val c2.val + (p - prefixLen cb.chunks.val c2.val) = p := by omega
                rw [e, hbp] at hbp'; cases hbp'
                exact htags w1 hgw1 (p - prefixLen cb.chunks.val c2.val) (by omega) (by omega) wp hwp
              · apply hacc
                intro w1' hw1' j hj1 hj2 w2' hw2'
                rw [hgw1] at hw1'; cases hw1'
                have hall := (sameKindRun_iff_all_tag (by omega) hlen2 hbl1).mp hrun
                exact hall (prefixLen cb.chunks.val c2.val + j) (blockOf w2') (by omega) (by omega)
                  (get?_blocksOf_at hgv1 (by omega) (by omega) hw2')
          · simp only [heqc, ↓reduceIte]
            have hc12 : c1.val < c2.val := by
              rcases hord with h | h; · exact h
              · exact absurd (UScalar.eq_of_val_eq h.1) heqc
            have hidx_lt := allWords_chunk_idx_lt (o2 := o2.val) hgv1 hgv2 ho1lt hc12
            have hbl1 := get?_blocksOf_at hgv1 ho1lt (by omega) hgw1
            refine spec_mono (merge_cross_chunks_spec cb c1 o1 c2 o2 v1 v2 hgv1 ho1lt hgv2 ho2lt hc12 hcap2) ?_
            rintro ⟨r, cb'⟩ ⟨herr, hok, hacc⟩
            refine ⟨herr, fun h => ?_, fun _ _ _ _ _ _ _ _ hrun => ?_⟩
            · obtain ⟨htags, hbl', hend'⟩ := hok h
              refine ⟨by omega, hlen2, ?_, hbl', hend'⟩
              apply (sameKindRun_iff_all_tag (by omega) hlen2 hbl1).mpr
              exact htags w1 hgw1
            · apply hacc
              intro w1' hw1' p blk hp1 hp2 hbp
              rw [hgw1] at hw1'; cases hw1'
              exact (sameKindRun_iff_all_tag (by omega) hlen2 hbl1).mp hrun p blk hp1 hp2 hbp
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
          refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ v2' _ _ _ hcv2' ho2' hcap2' _ => ?_⟩
          exact absurd (hb.mpr ⟨v2', hcv2', ho2', hcap2'⟩) hbt
  unfold client_blocks.ClientBlocksCore.merge_range_at
  by_cases hgt : c1 > c2
  · simp only [hgt, ↓reduceIte, spec_ok, uncurry'_pair]
    refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ _ hord _ _ _ _ _ _ => ?_⟩
    rcases hord with h | h <;> scalar_tac
  · simp only [hgt, ↓reduceIte]
    by_cases heqc : c1 = c2
    · simp only [heqc, ↓reduceIte]
      by_cases hogt : o1 > o2
      · simp only [hogt, ↓reduceIte, spec_ok, uncurry'_pair]
        refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ _ hord _ _ _ _ _ _ => ?_⟩
        rcases hord with h | h <;> scalar_tac
      · simp only [hogt, ↓reduceIte]
        have hbody' := hbody (Or.inr ⟨by rw [heqc], by scalar_tac⟩)
        simpa [heqc] using hbody'
    · simp only [heqc, ↓reduceIte]
      have hc12 : c1.val < c2.val := by
        have hne : c1.val ≠ c2.val := fun h => heqc (UScalar.eq_of_val_eq h)
        scalar_tac
      have hbody' := hbody (Or.inl hc12)
      simpa [heqc] using hbody'

@[step]
theorem merge_range_spec (cb : client_blocks.ClientBlocksCore) (first last : Std.Usize) :
    client_blocks.ClientBlocksCore.merge_range cb first last ⦃ r cb' =>
      MergeRangePost cb first last r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.merge_range
  by_cases hgt : first > last
  · simp only [hgt, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun hfl _ _ => by scalar_tac⟩
  · simp only [hgt, ↓reduceIte]
    have hfl : first.val ≤ last.val := by scalar_tac
    step as ⟨o1, ho1⟩
    rcases ho1 with ⟨rfl, hge1⟩ | ⟨c1, off1, v1, rfl, hcv1, hoff1, hsum1, hmax1⟩
    · simp only [spec_ok, uncurry'_pair]
      exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ hl _ => by omega⟩
    · simp only []
      step as ⟨o2, ho2⟩
      rcases ho2 with ⟨rfl, hge2⟩ | ⟨c2, off2, v2, rfl, hcv2, hoff2, hsum2, hmax2⟩
      · simp only [spec_ok, uncurry'_pair]
        exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ hl _ => by omega⟩
      · simp only []
        refine spec_mono (merge_range_at_spec cb c1 off1 c2 off2) ?_
        rintro ⟨r, cb'⟩ hr
        refine ⟨hr.err, fun hok => ?_, fun _ _ hrun => ?_⟩
        · have h := hr.ok hok
          rw [hsum1, hsum2] at h
          exact h
        · have hord : c1.val < c2.val ∨ (c1.val = c2.val ∧ off1.val ≤ off2.val) := by
            by_cases hlt : c1.val < c2.val
            · exact Or.inl hlt
            · by_cases heq : c1.val = c2.val
              · exact Or.inr ⟨heq, by rw [heq] at hsum1; omega⟩
              · exfalso
                have := allWords_chunk_idx_lt (o2 := off1.val) hcv2 hcv1 hoff2 (by omega : c2.val < c1.val)
                omega
          exact hr.accepts v1 v2 hord hcv1 hoff1 hcv2 hoff2 (by omega) (by rw [hsum1, hsum2]; exact hrun)

theorem merge_range_wf {cb cb' : client_blocks.ClientBlocksCore} {first last : Std.Usize}
    {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : MergeRangePost cb first last r cb') : WF cb' ∧ cb'.end_clock = cb.end_clock := by
  cases r with
  | Err e => rw [h.err e rfl]; exact ⟨hwf, rfl⟩
  | Ok u =>
    obtain ⟨hfl, hl, _, hbl, he⟩ := h.ok rfl
    refine ⟨⟨?_⟩, he⟩
    rw [toBlocks_of_run hbl, he]
    exact timelineWF_take_append_drop hwf.timeline (by omega) (by rw [toBlocks_length]; omega)

theorem merge_range_blocks {cb cb' : client_blocks.ClientBlocksCore} {first last : Std.Usize}
    (h : MergeRangePost cb first last (core.result.Result.Ok ()) cb') (p : Nat) :
    (toBlocks cb')[p]? =
        (if p ≤ first.val then (toBlocks cb)[p]?
          else (toBlocks cb)[p + (last.val - first.val)]?) ∧
      endAt (toBlocks cb') cb'.end_clock.val p =
        (if p < first.val then endAt (toBlocks cb) cb.end_clock.val p
          else endAt (toBlocks cb) cb.end_clock.val (p + (last.val - first.val))) := by
  obtain ⟨hfl, hl, _, hbl, he⟩ := h.ok rfl
  have hlen : first.val + 1 ≤ (toBlocks cb).length := by rw [toBlocks_length]; omega
  have key : ∀ q : Nat, (toBlocks cb')[q]? =
      if q < first.val + 1 then (toBlocks cb)[q]?
      else (toBlocks cb)[q + (last.val + 1 - (first.val + 1))]? := by
    intro q
    rw [toBlocks_of_run hbl]
    exact get?_take_append_drop (toBlocks cb) (by omega) hlen q
  have e1 : ∀ q : Nat, q + (last.val + 1 - (first.val + 1)) = q + (last.val - first.val) := by
    intro q; omega
  constructor
  · rw [key p, e1 p]
    by_cases hp : p ≤ first.val
    · rw [ite_eq_left hp, ite_eq_left (by omega)]
    · rw [ite_eq_right hp, ite_eq_right (by omega)]
  · by_cases hp : p < first.val
    · rw [ite_eq_left hp]; unfold endAt; rw [key (p + 1), ite_eq_left (by omega), he]
    · rw [ite_eq_right hp]; unfold endAt; rw [key (p + 1), ite_eq_right (by omega), e1 (p + 1), he]
      have e : p + 1 + (last.val - first.val) = p + (last.val - first.val) + 1 := by omega
      rw [e]

theorem merge_range_eq_merge_adjacent {cb cb' : client_blocks.ClientBlocksCore}
    {first last : Std.Usize}
    (h : MergeRangePost cb first last (core.result.Result.Ok ()) cb') :
    (blocksOf cb') = delAtN (blocksOf cb) (first.val + 1) (last.val - first.val) := by
  obtain ⟨hfl, hl, _, hbl, _⟩ := h.ok rfl
  rw [hbl]
  apply ext_get?; intro j
  rw [get?_take_append_drop (blocksOf cb) (by omega) (by omega) j, get?_delAtN]
  have e : last.val + 1 - (first.val + 1) = last.val - first.val := by omega
  rw [e]

structure MergePost (cb : client_blocks.ClientBlocksCore) (index : Std.Usize)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    ∃ a b, (blocksOf cb)[index.val]? = some a ∧ (blocksOf cb)[index.val + 1]? = some b ∧
      sameKind a.kind b.kind = true ∧ (blocksOf cb') = delAt (blocksOf cb) (index.val + 1) ∧
      cb'.end_clock = cb.end_clock

@[step]
theorem merge_adjacent_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.merge_adjacent cb index ⦃ r cb' =>
      MergePost cb index r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.merge_adjacent
  by_cases h : index = core.num.Usize.MAX
  · simp only [h, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, fun h => nomatch h⟩
  · simp only [h, ↓reduceIte]
    have hlt_max : index.val < Std.Usize.max := by
      have hne : index.val ≠ Std.Usize.max := by
        intro hc; apply h; apply UScalar.eq_of_val_eq; simpa using hc
      scalar_tac
    step as ⟨next, hnext⟩
    have hnextv : next.val = index.val + 1 := by scalar_tac
    refine spec_mono (merge_range_spec cb index next) ?_
    rintro ⟨r, cb'⟩ hr
    refine ⟨hr.err, fun hok => ?_⟩
    obtain ⟨_, hl, hrun, hbl, he⟩ := hr.ok hok
    obtain ⟨a, ha⟩ := get?_some (by omega : index.val < (blocksOf cb).length)
    obtain ⟨b, hb⟩ := get?_some (by omega : index.val + 1 < (blocksOf cb).length)
    refine ⟨a, b, ha, hb, hrun index.val a b (Nat.le_refl _) (by omega) ha hb, ?_, he⟩
    rw [hbl, delAt_eq, hnextv]

theorem merge_adjacent_wf {cb cb' : client_blocks.ClientBlocksCore} {index : Std.Usize}
    {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : MergePost cb index r cb') : WF cb' ∧ cb'.end_clock = cb.end_clock := by
  cases r with
  | Err e => rw [h.err e rfl]; exact ⟨hwf, rfl⟩
  | Ok u =>
    obtain ⟨_, _, _, _, _, hbl, he⟩ := h.ok rfl
    refine ⟨⟨?_⟩, he⟩
    rw [toBlocks_of_delAt hbl, he]
    exact hwf.timeline.remove _

/-! ## `remap_slots` -/

def movedTo (moved : List Std.U32) (slot : Nat) : Option Nat :=
  match moved[slot]? with
  | none => none
  | some m => if m.val = 0 then none else some (m.val - 1)

@[step]
theorem moved_slot_spec (moved : Slice Std.U32) (slot : Std.U32) :
    client_blocks.moved_slot moved slot ⦃ o =>
      o.map (fun t : Std.U32 => t.val) = movedTo moved.val slot.val ⦄ := by
  unfold client_blocks.moved_slot
  have hcast : slot.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
  step with UScalar.cast_inBounds_spec UScalarTy.Usize slot hcast as ⟨at1, hat⟩
  by_cases h : at1 >= Slice.len moved
  · simp only [h, ↓reduceIte, spec_ok]
    have hn : moved.val[slot.val]? = none := get?_none (by scalar_tac)
    simp [movedTo, hn]
  · simp only [h, ↓reduceIte]
    have hlt : at1.val < moved.val.length := by scalar_tac
    step as ⟨to1, hto⟩
    have hm : moved.val[slot.val]? = some to1 := by rw [← hat]; exact get?_of_getElem hlt hto
    by_cases hz : to1 = 0#u32
    · have hz' : (to1 = 0#u32) = True := eq_true hz
      simp only [hz', ↓reduceIte, spec_ok]
      have h0 : to1.val = 0 := by scalar_tac
      simp [movedTo, hm, h0]
    · simp only [hz, ↓reduceIte]
      have hpos : 0 < to1.val := by scalar_tac
      step as ⟨t, ht⟩
      have htv : t.val = to1.val - 1 := by scalar_tac
      have hne : ¬ to1.val = 0 := by omega
      simp [movedTo, hm, hne, htv]

def remapKind (moved : List Std.U32) : MKind → MKind
  | .item s => match movedTo moved s with | some t => .item t | none => .item s
  | .deleted s => match movedTo moved s with | some t => .deleted t | none => .deleted s
  | .gc => .gc
  | .skip => .skip

theorem remapKind_dead (moved : List Std.U32) (k : MKind) :
    (remapKind moved k).dead = k.dead := by
  cases k with
  | item s => cases h : movedTo moved s <;> simp [remapKind, h, MKind.dead]
  | deleted s => cases h : movedTo moved s <;> simp [remapKind, h, MKind.dead]
  | gc => rfl
  | skip => rfl

theorem remapKind_slot (moved : List Std.U32) {k : MKind} {s t : Nat} (hs : k.slot = some s)
    (ht : movedTo moved s = some t) : (remapKind moved k).slot = some t := by
  cases k with
  | item i =>
    have e : i = s := Option.some.inj hs
    subst e; simp [remapKind, ht, MKind.slot]
  | deleted i =>
    have e : i = s := Option.some.inj hs
    subst e; simp [remapKind, ht, MKind.slot]
  | gc => simp [MKind.slot] at hs
  | skip => simp [MKind.slot] at hs

theorem remapKind_no_slot (moved : List Std.U32) {k : MKind} (hs : k.slot = none) :
    remapKind moved k = k := by
  cases k with
  | item i => simp [MKind.slot] at hs
  | deleted i => simp [MKind.slot] at hs
  | gc => rfl
  | skip => rfl

@[step]
theorem moved_kind_spec (moved : Slice Std.U32) (kind : client_blocks.BlockKindCore) :
    client_blocks.moved_kind moved kind ⦃ k =>
      toKind k = remapKind moved.val (toKind kind) ⦄ := by
  unfold client_blocks.moved_kind
  cases kind with
  | Item slot =>
    dsimp only; step as ⟨o, ho⟩
    cases o with
    | none => have ho' : movedTo moved.val slot.val = none := ho.symm; simp [spec_ok, toKind, remapKind, ho']
    | some t => have ho' : movedTo moved.val slot.val = some t.val := ho.symm; simp [spec_ok, toKind, remapKind, ho']
  | DeletedItem slot =>
    dsimp only; step as ⟨o, ho⟩
    cases o with
    | none => have ho' : movedTo moved.val slot.val = none := ho.symm; simp [spec_ok, toKind, remapKind, ho']
    | some t => have ho' : movedTo moved.val slot.val = some t.val := ho.symm; simp [spec_ok, toKind, remapKind, ho']
  | Gc => simp [spec_ok, toKind, remapKind]
  | Skip => simp [spec_ok, toKind, remapKind]

def SlotsMoved (l : List client_blocks.BlockRefCore) (moved : List Std.U32) : Prop :=
  ∀ (p : Nat) (b : client_blocks.BlockRefCore) (s : Std.U32), l[p]? = some b →
    kindSlot b.kind = some s → ∃ t : Nat, movedTo moved s.val = some t

theorem chunk_slots_moved_loop_spec (words : Slice Std.U128) (take : Std.Usize)
    (moved : Slice Std.U32) (i : Std.Usize)
    (htake : take.val ≤ words.val.length)
    (hinv : i.val ≤ take.val ∧
      ∀ j w s, j < i.val → words.val[j]? = some w → kindSlot (blockOf w).kind = some s →
        ∃ t, movedTo moved.val s.val = some t) :
    client_blocks.chunk_slots_moved_loop words take moved i ⦃ r =>
      r = true ↔ ∀ j w s, j < take.val → words.val[j]? = some w →
        kindSlot (blockOf w).kind = some s → ∃ t, movedTo moved.val s.val = some t ⦄ := by
  unfold client_blocks.chunk_slots_moved_loop
  refine loop.spec_decr_nat
    (fun (k : Std.Usize) => take.val - k.val)
    (fun (k : Std.Usize) => k.val ≤ take.val ∧
      ∀ j w s, j < k.val → words.val[j]? = some w → kindSlot (blockOf w).kind = some s →
        ∃ t, movedTo moved.val s.val = some t)
    (fun (r : Bool) => r = true ↔ ∀ j w s, j < take.val → words.val[j]? = some w →
      kindSlot (blockOf w).kind = some s → ∃ t, movedTo moved.val s.val = some t)
    _ i ?_ hinv
  intro k ⟨hkt, hprev⟩
  unfold client_blocks.chunk_slots_moved_loop.body
  by_cases hlt : k < take
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < take.val := by scalar_tac
    step as ⟨w, hw⟩
    have hgw : words.val[k.val]? = some w := get?_at (by omega) hw
    step as ⟨bkc, hbkc⟩
    step as ⟨o, ho⟩
    cases o with
    | none =>
      dsimp only
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j w' s hj hw' hs
      by_cases ej : j = k.val
      · rw [ej, hgw] at hw'; cases hw'; rw [← hbkc, ← ho] at hs; cases hs
      · exact hprev j w' s (by scalar_tac) hw' hs
    | some slot =>
      dsimp only
      step as ⟨o1, ho1⟩
      cases o1 with
      | none =>
        have hnone : movedTo moved.val slot.val = none := ho1.symm
        simp only [spec_ok]
        refine ⟨(fun h => by cases h), fun hall => ?_⟩
        exfalso
        obtain ⟨t, ht⟩ := hall k.val w slot hkv hgw (by rw [← hbkc, ← ho])
        rw [hnone] at ht; cases ht
      | some t =>
        have hsome : movedTo moved.val slot.val = some t.val := ho1.symm
        dsimp only
        step as ⟨k1, hk1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j w' s hj hw' hs
        by_cases ej : j = k.val
        · rw [ej, hgw] at hw'; cases hw'; rw [← hbkc, ← ho] at hs; cases hs; exact ⟨t.val, hsome⟩
        · exact hprev j w' s (by scalar_tac) hw' hs
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = take.val := by scalar_tac
    exact ⟨fun _ j w s hj => hprev j w s (by omega), fun _ => trivial⟩

@[step]
theorem chunk_slots_moved_spec (words : Slice Std.U128) (take : Std.Usize) (moved : Slice Std.U32)
    (htake : take.val ≤ words.val.length) :
    client_blocks.chunk_slots_moved words take moved ⦃ r =>
      r = true ↔ ∀ j w s, j < take.val → words.val[j]? = some w →
        kindSlot (blockOf w).kind = some s → ∃ t, movedTo moved.val s.val = some t ⦄ :=
  chunk_slots_moved_loop_spec words take moved 0#usize htake ⟨by scalar_tac, fun _ _ _ h => by scalar_tac⟩

theorem slots_moved_loop_spec (cb : client_blocks.ClientBlocksCore) (moved : Slice Std.U32)
    (rem c : Std.Usize)
    (hinv : c.val ≤ cb.chunks.val.length ∧
      rem.val = 4294967295 - min (prefixLen cb.chunks.val c.val) 4294967295 ∧
      (∀ p b s, p < min (prefixLen cb.chunks.val c.val) 4294967295 →
        (blocksOf cb)[p]? = some b → kindSlot b.kind = some s →
        ∃ t, movedTo moved.val s.val = some t)) :
    client_blocks.ClientBlocksCore.slots_moved_loop cb moved rem c ⦃ r =>
      r = true ↔ SlotsMoved (blocksOf cb) moved.val ⦄ := by
  unfold client_blocks.ClientBlocksCore.slots_moved_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Std.Usize × Std.Usize) => cb.chunks.val.length - k.val)
    (fun ((rm, k) : Std.Usize × Std.Usize) =>
      k.val ≤ cb.chunks.val.length ∧
      rm.val = 4294967295 - min (prefixLen cb.chunks.val k.val) 4294967295 ∧
      (∀ p b s, p < min (prefixLen cb.chunks.val k.val) 4294967295 →
        (blocksOf cb)[p]? = some b → kindSlot b.kind = some s →
        ∃ t, movedTo moved.val s.val = some t))
    (fun (r : Bool) => r = true ↔ SlotsMoved (blocksOf cb) moved.val)
    _ (rem, c) ?_ hinv
  intro ⟨rm, k⟩ ⟨hkl, hrm, hprev⟩
  unfold client_blocks.ClientBlocksCore.slots_moved_loop.body
  simp only
  by_cases hlt : k < alloc.vec.Vec.len cb.chunks
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < cb.chunks.val.length := by scalar_tac
    by_cases hpos : rm > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hrm_pos : 0 < rm.val := by scalar_tac
      have hpre_lt : prefixLen cb.chunks.val k.val < 4294967295 := by omega
      step as ⟨v, hv⟩
      have hgv : cb.chunks.val[k.val]? = some v := get?_at hkv hv
      step as ⟨el, hel⟩
      have helv : el.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hel
      step as ⟨take, htake⟩
      have htakev : take.val = min (chunkWords v).length rm.val := by scalar_tac
      have htake_le : take.val ≤ (alloc.vec.Vec.deref v).val.length := by
        simp only [vec_deref_val]; have := length_chunkWords v; omega
      step with chunk_slots_moved_spec (alloc.vec.Vec.deref v) take moved htake_le as ⟨b, hb⟩
      simp only [vec_deref_val] at hb
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have hcur := hb.mp hbt
        step as ⟨rm1, hrm1⟩
        step as ⟨k1, hk1⟩
        have hk1v : k1.val = k.val + 1 := by scalar_tac
        have hsucc := prefixLen_succ hgv
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hk1v, hsucc]; scalar_tac
        · intro p blk s hp hbp hs
          rw [hk1v, hsucc] at hp
          by_cases hp0 : p < prefixLen cb.chunks.val k.val
          · exact hprev p blk s (by omega) hbp hs
          · have ho_lt : p - prefixLen cb.chunks.val k.val < take.val := by omega
            have ho_cw : p - prefixLen cb.chunks.val k.val < (chunkWords v).length := by omega
            obtain ⟨wp, hwp⟩ := get?_some (by have := length_chunkWords v; omega :
              p - prefixLen cb.chunks.val k.val < v.val.length)
            have hbp' := get?_blocksOf_at hgv ho_cw (by omega) hwp
            have e : prefixLen cb.chunks.val k.val + (p - prefixLen cb.chunks.val k.val) = p := by omega
            rw [e, hbp] at hbp'; cases hbp'
            exact hcur (p - prefixLen cb.chunks.val k.val) wp s ho_lt hwp hs
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨(fun h => by cases h), fun hall => ?_⟩
        apply hbt
        apply hb.mpr
        intro j w s hj hgw hs
        have hbp := get?_blocksOf_at hgv (by omega) (by omega) hgw
        exact hall (prefixLen cb.chunks.val k.val + j) (blockOf w) s hbp hs
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hrm0 : rm.val = 0 := by scalar_tac
      have hge_max : 4294967295 ≤ prefixLen cb.chunks.val k.val := by omega
      refine ⟨fun _ p blk s hbp hs => ?_, fun _ => trivial⟩
      have hplt := get?_lt hbp
      have := length_blocksOf_le cb
      exact hprev p blk s (by omega) hbp hs
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = cb.chunks.val.length := by scalar_tac
    refine ⟨fun _ p blk s hbp hs => ?_, fun _ => trivial⟩
    have hplt := get?_lt hbp
    rw [length_blocksOf, ← prefixLen_all cb.chunks.val (Nat.le_refl _), ← hke] at hplt
    exact hprev p blk s hplt hbp hs

theorem slots_moved_spec (cb : client_blocks.ClientBlocksCore) (moved : Slice Std.U32) :
    client_blocks.ClientBlocksCore.slots_moved cb moved ⦃ r =>
      r = true ↔ SlotsMoved (blocksOf cb) moved.val ⦄ := by
  unfold client_blocks.ClientBlocksCore.slots_moved
  simp only [client_blocks.MAX_BLOCKS]
  exact slots_moved_loop_spec cb moved 4294967295#usize 0#usize
    ⟨by scalar_tac, by simp [prefixLen_zero], fun _ _ _ h => by simp [prefixLen_zero] at h⟩

def remapBlock (moved : List Std.U32) (b : MBlock) : MBlock := ⟨b.clock, remapKind moved b.kind⟩

theorem rename_chunk_slots_loop_spec (s0 s : Slice Std.U128) (take : Std.Usize)
    (moved : Slice Std.U32) (i : Std.Usize)
    (htake : take.val ≤ s0.val.length)
    (hinv : s.val.length = s0.val.length ∧ i.val ≤ take.val ∧
      ∀ p, p < s0.val.length →
        (if p < i.val then
          toBlock (blockAt s.val p) = remapBlock moved.val (toBlock (blockAt s0.val p))
        else s.val[p]? = s0.val[p]?)) :
    client_blocks.rename_chunk_slots_loop s take moved i ⦃ r =>
      r.val.length = s0.val.length ∧
      ∀ p, p < s0.val.length →
        (if p < take.val then
          toBlock (blockAt r.val p) = remapBlock moved.val (toBlock (blockAt s0.val p))
        else r.val[p]? = s0.val[p]?) ⦄ := by
  unfold client_blocks.rename_chunk_slots_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Slice Std.U128 × Std.Usize) => take.val - k.val)
    (fun ((w, k) : Slice Std.U128 × Std.Usize) =>
      w.val.length = s0.val.length ∧ k.val ≤ take.val ∧
      ∀ p, p < s0.val.length →
        (if p < k.val then
          toBlock (blockAt w.val p) = remapBlock moved.val (toBlock (blockAt s0.val p))
        else w.val[p]? = s0.val[p]?))
    (fun (r : Slice Std.U128) => r.val.length = s0.val.length ∧
      ∀ p, p < s0.val.length →
        (if p < take.val then
          toBlock (blockAt r.val p) = remapBlock moved.val (toBlock (blockAt s0.val p))
        else r.val[p]? = s0.val[p]?))
    _ (s, i) ?_ hinv
  intro ⟨w, k⟩ ⟨hwl, hkt, hw⟩
  unfold client_blocks.rename_chunk_slots_loop.body
  simp only
  by_cases hlt : k < take
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < take.val := by scalar_tac
    have hkw : k.val < w.val.length := by omega
    step as ⟨word, hword⟩
    have hgw : w.val[k.val]? = some word := get?_at hkw hword
    have hgw0 : s0.val[k.val]? = some word := by
      have := hw k.val (by omega); rw [ite_eq_right (by omega), hgw] at this; exact this.symm
    step as ⟨block, hblock⟩
    step as ⟨bkc, hbkc⟩
    step as ⟨w1, hw1⟩
    step as ⟨w', hw'⟩
    have hset : w'.val = w.val.set k.val w1 := by rw [hw']; simp
    step as ⟨k1, hk1⟩
    have hk1v : k1.val = k.val + 1 := by scalar_tac
    refine ⟨by rw [hset, List.length_set]; exact hwl, by omega, ?_, by omega⟩
    intro p hp
    by_cases ep : p = k.val
    · rw [ite_eq_left (by omega), ep]
      have hsp : w'.val[k.val]? = some w1 := by rw [hset, get?_set, ite_eq_left ⟨rfl, hkw⟩]
      rw [blockAt_of_get? hsp, blockAt_of_get? hgw0, hw1, hblock]
      show (⟨(blockOf word).clock.val, toKind bkc⟩ : MBlock) =
        ⟨(blockOf word).clock.val, remapKind moved.val (toKind (blockOf word).kind)⟩
      rw [hbkc, hblock]
    · have hsp : w'.val[p]? = w.val[p]? := by rw [hset, get?_set, ite_eq_right (fun h => ep h.1)]
      have hprev := hw p hp
      by_cases hpk : p < k.val
      · rw [ite_eq_left (by omega), blockAt_congr hsp]
        rw [ite_eq_left hpk] at hprev; exact hprev
      · rw [ite_eq_right (by omega), hsp]
        rw [ite_eq_right hpk] at hprev; exact hprev
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = take.val := by scalar_tac
    refine ⟨hwl, fun p hp => ?_⟩
    have := hw p hp; rw [hke] at this; exact this

@[step]
theorem rename_chunk_slots_spec (words : Slice Std.U128) (take : Std.Usize) (moved : Slice Std.U32)
    (htake : take.val ≤ words.val.length) :
    client_blocks.rename_chunk_slots words take moved ⦃ r =>
      r.val.length = words.val.length ∧
      ∀ p, p < words.val.length →
        (if p < take.val then
          toBlock (blockAt r.val p) = remapBlock moved.val (toBlock (blockAt words.val p))
        else r.val[p]? = words.val[p]?) ⦄ :=
  rename_chunk_slots_loop_spec words words take moved 0#usize htake
    ⟨rfl, by scalar_tac, fun p _ => by rw [ite_eq_right (by scalar_tac)]⟩

theorem rename_slots_loop_spec (cb0 cb : client_blocks.ClientBlocksCore) (moved : Slice Std.U32)
    (rem c : Std.Usize)
    (hinv : cb.end_clock = cb0.end_clock ∧
      cb.chunks.val.length = cb0.chunks.val.length ∧
      c.val ≤ cb0.chunks.val.length ∧
      (∀ (k : Nat) v0, cb0.chunks.val[k]? = some v0 → ∃ v, cb.chunks.val[k]? = some v ∧ (chunkWords v).length = (chunkWords v0).length) ∧
      (∀ k, c.val ≤ k → k < cb0.chunks.val.length → cb.chunks.val[k]? = cb0.chunks.val[k]?) ∧
      rem.val = 4294967295 - min (prefixLen cb0.chunks.val c.val) 4294967295 ∧
      (∀ p, p < (toBlocks cb0).length →
        (toBlocks cb)[p]? = if p < min (prefixLen cb0.chunks.val c.val) 4294967295
          then ((toBlocks cb0)[p]?).map (remapBlock moved.val)
          else (toBlocks cb0)[p]?)) :
    client_blocks.ClientBlocksCore.rename_slots_loop cb moved rem c ⦃ p =>
      toBlocks { chunks := p.1, end_clock := p.2 } = (toBlocks cb0).map (remapBlock moved.val) ∧
      p.2 = cb0.end_clock ⦄ := by
  have hpre_eq : ∀ (ch1 ch2 : List (alloc.vec.Vec Std.U128)),
      ch1.length = ch2.length →
      (∀ (k : Nat) v2, ch2[k]? = some v2 → ∃ v1, ch1[k]? = some v1 ∧ (chunkWords v1).length = (chunkWords v2).length) →
      ∀ k, prefixLen ch1 k = prefixLen ch2 k := by
    intro ch1 ch2 hlen hcw k
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases hk : k < ch2.length
      · obtain ⟨v2, hv2⟩ := get?_some hk
        obtain ⟨v1, hv1, hl12⟩ := hcw k v2 hv2
        rw [prefixLen_succ hv1, prefixLen_succ hv2, ih, hl12]
      · rw [prefixLen_all ch1 (by omega), prefixLen_all ch2 (by omega)]
        rw [← prefixLen_all ch1 (by omega : ch1.length ≤ k), ← prefixLen_all ch2 (by omega : ch2.length ≤ k)]
        exact ih
  unfold client_blocks.ClientBlocksCore.rename_slots_loop
  refine loop.spec_decr_nat
    (fun ((_, _, k) : client_blocks.ClientBlocksCore × Std.Usize × Std.Usize) =>
      cb0.chunks.val.length - k.val)
    (fun ((cur, rm, k) : client_blocks.ClientBlocksCore × Std.Usize × Std.Usize) =>
      cur.end_clock = cb0.end_clock ∧
      cur.chunks.val.length = cb0.chunks.val.length ∧
      k.val ≤ cb0.chunks.val.length ∧
      (∀ (j : Nat) v0, cb0.chunks.val[j]? = some v0 → ∃ v, cur.chunks.val[j]? = some v ∧ (chunkWords v).length = (chunkWords v0).length) ∧
      (∀ j, k.val ≤ j → j < cb0.chunks.val.length → cur.chunks.val[j]? = cb0.chunks.val[j]?) ∧
      rm.val = 4294967295 - min (prefixLen cb0.chunks.val k.val) 4294967295 ∧
      (∀ p, p < (toBlocks cb0).length →
        (toBlocks cur)[p]? = if p < min (prefixLen cb0.chunks.val k.val) 4294967295
          then ((toBlocks cb0)[p]?).map (remapBlock moved.val)
          else (toBlocks cb0)[p]?))
    (fun (p : alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.U64) =>
      toBlocks { chunks := p.1, end_clock := p.2 } = (toBlocks cb0).map (remapBlock moved.val) ∧
      p.2 = cb0.end_clock)
    _ (cb, rem, c) ?_ hinv
  intro ⟨cur, rm, k⟩ ⟨hend, hlen, hkl, hcwlen, hsame, hrm, hbl⟩
  unfold client_blocks.ClientBlocksCore.rename_slots_loop.body
  simp only
  by_cases hlt : k < alloc.vec.Vec.len cur.chunks
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < cb0.chunks.val.length := by scalar_tac
    have hkcur : k.val < cur.chunks.val.length := by omega
    by_cases hpos : rm > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hrm_pos : 0 < rm.val := by scalar_tac
      have hpre_lt : prefixLen cb0.chunks.val k.val < 4294967295 := by omega
      have hpre_cur : prefixLen cur.chunks.val k.val = prefixLen cb0.chunks.val k.val :=
        hpre_eq cur.chunks.val cb0.chunks.val hlen hcwlen k.val
      step as ⟨v, hv⟩
      have hgv : cur.chunks.val[k.val]? = some v := get?_at hkcur hv
      have hgv0 : cb0.chunks.val[k.val]? = some v := by rw [← hsame k.val (Nat.le_refl _) hkv, hgv]
      step as ⟨el, hel⟩
      have helv : el.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hel
      step as ⟨take, htake⟩
      have htakev : take.val = min (chunkWords v).length rm.val := by scalar_tac
      step as ⟨v1, back, hv1, hback⟩
      have hv1eq : v1 = v := by
        have := get?_at hkcur hv1; rw [hgv] at this; exact Option.some.inj this.symm
      simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
      have htake_le : take.val ≤ v1.slice.val.length := by
        change take.val ≤ v1.val.length; rw [hv1eq]; have := length_chunkWords v; omega
      step with rename_chunk_slots_spec v1.slice take moved htake_le as ⟨s2, hs2len, hs2g⟩
      change s2.val.length = v1.val.length at hs2len
      rw [hv1eq] at hs2len
      change ∀ p, p < v1.val.length → (if p < take.val then toBlock (blockAt s2.val p) = remapBlock moved.val (toBlock (blockAt v1.val p)) else s2.val[p]? = v1.val[p]?) at hs2g
      rw [hv1eq] at hs2g
      step as ⟨rm1, hrm1⟩
      step as ⟨k1, hk1⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      let v2 : alloc.vec.Vec Std.U128 := { slice := s2 }
      let cur' : client_blocks.ClientBlocksCore := { cur with chunks := back v2 }
      have hch'v : cur'.chunks.val = cur.chunks.val.set k.val v2 := by
        show (back _).val = _; rw [hback]; simp
      have hcw_v2 : (chunkWords v2).length = (chunkWords v).length := by
        rw [length_chunkWords, length_chunkWords]; show min s2.val.length 256 = _; rw [hs2len]
      have hcwlen' : ∀ (j : Nat) v0, cb0.chunks.val[j]? = some v0 →
          ∃ u, cur'.chunks.val[j]? = some u ∧ (chunkWords u).length = (chunkWords v0).length := by
        intro j v0 hj
        rw [hch'v, get?_set]
        by_cases ej : j = k.val
        · subst ej; rw [hgv0] at hj; cases hj; rw [ite_eq_left ⟨rfl, hkcur⟩]
          exact ⟨v2, rfl, hcw_v2⟩
        · rw [ite_eq_right (fun h => ej h.1)]; exact hcwlen j v0 hj
      have hlen' : cur'.chunks.val.length = cb0.chunks.val.length := by rw [hch'v, List.length_set]; exact hlen
      have hsucc := prefixLen_succ hgv0
      refine ⟨hend, hlen', by omega, hcwlen', ?_, ?_, ?_, by omega⟩
      · intro j hj1 hj2
        rw [hch'v, get?_set, ite_eq_right (by omega)]
        exact hsame j (by omega) hj2
      · rw [hk1v, hsucc]; scalar_tac
      · intro p hp
        have hp_lt_blocks : p < (blocksOf cb0).length := by rw [← toBlocks_length]; exact hp
        have hp_max : p < 4294967295 := by have := length_blocksOf_le cb0; omega
        have hp_all0 : p < (allWords cb0.chunks.val).length := by rw [length_blocksOf] at hp_lt_blocks; omega
        have hall_cur' : (allWords cur'.chunks.val).length = (allWords cb0.chunks.val).length := by
          rw [← prefixLen_all cur'.chunks.val (Nat.le_refl _), ← prefixLen_all cb0.chunks.val (Nat.le_refl _), hlen']
          exact hpre_eq cur'.chunks.val cb0.chunks.val hlen' hcwlen' cb0.chunks.val.length
        have hall_cur : (allWords cur.chunks.val).length = (allWords cb0.chunks.val).length := by
          rw [← prefixLen_all cur.chunks.val (Nat.le_refl _), ← prefixLen_all cb0.chunks.val (Nat.le_refl _), hlen]
          exact hpre_eq cur.chunks.val cb0.chunks.val hlen hcwlen cb0.chunks.val.length
        have hget_all : allWords cur'.chunks.val =
            allWords (cur.chunks.val.take k.val) ++ chunkWords v2 ++ allWords (cur.chunks.val.drop (k.val + 1)) := by
          rw [hch'v, allWords_set_chunk hgv]
        have hget_all_cur : allWords cur.chunks.val =
            allWords (cur.chunks.val.take k.val) ++ chunkWords v ++ allWords (cur.chunks.val.drop (k.val + 1)) :=
          allWords_split_at hgv
        rw [hk1v, hsucc]
        by_cases h1 : p < prefixLen cb0.chunks.val k.val
        · have heq_w : (allWords cur'.chunks.val)[p]? = (allWords cur.chunks.val)[p]? := by
            rw [hget_all, hget_all_cur, List.append_assoc, List.append_assoc,
                get?_append_left (by show p < prefixLen cur.chunks.val k.val; omega),
                get?_append_left (by show p < prefixLen cur.chunks.val k.val; omega)]
          have heq_tb : (toBlocks cur')[p]? = (toBlocks cur)[p]? := by
            rw [toBlocks_get?, toBlocks_get?, get?_blocksOf, get?_blocksOf, get?_wordsOf, get?_wordsOf,
                ite_eq_left hp_max, ite_eq_left hp_max, heq_w]
          rw [heq_tb, hbl p hp, ite_eq_left (by omega), ite_eq_left (by omega)]
        · by_cases h2 : p < min (prefixLen cb0.chunks.val k.val + (chunkWords v).length) 4294967295
          · rw [ite_eq_left h2]
            have ho : p - prefixLen cb0.chunks.val k.val < (chunkWords v).length := by omega
            have ho_take : p - prefixLen cb0.chunks.val k.val < take.val := by omega
            have ho_v : p - prefixLen cb0.chunks.val k.val < v.val.length := by have := length_chunkWords v; omega
            obtain ⟨w_old, hw_old⟩ := get?_some ho_v
            obtain ⟨w_new, hw_new⟩ := get?_some (by rw [hs2len]; exact ho_v : p - prefixLen cb0.chunks.val k.val < s2.val.length)
            have hcv2 : cur'.chunks.val[k.val]? = some v2 := by rw [hch'v, get?_set, ite_eq_left ⟨rfl, hkcur⟩]
            have hpre_cur' : prefixLen cur'.chunks.val k.val = prefixLen cb0.chunks.val k.val :=
              hpre_eq cur'.chunks.val cb0.chunks.val hlen' hcwlen' k.val
            have e : prefixLen cur'.chunks.val k.val + (p - prefixLen cb0.chunks.val k.val) = p := by omega
            have e0 : prefixLen cb0.chunks.val k.val + (p - prefixLen cb0.chunks.val k.val) = p := by omega
            have hb_new : (blocksOf cur')[p]? = some (blockOf w_new) := by
              rw [← e]; exact get?_blocksOf_at hcv2 (by rw [hcw_v2]; exact ho) (by omega) hw_new
            have hb_old : (blocksOf cb0)[p]? = some (blockOf w_old) := by
              rw [← e0]; exact get?_blocksOf_at hgv0 ho (by omega) hw_old
            rw [toBlocks_get?, hb_new, toBlocks_get?, hb_old]
            simp only [Option.map_some, Option.some.injEq]
            have hren := hs2g (p - prefixLen cb0.chunks.val k.val) ho_v
            rw [ite_eq_left ho_take, blockAt_of_get? hw_new, blockAt_of_get? hw_old] at hren
            exact hren
          · rw [ite_eq_right h2]
            have hp_ge : prefixLen cur.chunks.val k.val + (chunkWords v).length ≤ p := by omega
            have heq_w : (allWords cur'.chunks.val)[p]? = (allWords cur.chunks.val)[p]? := by
              rw [hget_all, hget_all_cur, List.getElem?_append_right (by rw [List.length_append, hcw_v2]; exact hp_ge),
                  List.getElem?_append_right (by rw [List.length_append]; exact hp_ge),
                  List.length_append, List.length_append, hcw_v2]
            have heq_tb : (toBlocks cur')[p]? = (toBlocks cur)[p]? := by
              rw [toBlocks_get?, toBlocks_get?, get?_blocksOf, get?_blocksOf, get?_wordsOf, get?_wordsOf,
                  ite_eq_left hp_max, ite_eq_left hp_max, heq_w]
            rw [heq_tb, hbl p hp, ite_eq_right (by omega)]
    · simp only [hpos, ↓reduceIte, spec_ok]
      have hrm0 : rm.val = 0 := by scalar_tac
      have hge_max : 4294967295 ≤ prefixLen cb0.chunks.val k.val := by omega
      have hlen_tb : (toBlocks cur).length = (toBlocks cb0).length := by
        rw [toBlocks_length, toBlocks_length, length_blocksOf, length_blocksOf,
            ← prefixLen_all cur.chunks.val (Nat.le_refl _), ← prefixLen_all cb0.chunks.val (Nat.le_refl _),
            hlen, hpre_eq cur.chunks.val cb0.chunks.val hlen hcwlen cb0.chunks.val.length]
      refine ⟨?_, hend⟩
      apply ext_get?; intro p
      rw [get?_map]
      by_cases hp : p < (toBlocks cb0).length
      · have hp_max : p < 4294967295 := by rw [toBlocks_length] at hp; have := length_blocksOf_le cb0; omega
        have := hbl p hp
        rw [ite_eq_left (by omega)] at this
        simpa [toBlocks, blocksOf, wordsOf] using this
      · rw [get?_none (by show (toBlocks cur).length ≤ p; omega), get?_none (by omega)]; rfl
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = cb0.chunks.val.length := by scalar_tac
    have hlen_tb : (toBlocks cur).length = (toBlocks cb0).length := by
      rw [toBlocks_length, toBlocks_length, length_blocksOf, length_blocksOf,
          ← prefixLen_all cur.chunks.val (Nat.le_refl _), ← prefixLen_all cb0.chunks.val (Nat.le_refl _),
          hlen, hpre_eq cur.chunks.val cb0.chunks.val hlen hcwlen cb0.chunks.val.length]
    refine ⟨?_, hend⟩
    apply ext_get?; intro p
    rw [get?_map]
    by_cases hp : p < (toBlocks cb0).length
    · have hp_min : p < min (prefixLen cb0.chunks.val k.val) 4294967295 := by
        rw [hke, prefixLen_all cb0.chunks.val (Nat.le_refl _), ← length_blocksOf, ← toBlocks_length]; exact hp
      have := hbl p hp
      rw [ite_eq_left hp_min] at this
      simpa [toBlocks, blocksOf, wordsOf] using this
    · rw [get?_none (by show (toBlocks cur).length ≤ p; omega), get?_none (by omega)]; rfl

theorem rename_slots_spec (cb : client_blocks.ClientBlocksCore) (moved : Slice Std.U32) :
    client_blocks.ClientBlocksCore.rename_slots cb moved ⦃ cb' =>
      toBlocks cb' = (toBlocks cb).map (remapBlock moved.val) ∧
      cb'.end_clock = cb.end_clock ⦄ := by
  unfold client_blocks.ClientBlocksCore.rename_slots
  simp only [client_blocks.MAX_BLOCKS]
  step with rename_slots_loop_spec cb cb moved 4294967295#usize 0#usize
    ⟨rfl, rfl, by scalar_tac, fun _ v0 h => ⟨v0, h, rfl⟩, fun _ _ _ => rfl,
     by simp [prefixLen_zero], fun p _ => by simp [prefixLen_zero]⟩ as ⟨chunks', ec', hp1, hp2⟩
  exact ⟨hp1, hp2⟩

structure RemapPost (cb : client_blocks.ClientBlocksCore) (moved : Slice Std.U32)
    (r : core.result.Result Unit client_blocks.StoreError)
    (cb' : client_blocks.ClientBlocksCore) : Prop where
  err : ∀ e, r = core.result.Result.Err e → cb' = cb
  ok : r = core.result.Result.Ok () →
    SlotsMoved (blocksOf cb) moved.val ∧
      toBlocks cb' = (toBlocks cb).map (remapBlock moved.val) ∧
      cb'.end_clock = cb.end_clock
  accepts : SlotsMoved (blocksOf cb) moved.val → r = core.result.Result.Ok ()

@[step]
theorem remap_slots_spec (cb : client_blocks.ClientBlocksCore) (moved : Slice Std.U32) :
    client_blocks.ClientBlocksCore.remap_slots cb moved ⦃ r cb' =>
      RemapPost cb moved r cb' ⦄ := by
  unfold client_blocks.ClientBlocksCore.remap_slots
  step with slots_moved_spec cb moved as ⟨b, hb⟩
  by_cases hs : b = true
  · simp only [hs, ↓reduceIte]
    step with rename_slots_spec cb moved as ⟨cb1, hbl, he⟩
    exact ⟨(fun _ h => nomatch h), fun _ => ⟨hb.mp hs, hbl, he⟩, fun _ => rfl⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, spec_ok, uncurry'_pair]
    exact ⟨fun _ _ => rfl, (fun h => nomatch h), fun hall => absurd (hb.mpr hall) hs⟩

theorem timelineWF_map {blocks : List MBlock} {stop : Nat} (h : TimelineWF blocks stop)
    {g : MBlock → MBlock} (hg : ∀ b, (g b).clock = b.clock) :
    TimelineWF (blocks.map g) stop := by
  have key : ∀ (p : Nat) (x : MBlock), (blocks.map g)[p]? = some x →
      ∃ x', blocks[p]? = some x' ∧ x.clock = x'.clock := by
    intro p x hx
    rw [get?_map] at hx
    cases hb : blocks[p]? with
    | none => rw [hb] at hx; cases hx
    | some x' => rw [hb] at hx; cases hx; exact ⟨x', rfl, hg x'⟩
  constructor
  · intro p q x y hpq hx hy
    obtain ⟨x', hx', ex⟩ := key p x hx
    obtain ⟨y', hy', ey⟩ := key q y hy
    rw [ex, ey]
    exact h.sorted p q x' y' hpq hx' hy'
  · intro p x hx
    obtain ⟨x', hx', ex⟩ := key p x hx
    rw [ex]
    exact h.below p x' hx'

theorem remap_slots_wf {cb cb' : client_blocks.ClientBlocksCore} {moved : Slice Std.U32}
    {r : core.result.Result Unit client_blocks.StoreError} (hwf : WF cb)
    (h : RemapPost cb moved r cb') : WF cb' ∧ cb'.end_clock = cb.end_clock := by
  cases r with
  | Err e => rw [h.err e rfl]; exact ⟨hwf, rfl⟩
  | Ok u =>
    obtain ⟨_, hbl, he⟩ := h.ok rfl
    refine ⟨⟨?_⟩, he⟩
    rw [hbl, he]
    exact timelineWF_map hwf.timeline (fun _ => rfl)

theorem remap_slots_block {cb cb' : client_blocks.ClientBlocksCore} {moved : Slice Std.U32}
    (h : RemapPost cb moved (core.result.Result.Ok ()) cb') {p : Nat} {b : MBlock}
    (hb : (toBlocks cb)[p]? = some b) :
    ∃ b', (toBlocks cb')[p]? = some b' ∧ b'.clock = b.clock ∧ b'.kind.dead = b.kind.dead ∧
      (∀ s, b.kind.slot = some s →
        ∃ t, movedTo moved.val s = some t ∧ b'.kind.slot = some t) ∧
      (b.kind.slot = none → b' = b) := by
  obtain ⟨hall, hbl, _⟩ := h.ok rfl
  refine ⟨remapBlock moved.val b, ?_, rfl, remapKind_dead _ _, ?_, ?_⟩
  · simp [hbl, hb]
  · intro s hs
    rw [toBlocks_get?] at hb
    cases hc : (blocksOf cb)[p]? with
    | none => rw [hc] at hb; cases hb
    | some c =>
      rw [hc] at hb; cases hb
      have hks : (kindSlot c.kind).map (fun i : Std.U32 => i.val) = some s := by
        rw [kindSlot_val]; exact hs
      cases hk : kindSlot c.kind with
      | none => rw [hk] at hks; cases hks
      | some i =>
        rw [hk] at hks; cases hks
        obtain ⟨t, ht⟩ := hall p c i hc hk
        exact ⟨t, ht, remapKind_slot _ hs ht⟩
  · intro hs
    cases b with
    | mk clock kind =>
      have hs' : kind.slot = none := hs
      show (⟨clock, remapKind moved.val kind⟩ : MBlock) = ⟨clock, kind⟩
      rw [remapKind_no_slot _ hs']

end YoctoCore.Properties.ClientBlocks
