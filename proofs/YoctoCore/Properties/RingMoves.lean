/-
Structural primitives on chunks of words (`y_octo_core::client_blocks`):
- `shift_down_by` (in-chunk block shift for multi-block merges)
- `insert_word_in_chunk` (in-chunk insertion using `slide_up`)
- `push_word` (appending a word to the last chunk or opening a new chunk)
- `insert_at_chunk` (inserting into a chunk or splitting a full chunk in half)
- `compact_empty_chunks` (removing empty chunks without changing `allWords`)
- `trim_to_cap` (dropping raw words past `MAX_BLOCKS` without changing `wordsOf`)
- `merge_cross_chunks_loop` (clearing middle chunks between `c1` and `c2`)
- `allWords` / `wordsOf` / `blocksOf` congruence lemmas for chunk updates.
-/
import Aeneas
import YoctoCore.Code.Types
import YoctoCore.Code.Funs
import YoctoCore.Properties.ListAux
import YoctoCore.Properties.Ring

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open YoctoCore.Code
open YoctoCore.Properties.ListAux
open YoctoCore.Properties.Ring

set_option maxHeartbeats 600000
set_option autoImplicit false

namespace YoctoCore.Properties.Ring

theorem get?_insAt {α : Type _} (l : List α) (i : Nat) (a : α) (hi : i ≤ l.length) (p : Nat) :
    (insAt l i a)[p]? = if p < i then l[p]? else if p = i then some a else l[p - 1]? := by
  by_cases h1 : p < i
  · rw [ite_eq_left h1, get?_insAt_lt l a h1 hi]
  · by_cases h2 : p = i
    · rw [ite_eq_right h1, ite_eq_left h2, h2, get?_insAt_self l a hi]
    · rw [ite_eq_right h1, ite_eq_right h2]
      have hp : p = (p - 1) + 1 := by omega
      conv => lhs; rw [hp]
      exact get?_insAt_gt l a (by omega)

/-! ## `shift_down_by` -/

theorem shift_down_by_loop_spec (s0 s : Slice Std.U128) (gap i : Std.Usize)
    (hgap : gap.val ≤ i.val)
    (hinv : s.val.length = s0.val.length ∧ i.val ≤ s0.val.length ∧
      ∀ p : Nat, s.val[p]? =
        if i.val - gap.val ≤ p ∧ p + gap.val < i.val then s0.val[p + gap.val]?
        else s0.val[p]?) :
    client_blocks.shift_down_by_loop s gap i ⦃ r =>
      r.val.length = s0.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if i.val - gap.val ≤ p ∧ p + gap.val < s0.val.length then s0.val[p + gap.val]?
        else s0.val[p]? ⦄ := by
  unfold client_blocks.shift_down_by_loop
  let from0 := i.val
  refine loop.spec_decr_nat
    (fun ((_, k) : Slice Std.U128 × Std.Usize) => s0.val.length - k.val)
    (fun ((w, k) : Slice Std.U128 × Std.Usize) =>
      w.val.length = s0.val.length ∧ from0 ≤ k.val ∧ k.val ≤ s0.val.length ∧
      ∀ p : Nat, w.val[p]? =
        if from0 - gap.val ≤ p ∧ p + gap.val < k.val then s0.val[p + gap.val]?
        else s0.val[p]?)
    (fun (r : Slice Std.U128) => r.val.length = s0.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if from0 - gap.val ≤ p ∧ p + gap.val < s0.val.length then s0.val[p + gap.val]?
        else s0.val[p]?)
    _ (s, i) ?_ ⟨hinv.1, Nat.le_refl _, hinv.2.1, hinv.2.2⟩
  intro ⟨w, k⟩ ⟨hwl, hfk, hkl, hw⟩
  unfold client_blocks.shift_down_by_loop.body
  simp only
  by_cases hlt : k < Slice.len w
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < s0.val.length := by
      have := Slice.len_val w
      scalar_tac
    have hkw : k.val < w.val.length := by omega
    step as ⟨x, hx⟩
    have hgx : w.val[k.val]? = some x := get?_at hkw hx
    have hxg0 : s0.val[k.val]? = some x := by
      have := hw k.val
      rw [hgx, ite_eq_right (by omega)] at this
      exact this.symm
    step as ⟨dst, hdst⟩
    have hdstv : dst.val = k.val - gap.val := by scalar_tac
    have hdstl : dst.val < w.val.length := by omega
    step as ⟨w1, hw1⟩
    have hset : w1.val = w.val.set dst.val x := by rw [hw1]; simp
    step as ⟨k1, hk1⟩
    have hk1v : k1.val = k.val + 1 := by scalar_tac
    refine ⟨?_, by omega, by omega, ?_, by omega⟩
    · rw [hset, List.length_set]; exact hwl
    · intro p
      rw [hset, get?_set]
      by_cases hp : p = dst.val
      · rw [ite_eq_left ⟨hp, hdstl⟩, ite_eq_left (by omega)]
        have : p + gap.val = k.val := by omega
        rw [this, hxg0]
      · rw [ite_eq_right (fun hc => hp hc.1), hw p]
        by_cases hc : from0 - gap.val ≤ p ∧ p + gap.val < k.val
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = s0.val.length := by
      have := Slice.len_val w
      scalar_tac
    refine ⟨hwl, fun p => ?_⟩
    rw [hw p, hke]

@[step]
theorem shift_down_by_spec (words : Slice Std.U128) (from_ gap : Std.Usize)
    (hgap : gap.val ≤ from_.val) (hfl : from_.val ≤ words.val.length) :
    client_blocks.shift_down_by words from_ gap ⦃ r =>
      r.val.length = words.val.length ∧
      ∀ p : Nat, r.val[p]? =
        if from_.val - gap.val ≤ p ∧ p + gap.val < words.val.length
        then words.val[p + gap.val]?
        else words.val[p]? ⦄ := by
  unfold client_blocks.shift_down_by
  refine shift_down_by_loop_spec words words gap from_ hgap ⟨rfl, hfl, fun p => ?_⟩
  rw [ite_eq_right (by omega)]

/-! ## `insert_word_in_chunk` -/

@[step]
theorem insert_word_in_chunk_spec (chunk : alloc.vec.Vec Std.U128) (at_ : Std.Usize)
    (word : Std.U128) (hcap : chunk.val.length < 256) (hat : at_.val ≤ chunk.val.length) :
    client_blocks.insert_word_in_chunk chunk at_ word ⦃ r =>
      r.val = insAt chunk.val at_.val word ⦄ := by
  unfold client_blocks.insert_word_in_chunk
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  have hcl : chunk.val.length < Std.Usize.max := by omega
  step as ⟨chunk1, hchunk1⟩
  have hc1l : chunk1.val.length = chunk.val.length + 1 := by
    rw [hchunk1, List.length_append, List.length_singleton]
  by_cases hlt : at_ < alloc.vec.Vec.len chunk
  · simp only [hlt, ↓reduceIte]
    have hatlt : at_.val < chunk.val.length := by scalar_tac
    step as ⟨i, hi⟩
    have hiv : i.val = chunk.val.length + 1 := by scalar_tac
    step as ⟨s, back, hs, _hslen, hback⟩
    have hsv : s.val = chunk1.val.slice at_.val i.val := by simpa using hs
    have hslen : s.val.length = chunk.val.length + 1 - at_.val := by
      rw [hsv, List.slice_length]; omega
    step as ⟨s1, hs1len, hs1g⟩
    let chunk2 := back s1
    have hc2v : chunk2.val = chunk1.val.setSlice! at_.val s1.val := by
      dsimp only [chunk2]; rw [hback]
      simp only [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]
    have hc2len : chunk2.val.length = chunk.val.length + 1 := by
      rw [hc2v, List.length_setSlice!]; exact hc1l
    have hat2 : at_.val < chunk2.val.length := by omega
    step as ⟨_, back1, _, hback1⟩
    have hres : (back1 word).val = chunk2.val.set at_.val word := by
      dsimp only [chunk2]; rw [hback1]; simp
    apply ext_get?
    intro p
    rw [hres, get?_set, get?_insAt _ _ _ (by omega)]
    by_cases hp : p = at_.val
    · rw [ite_eq_left ⟨hp, hat2⟩, ite_eq_right (by omega), ite_eq_left hp]
    · rw [ite_eq_right (fun hc => hp hc.1)]
      rw [hc2v, get?_setSlice chunk1.val s1.val at_.val p (by omega)]
      by_cases hltp : p < at_.val
      · rw [ite_eq_right (by omega), ite_eq_left hltp, hchunk1, get?_append_left (by omega)]
      · rw [ite_eq_right hltp, ite_eq_right hp]
        by_cases hrange : p < chunk.val.length + 1
        · rw [ite_eq_left (by omega), hs1g (p - at_.val), ite_eq_left (by omega)]
          rw [hsv, get?_slice chunk1.val at_.val i.val (p - at_.val - 1) (by omega),
              ite_eq_left (by omega), hchunk1]
          have heq : at_.val + (p - at_.val - 1) = p - 1 := by omega
          rw [heq, get?_append_left (by omega)]
        · rw [ite_eq_right (by omega), get?_none (by omega), get?_none (by omega)]
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hateq : at_.val = chunk.val.length := by scalar_tac
    rw [hchunk1, hateq, insAt_length]

/-! ## `allWords` congruence lemmas -/

theorem allWords_set_chunk {chunks : List (alloc.vec.Vec Std.U128)} {c : Nat}
    {v v' : alloc.vec.Vec Std.U128} (hc : chunks[c]? = some v) :
    allWords (chunks.set c v') =
      allWords (chunks.take c) ++ chunkWords v' ++ allWords (chunks.drop (c + 1)) := by
  have hlt : c < chunks.length := get?_lt hc
  have hset : chunks.set c v' = chunks.take c ++ [v'] ++ chunks.drop (c + 1) := by
    apply ext_get?
    intro k
    rw [get?_set]
    by_cases hk : k = c
    · rw [ite_eq_left ⟨hk, hlt⟩, List.append_assoc, hk]
      have htlen : (chunks.take c).length = c := by rw [List.length_take]; omega
      rw [List.getElem?_append_right (by omega), htlen, Nat.sub_self]
      rfl
    · rw [ite_eq_right (fun h => hk h.1), List.append_assoc]
      by_cases hkl : k < c
      · rw [get?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt hkl]
      · have hgt : c < k := by omega
        have htlen : (chunks.take c).length = c := by rw [List.length_take]; omega
        rw [List.getElem?_append_right (by omega), htlen]
        have e : k - c = (k - (c + 1)) + 1 := by omega
        simp only [List.singleton_append]
        rw [e, List.getElem?_cons_succ, List.getElem?_drop]
        congr 1; omega
  rw [hset, allWords_append, allWords_append]
  simp [allWords]

theorem allWords_set_word {chunks : List (alloc.vec.Vec Std.U128)} {c o : Nat}
    {v v' : alloc.vec.Vec Std.U128} {w : Std.U128}
    (hc : chunks[c]? = some v) (ho : o < (chunkWords v).length)
    (hcv' : chunkWords v' = (chunkWords v).set o w) :
    allWords (chunks.set c v') = (allWords chunks).set (prefixLen chunks c + o) w := by
  rw [allWords_set_chunk hc, allWords_split_at hc, hcv']
  unfold prefixLen
  generalize hA : allWords (chunks.take c) = A
  generalize hB : chunkWords v = B at ho ⊢
  generalize hC : allWords (chunks.drop (c + 1)) = C
  apply ext_get?
  intro p
  rw [get?_set]
  have hlen : (A ++ B ++ C).length = A.length + B.length + C.length := by
    simp only [List.length_append]
  by_cases hp : p = A.length + o
  · rw [ite_eq_left ⟨hp, by omega⟩, hp, List.append_assoc, get?_append_right,
        get?_append_left (by rw [List.length_set]; exact ho), get?_set, ite_eq_left ⟨rfl, ho⟩]
  · rw [ite_eq_right (fun h => hp h.1), List.append_assoc A (B.set o w) C, List.append_assoc A B C]
    by_cases h1 : p < A.length
    · rw [get?_append_left h1, get?_append_left h1]
    · have hle1 : A.length ≤ p := by omega
      rw [List.getElem?_append_right hle1, List.getElem?_append_right hle1]
      by_cases h2 : p - A.length < B.length
      · have h2' : p - A.length < (B.set o w).length := by rw [List.length_set]; exact h2
        rw [get?_append_left h2', get?_append_left h2, get?_set, ite_eq_right (by omega)]
      · have hle2 : B.length ≤ p - A.length := by omega
        have hle2' : (B.set o w).length ≤ p - A.length := by rw [List.length_set]; exact hle2
        rw [List.getElem?_append_right hle2', List.getElem?_append_right hle2, List.length_set]

theorem allWords_ins_in_chunk {chunks : List (alloc.vec.Vec Std.U128)} {c ins : Nat}
    {v v' : alloc.vec.Vec Std.U128} {w : Std.U128}
    (hc : chunks[c]? = some v) (hins : ins ≤ (chunkWords v).length)
    (hcv' : chunkWords v' = insAt (chunkWords v) ins w) :
    allWords (chunks.set c v') = insAt (allWords chunks) (prefixLen chunks c + ins) w := by
  rw [allWords_set_chunk hc, allWords_split_at hc, hcv', insAt_eq, insAt_eq]
  unfold prefixLen
  generalize allWords (chunks.take c) = A
  generalize chunkWords v = B at hins ⊢
  generalize allWords (chunks.drop (c + 1)) = C
  rw [List.take_append, List.take_append, List.drop_append, List.drop_append]
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
  have hAt : A.take (A.length + ins) = A := List.take_of_length_le (by omega)
  have hAd : A.drop (A.length + ins) = [] := List.drop_eq_nil_of_le (by omega)
  rw [hAt, hAd, show A.length + ins - A.length = ins by omega, hlen,
      show A.length + ins - (A.length + B.length) = 0 by omega]
  simp [List.append_assoc]

theorem allWords_split_chunk {chunks : List (alloc.vec.Vec Std.U128)} {c ins : Nat}
    {v left right : alloc.vec.Vec Std.U128} {w : Std.U128}
    (hc : chunks[c]? = some v) (hins : ins ≤ (chunkWords v).length)
    (hconcat : chunkWords left ++ chunkWords right = insAt (chunkWords v) ins w) :
    allWords (chunks.take c ++ [left, right] ++ chunks.drop (c + 1)) =
      insAt (allWords chunks) (prefixLen chunks c + ins) w := by
  have h1 : allWords (chunks.take c ++ [left, right] ++ chunks.drop (c + 1)) =
      allWords (chunks.take c) ++ (chunkWords left ++ chunkWords right) ++
        allWords (chunks.drop (c + 1)) := by
    rw [allWords_append, allWords_append]
    simp [allWords, List.append_assoc]
  rw [h1, hconcat, allWords_split_at hc, insAt_eq, insAt_eq]
  unfold prefixLen
  generalize allWords (chunks.take c) = A
  generalize chunkWords v = B at hins ⊢
  generalize allWords (chunks.drop (c + 1)) = C
  rw [List.take_append, List.take_append, List.drop_append, List.drop_append]
  have hlen : (A ++ B).length = A.length + B.length := List.length_append
  have hAt : A.take (A.length + ins) = A := List.take_of_length_le (by omega)
  have hAd : A.drop (A.length + ins) = [] := List.drop_eq_nil_of_le (by omega)
  rw [hAt, hAd, show A.length + ins - A.length = ins by omega, hlen,
      show A.length + ins - (A.length + B.length) = 0 by omega]
  simp [List.append_assoc]

theorem allWords_del_in_chunk {chunks : List (alloc.vec.Vec Std.U128)} {c o1 o2 : Nat}
    {v v' : alloc.vec.Vec Std.U128}
    (hc : chunks[c]? = some v) (ho12 : o1 ≤ o2) (ho2 : o2 < (chunkWords v).length)
    (hcv' : chunkWords v' = (chunkWords v).take (o1 + 1) ++ (chunkWords v).drop (o2 + 1)) :
    allWords (chunks.set c v') =
      (allWords chunks).take (prefixLen chunks c + o1 + 1) ++
        (allWords chunks).drop (prefixLen chunks c + o2 + 1) := by
  rw [allWords_set_chunk hc, allWords_split_at hc, hcv']
  unfold prefixLen
  rw [List.take_append, List.take_append, List.drop_append, List.drop_append]
  have hle1 : (allWords (chunks.take c)).length ≤ (allWords (chunks.take c)).length + o1 + 1 := by
    omega
  have hle2 : (allWords (chunks.take c)).length ≤ (allWords (chunks.take c)).length + o2 + 1 := by
    omega
  have hs1 : (allWords (chunks.take c)).length + o1 + 1 - (allWords (chunks.take c)).length =
      o1 + 1 := by omega
  have hs2 : (allWords (chunks.take c)).length + o2 + 1 - (allWords (chunks.take c)).length =
      o2 + 1 := by omega
  have hlen : (allWords (chunks.take c) ++ chunkWords v).length =
      (allWords (chunks.take c)).length + (chunkWords v).length := List.length_append
  have hz1 : (allWords (chunks.take c)).length + o1 + 1 -
      ((allWords (chunks.take c)).length + (chunkWords v).length) = 0 := by omega
  have hz2 : (allWords (chunks.take c)).length + o2 + 1 -
      ((allWords (chunks.take c)).length + (chunkWords v).length) = 0 := by omega
  rw [List.take_of_length_le hle1, List.drop_eq_nil_of_le hle2, hs1, hs2, hlen, hz1, hz2]
  simp [List.append_assoc]

/-! ## `push_word`, `insert_at_chunk`, `compact_empty_chunks`, `trim_to_cap` -/

theorem push_word_spec (cb : client_blocks.ClientBlocksCore) (word : Std.U128)
    (hchunks_lt : cb.chunks.val.length < Std.Usize.max) :
    client_blocks.ClientBlocksCore.push_word cb word ⦃ cb' =>
      allWords cb'.chunks.val = allWords cb.chunks.val ++ [word] ∧
      cb'.end_clock = cb.end_clock ⦄ := by
  unfold client_blocks.ClientBlocksCore.push_word
  simp only [client_blocks.CHUNK_CAP]
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  by_cases hn0 : alloc.vec.Vec.len cb.chunks = 0#usize
  · simp only [hn0, ↓reduceIte]
    have hnil : cb.chunks.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    have h0 : (alloc.vec.Vec.new Std.U128).val.length < Std.Usize.max := by simp; omega
    step as ⟨chunk, hchunk⟩
    have hc0 : cb.chunks.val.length < Std.Usize.max := by rw [hnil]; simp; omega
    step as ⟨v, hv⟩
    rw [hv, hnil, allWords_nil]
    simp [allWords, chunkWords, hchunk]
  · simp only [hn0, ↓reduceIte]
    have hnpos : 0 < cb.chunks.val.length := by scalar_tac
    step as ⟨last, hlast⟩
    have hlastv : last.val = cb.chunks.val.length - 1 := by scalar_tac
    have hlastlt : last.val < cb.chunks.val.length := by omega
    step as ⟨v1, hv1⟩
    have hgv1 : cb.chunks.val[last.val]? = some v1 := get?_at hlastlt hv1
    by_cases hlt : alloc.vec.Vec.len v1 < 256#usize
    · simp only [hlt, ↓reduceIte]
      have hv1lt : v1.val.length < 256 := by scalar_tac
      step as ⟨v2, back, hv2, hback⟩
      have hv2eq : v2 = v1 := by
        have := get?_at hlastlt hv2
        rw [hgv1] at this; exact Option.some.inj this.symm
      have hv2len : v2.val.length < Std.Usize.max := by rw [hv2eq]; omega
      step as ⟨v3, hv3⟩
      have hbackv : (back v3).val = cb.chunks.val.set last.val v3 := by
        rw [hback]; simp
      rw [hbackv, allWords_set_chunk hgv1, allWords_split_at hgv1]
      have hdrop : cb.chunks.val.drop (last.val + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [hdrop, allWords_nil, List.append_nil, List.append_nil]
      have hcw : chunkWords v3 = chunkWords v1 ++ [word] := by
        unfold chunkWords
        rw [hv3, hv2eq, List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega),
            List.take_of_length_le (by omega)]
      rw [hcw, List.append_assoc]
    · simp only [hlt, ↓reduceIte]
      have hcap0 : (alloc.vec.Vec.with_capacity Std.U128 256#usize).val.length < Std.Usize.max := by
        simp [alloc.vec.Vec.with_capacity]; omega
      step as ⟨chunk1, hchunk1⟩
      have hclen : cb.chunks.val.length < Std.Usize.max := hchunks_lt
      step as ⟨v, hv⟩
      rw [hv, allWords_append]
      congr 1
      simp [allWords, chunkWords, hchunk1, alloc.vec.Vec.with_capacity]

theorem extend_u128_spec (v : alloc.vec.Vec Std.U128) (sl : Slice Std.U128)
    (h : v.val.length + sl.val.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU128 v sl ⦃ r => r.val = v.val ++ sl.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have h' : v.length + sl.length ≤ Std.Usize.max := h
  simp only [h', ↓reduceDIte]
  have hc := @List.clone_spec _ core.clone.CloneU128.clone sl.val (by intros; rfl)
  apply spec_bind hc
  intro l hl
  simp [hl.1]

theorem insert_at_chunk_spec (cb : client_blocks.ClientBlocksCore)
    (chunk ins : Std.Usize) (word : Std.U128) (v : alloc.vec.Vec Std.U128)
    (hc : cb.chunks.val[chunk.val]? = some v)
    (hins : ins.val ≤ (chunkWords v).length)
    (hchunks_lt : cb.chunks.val.length < Std.Usize.max) :
    client_blocks.ClientBlocksCore.insert_at_chunk cb chunk ins word ⦃ cb' =>
      allWords cb'.chunks.val = insAt (allWords cb.chunks.val) (prefixLen cb.chunks.val chunk.val + ins.val) word ∧
      cb'.end_clock = cb.end_clock ⦄ := by
  unfold client_blocks.ClientBlocksCore.insert_at_chunk
  simp only [client_blocks.CHUNK_CAP]
  have hclt : chunk.val < cb.chunks.val.length := get?_lt hc
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  step as ⟨v0, hv0⟩
  have hv0eq : v0 = v := by
    have := get?_at hclt hv0
    rw [hc] at this; exact Option.some.inj this.symm
  by_cases hlt : alloc.vec.Vec.len v0 < 256#usize
  · simp only [hlt, ↓reduceIte]
    have hvlt : v.val.length < 256 := by rw [← hv0eq]; scalar_tac
    have hcw_eq : chunkWords v = v.val := List.take_of_length_le (by omega)
    step as ⟨v1, back, hv1, hback⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1
      rw [hc] at this; exact Option.some.inj this.symm
    step with insert_word_in_chunk_spec v1 ins word (by rw [hv1eq]; omega)
      (by rw [hv1eq, ← hcw_eq]; exact hins) as ⟨v2, hv2⟩
    have hbackv : (back v2).val = cb.chunks.val.set chunk.val v2 := by rw [hback]; simp
    rw [hbackv]
    apply allWords_ins_in_chunk hc hins
    rw [hcw_eq]; unfold chunkWords
    rw [hv2, hv1eq, List.take_of_length_le (by rw [length_insAt]; omega)]
  · simp only [hlt, ↓reduceIte]
    have hvge : 256 ≤ v.val.length := by rw [← hv0eq]; scalar_tac
    step as ⟨clen, hclen⟩
    have hclv : clen.val = 256 := by
      have : clen.val = min v.val.length 256 := by simpa [hv0eq] using hclen
      omega
    have hcwlen : (chunkWords v).length = 256 := by rw [length_chunkWords]; omega
    step as ⟨mid, hmid⟩
    have hmidv : mid.val = 128 := by scalar_tac
    step as ⟨s1, hs1⟩
    have hs1v : s1.val = v.val.slice 128 256 := by rw [← hv0eq, ← hmidv, ← hclv]; simpa using hs1
    have hs1len : s1.val.length = 128 := by rw [hs1v, List.slice_length]; omega
    have hrlen : (alloc.vec.Vec.with_capacity Std.U128 256#usize).val.length + s1.val.length ≤ Std.Usize.max := by
      simp [alloc.vec.Vec.with_capacity, hs1len]; omega
    step with extend_u128_spec _ s1 hrlen as ⟨right1, hright1⟩
    have hr1v : right1.val = v.val.slice 128 256 := by
      rw [hright1, hs1v]; simp [alloc.vec.Vec.with_capacity]
    have hr1len : right1.val.length = 128 := by rw [hr1v, List.slice_length]; omega
    step as ⟨v1, back, hv1, hback⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hc] at this; exact Option.some.inj this.symm
    step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v1 mid 0#u128 rfl as ⟨v2, hv2⟩
    have hv2v : v2.val = v.val.take 128 := by
      rw [hv2, hv1eq, hmidv, resize_take _ _ _ (by omega)]
    have hv2len : v2.val.length = 128 := by rw [hv2v, List.length_take]; omega
    have hsplit_eq : ∀ (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U128)) (right2 left2 : alloc.vec.Vec Std.U128),
        v3.val = cb.chunks.val.set chunk.val left2 →
        chunkWords left2 ++ chunkWords right2 = insAt (chunkWords v) ins.val word →
        (do
          let next_c ← chunk + 1#usize
          let i3 := alloc.vec.Vec.len v3
          if next_c < i3
          then
            let v4 ← alloc.vec.Vec.insert v3 next_c right2
            ok { cb with chunks := v4 }
          else
            let v4 ← alloc.vec.Vec.push v3 right2
            ok { cb with chunks := v4 }) ⦃ cb' =>
          allWords cb'.chunks.val =
            insAt (allWords cb.chunks.val) (prefixLen cb.chunks.val chunk.val + ins.val) word ∧
          cb'.end_clock = cb.end_clock ⦄ := by
      intro v3 right2 left2 hv3 hconcat
      have hv3len : v3.val.length = cb.chunks.val.length := by rw [hv3, List.length_set]
      step as ⟨next_c, hnc⟩
      have hncv : next_c.val = chunk.val + 1 := hnc
      have htarget : cb.chunks.val.take chunk.val ++ [left2, right2] ++ cb.chunks.val.drop (chunk.val + 1) =
          insAt v3.val (chunk.val + 1) right2 := by
        rw [hv3]
        apply ext_get?
        intro k
        rw [get?_insAt _ _ _ (by rw [List.length_set]; omega), get?_set]
        by_cases hk1 : k < chunk.val
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), List.append_assoc,
              get?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt hk1]
        · by_cases hk2 : k = chunk.val
          · rw [ite_eq_left (by omega), ite_eq_left ⟨hk2, hclt⟩, hk2, List.append_assoc]
            have htlen : (cb.chunks.val.take chunk.val).length = chunk.val := by
              rw [List.length_take]; omega
            rw [List.getElem?_append_right (by omega), htlen, Nat.sub_self]
            rfl
          · by_cases hk3 : k = chunk.val + 1
            · rw [ite_eq_right (by omega), ite_eq_left hk3, hk3, List.append_assoc]
              have htlen : (cb.chunks.val.take chunk.val).length = chunk.val := by
                rw [List.length_take]; omega
              rw [List.getElem?_append_right (by omega), htlen]
              have : chunk.val + 1 - chunk.val = 1 := by omega
              rw [this]; rfl
            · rw [ite_eq_right (by omega), ite_eq_right hk3, get?_set, ite_eq_right (by omega)]
              rw [List.append_assoc]
              have htlen : (cb.chunks.val.take chunk.val).length = chunk.val := by
                rw [List.length_take]; omega
              rw [List.getElem?_append_right (by omega), htlen]
              have : k - chunk.val = (k - (chunk.val + 2)) + 2 := by omega
              simp only [List.cons_append, List.nil_append]
              rw [this, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_drop]
              exact congrArg (cb.chunks.val[·]?) (by omega)
      by_cases hnclt : next_c < alloc.vec.Vec.len v3
      · simp only [hnclt, ↓reduceIte]
        have hlt3 : next_c.val < v3.val.length := by
          have : next_c.val < (alloc.vec.Vec.len v3).val := hnclt
          simpa using this
        step as ⟨v4, hv4⟩
        have hv4eq : v4.val = insAt v3.val (chunk.val + 1) right2 := by
          rw [hv4, hncv, insertIdx_eq_insAt _ _ _ (by omega)]
        rw [hv4eq, ← htarget]
        exact allWords_split_chunk hc hins hconcat
      · simp only [hnclt, ↓reduceIte]
        have hnceq : next_c.val = v3.val.length := by
          have hge3 : ¬(next_c.val < (alloc.vec.Vec.len v3).val) := hnclt
          have hlen3 : (alloc.vec.Vec.len v3).val = v3.val.length := by simp
          omega
        step as ⟨v4, hv4⟩
        have hv4eq : v4.val = insAt v3.val (chunk.val + 1) right2 := by
          rw [hv4, ← hncv, hnceq, insAt_length]
        rw [hv4eq, ← htarget]
        exact allWords_split_chunk hc hins hconcat
    by_cases hle : ins <= mid
    · simp only [hle, ↓reduceIte]
      have hinsm : ins.val ≤ 128 := by
        have : ins.val ≤ mid.val := hle
        omega
      let v4 := back v2
      have hv4v : v4.val = cb.chunks.val.set chunk.val v2 := by dsimp only [v4]; rw [hback]; simp
      have hv4len : v4.val.length = cb.chunks.val.length := by rw [hv4v, List.length_set]
      step as ⟨p5, hp5_1, hp5_2⟩
      obtain ⟨v5, back1⟩ := p5
      dsimp only at hp5_1 hp5_2
      have hv5eq : v5 = v2 := by
        have := get?_at (by omega : chunk.val < v4.val.length) hp5_1
        rw [hv4v, get?_set, ite_eq_left ⟨rfl, hclt⟩] at this
        exact Option.some.inj this.symm
      step with insert_word_in_chunk_spec v5 ins word (by rw [hv5eq]; omega)
        (by rw [hv5eq]; omega) as ⟨v6, hv6⟩
      let v7 := back1 v6
      have hv7v : v7.val = cb.chunks.val.set chunk.val v6 := by
        have hb : v7.val = v4.val.set chunk.val v6 := by dsimp only [v7, v4]; rw [hp5_2]; simp
        rw [hb, hv4v, List.set_set]
      apply hsplit_eq v7 right1 v6 hv7v
      unfold chunkWords
      have ht1 : (insAt (v.val.take 128) ins.val word).take 256 = insAt (v.val.take 128) ins.val word :=
        List.take_of_length_le (by rw [length_insAt, List.length_take]; omega)
      have ht2 : (v.val.slice 128 256).take 256 = v.val.slice 128 256 :=
        List.take_of_length_le (by rw [List.slice_length]; omega)
      rw [hv6, hv5eq, hv2v, hr1v, ht1, ht2]
      apply ext_get?
      intro p
      rw [get?_insAt _ _ _ (by rw [List.length_take]; omega)]
      by_cases hp : p < 129
      · rw [get?_append_left (by rw [length_insAt, List.length_take]; omega),
            get?_insAt _ _ _ (by rw [List.length_take]; omega)]
        by_cases h1 : p < ins.val
        · rw [ite_eq_left h1, ite_eq_left h1, List.getElem?_take_of_lt (by omega),
              List.getElem?_take_of_lt (by omega)]
        · by_cases h2 : p = ins.val
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
                List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
      · have hlenl : (insAt (v.val.take 128) ins.val word).length = 129 := by
          rw [length_insAt, List.length_take]; omega
        rw [List.getElem?_append_right (by omega), hlenl,
            ite_eq_right (by omega), ite_eq_right (by omega),
            get?_slice v.val 128 256 (p - 129) (by omega)]
        by_cases hp2 : p < 257
        · rw [ite_eq_left (by omega), List.getElem?_take_of_lt (by omega)]
          exact congrArg (v.val[·]?) (by omega)
        · rw [ite_eq_right (by omega), get?_take_ge _ (by omega)]
    · simp only [hle, ↓reduceIte]
      have hinsgt : 128 < ins.val := by
        have : ¬(ins.val ≤ mid.val) := hle
        omega
      step as ⟨off_r, hoff_r⟩
      have hoffrv : off_r.val = ins.val - 128 := by omega
      step with insert_word_in_chunk_spec right1 off_r word (by omega) (by omega) as ⟨right3, hr3⟩
      let v4 := back v2
      have hv4v : v4.val = cb.chunks.val.set chunk.val v2 := by dsimp only [v4]; rw [hback]; simp
      apply hsplit_eq v4 right3 v2 hv4v
      unfold chunkWords
      have ht1 : (v.val.take 128).take 256 = v.val.take 128 :=
        List.take_of_length_le (by rw [List.length_take]; omega)
      have ht2 : (insAt (v.val.slice 128 256) off_r.val word).take 256 =
          insAt (v.val.slice 128 256) off_r.val word :=
        List.take_of_length_le (by rw [length_insAt, List.slice_length]; omega)
      rw [hv2v, hr3, hr1v, ht1, ht2]
      apply ext_get?
      intro p
      rw [get?_insAt _ _ _ (by rw [List.length_take]; omega)]
      by_cases hp : p < 128
      · rw [get?_append_left (by rw [List.length_take]; omega),
            ite_eq_left (by omega), List.getElem?_take_of_lt (by omega),
            List.getElem?_take_of_lt (by omega)]
      · have hlenl : (v.val.take 128).length = 128 := by rw [List.length_take]; omega
        rw [List.getElem?_append_right (by omega), hlenl,
            get?_insAt _ _ _ (by rw [List.slice_length]; omega)]
        by_cases h1 : p < ins.val
        · rw [ite_eq_left (by omega), ite_eq_left h1,
              get?_slice v.val 128 256 (p - 128) (by omega), ite_eq_left (by omega),
              List.getElem?_take_of_lt (by omega)]
          exact congrArg (v.val[·]?) (by omega)
        · by_cases h2 : p = ins.val
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2,
                get?_slice v.val 128 256 (p - 128 - 1) (by omega)]
            by_cases hp2 : p < 257
            · rw [ite_eq_left (by omega), List.getElem?_take_of_lt (by omega)]
              exact congrArg (v.val[·]?) (by omega)
            · rw [ite_eq_right (by omega), get?_take_ge _ (by omega)]

theorem compact_empty_chunks_loop0_spec (chunks : alloc.vec.Vec (alloc.vec.Vec Std.U128))
    (n kept i : Std.Usize) (hn : n.val = chunks.val.length)
    (hinv : i.val ≤ n.val ∧ kept.val ≤ i.val ∧
      kept.val ≤ prefixLen chunks.val i.val) :
    client_blocks.ClientBlocksCore.compact_empty_chunks_loop0 chunks n kept i ⦃ r =>
      r.val ≤ chunks.val.length ∧ r.val ≤ (allWords chunks.val).length ⦄ := by
  unfold client_blocks.ClientBlocksCore.compact_empty_chunks_loop0
  refine loop.spec_decr_nat
    (fun ((_, k) : Std.Usize × Std.Usize) => n.val - k.val)
    (fun ((kp, k) : Std.Usize × Std.Usize) =>
      k.val ≤ n.val ∧ kp.val ≤ k.val ∧ kp.val ≤ prefixLen chunks.val k.val)
    (fun (r : Std.Usize) => r.val ≤ chunks.val.length ∧ r.val ≤ (allWords chunks.val).length)
    _ (kept, i) ?_ hinv
  intro ⟨kp, k⟩ ⟨hkn, hkpk, hkplen⟩
  unfold client_blocks.ClientBlocksCore.compact_empty_chunks_loop0.body
  simp only
  by_cases hlt : k < n
  · simp only [hlt, ↓reduceIte]
    have hkl : k.val < chunks.val.length := by scalar_tac
    step as ⟨v1, hv1⟩
    have hgv1 : chunks.val[k.val]? = some v1 := get?_at hkl hv1
    step as ⟨el, hel⟩
    have helv : el.val = (chunkWords v1).length := by rw [length_chunkWords]; simpa using hel
    by_cases hpos : el > 0#usize
    · simp only [hpos, ↓reduceIte]
      have hkp_lt : kp.val < Std.Usize.max := by
        have := chunks.property; omega
      step as ⟨kp1, hkp1⟩
      step as ⟨k1, hk1⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hk1v, prefixLen_succ hgv1]
      scalar_tac
    · simp only [hpos, ↓reduceIte]
      step as ⟨k1, hk1⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hk1v, prefixLen_succ hgv1]
      omega
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = chunks.val.length := by scalar_tac
    rw [hke, prefixLen_all chunks.val (Nat.le_refl _)] at hkplen
    exact ⟨by omega, hkplen⟩

theorem compact_empty_chunks_loop1_spec (v0 : List (alloc.vec.Vec Std.U128))
    (v out : alloc.vec.Vec (alloc.vec.Vec Std.U128)) (n j : Std.Usize)
    (hn : n.val = v0.length)
    (hinv : v.val.length = v0.length ∧ j.val ≤ n.val ∧ out.val.length ≤ j.val ∧
      out.val.length ≤ (allWords out.val).length ∧
      (∀ k, j.val ≤ k → k < v0.length → v.val[k]? = v0[k]?) ∧
      allWords out.val = allWords (v0.take j.val)) :
    client_blocks.ClientBlocksCore.compact_empty_chunks_loop1 v n out j ⦃ r =>
      allWords r.val = allWords v0 ∧ r.val.length ≤ (allWords v0).length ⦄ := by
  unfold client_blocks.ClientBlocksCore.compact_empty_chunks_loop1
  refine loop.spec_decr_nat
    (fun ((_, _, k) : alloc.vec.Vec (alloc.vec.Vec Std.U128) × alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.Usize) =>
      n.val - k.val)
    (fun ((w, o, k) : alloc.vec.Vec (alloc.vec.Vec Std.U128) × alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.Usize) =>
      w.val.length = v0.length ∧ k.val ≤ n.val ∧ o.val.length ≤ k.val ∧
      o.val.length ≤ (allWords o.val).length ∧
      (∀ m, k.val ≤ m → m < v0.length → w.val[m]? = v0[m]?) ∧
      allWords o.val = allWords (v0.take k.val))
    (fun (r : alloc.vec.Vec (alloc.vec.Vec Std.U128)) =>
      allWords r.val = allWords v0 ∧ r.val.length ≤ (allWords v0).length)
    _ (v, out, j) ?_ hinv
  intro ⟨w, o, k⟩ ⟨hwl, hkn, hol, holw, hsame, haw⟩
  unfold client_blocks.ClientBlocksCore.compact_empty_chunks_loop1.body
  simp only
  by_cases hlt : k < n
  · simp only [hlt, ↓reduceIte]
    have hkl : k.val < v0.length := by scalar_tac
    have hkw : k.val < w.val.length := by omega
    step as ⟨v1, hv1⟩
    have hgv1 : w.val[k.val]? = some v1 := get?_at hkw hv1
    have hgv0 : v0[k.val]? = some v1 := by rw [← hsame k.val (Nat.le_refl _) hkl, hgv1]
    step as ⟨el, hel⟩
    have helv : el.val = (chunkWords v1).length := by rw [length_chunkWords]; simpa using hel
    by_cases hpos : el > 0#usize
    · simp only [hpos, ↓reduceIte]
      step as ⟨p3, hp3_1, hp3_2⟩
      obtain ⟨v3, back⟩ := p3
      dsimp only at hp3_1 hp3_2
      have hv3eq : v3 = v1 := by
        have := get?_at hkw hp3_1; rw [hgv1] at this; exact Option.some.inj this.symm
      have holt : o.val.length < Std.Usize.max := by
        have := w.property; omega
      step as ⟨o2, ho2⟩
      step as ⟨k1, hk1⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      have hbw : (back (alloc.vec.Vec.new Std.U128)).val =
          w.val.set k.val (alloc.vec.Vec.new Std.U128) := by
        rw [hp3_2]; simp
      refine ⟨by rw [hbw, List.length_set]; exact hwl, by omega,
        by rw [ho2, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, by omega⟩
      · rw [ho2, List.length_append, List.length_singleton, allWords_append, List.length_append, hv3eq]
        simp only [allWords, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        unfold allWords at holw
        have hcw_pos : 0 < (chunkWords v1).length := by scalar_tac
        omega
      · intro m hm1 hm2
        rw [hbw, get?_set, ite_eq_right (by omega)]
        exact hsame m (by omega) hm2
      · rw [ho2, hv3eq, allWords_append, haw, hk1v, take_succ_get hgv0, allWords_append]
    · simp only [hpos, ↓reduceIte]
      have hz : (chunkWords v1).length = 0 := by scalar_tac
      have hcw0 : chunkWords v1 = [] := List.eq_nil_of_length_eq_zero hz
      step as ⟨k1, hk1⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      refine ⟨hwl, by omega, by omega, holw, fun m hm1 hm2 => hsame m (by omega) hm2, ?_, by omega⟩
      rw [haw, hk1v, take_succ_get hgv0, allWords_append]
      simp [allWords, hcw0]
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = v0.length := by scalar_tac
    rw [hke, List.take_length] at haw
    exact ⟨haw, by rw [← haw]; exact holw⟩

@[step]
theorem compact_empty_chunks_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.compact_empty_chunks cb ⦃ cb' =>
      allWords cb'.chunks.val = allWords cb.chunks.val ∧
      cb'.chunks.val.length ≤ (allWords cb.chunks.val).length ∧
      cb'.end_clock = cb.end_clock ⦄ := by
  unfold client_blocks.ClientBlocksCore.compact_empty_chunks
  step with compact_empty_chunks_loop0_spec cb.chunks (alloc.vec.Vec.len cb.chunks) 0#usize 0#usize
    (by simp) ⟨by scalar_tac, by scalar_tac, by simp [prefixLen_zero]⟩ as ⟨kept, hkept, hkeptw⟩
  by_cases heq : kept = alloc.vec.Vec.len cb.chunks
  · simp only [heq, ↓reduceIte, spec_ok]
    have hkl : cb.chunks.val.length = kept.val := by scalar_tac
    exact ⟨trivial, by omega, trivial⟩
  · simp only [heq, ↓reduceIte]
    step with compact_empty_chunks_loop1_spec cb.chunks.val cb.chunks
      (alloc.vec.Vec.with_capacity _ kept) (alloc.vec.Vec.len cb.chunks) 0#usize (by simp)
      ⟨rfl, by scalar_tac, by simp [alloc.vec.Vec.with_capacity],
       by simp [alloc.vec.Vec.with_capacity, allWords], fun _ _ _ => rfl,
       by simp [alloc.vec.Vec.with_capacity, allWords]⟩ as ⟨out1, hout1, hout1l⟩
    exact ⟨hout1, hout1l⟩

theorem cap_chunk_loop_spec (cb : client_blocks.ClientBlocksCore) (total c : Std.Usize)
    (hinv : c.val ≤ cb.chunks.val.length ∧ total.val = prefixLen cb.chunks.val c.val ∧
      total.val < 4294967295) :
    client_blocks.ClientBlocksCore.cap_chunk_loop cb total c ⦃ o =>
      (o = none ∧ (allWords cb.chunks.val).length < 4294967295) ∨
      (∃ cap_c cap_base v, o = some (cap_c, cap_base) ∧
        cb.chunks.val[cap_c.val]? = some v ∧
        cap_base.val = prefixLen cb.chunks.val cap_c.val ∧
        cap_base.val < 4294967295 ∧
        4294967295 ≤ cap_base.val + (chunkWords v).length) ⦄ := by
  unfold client_blocks.ClientBlocksCore.cap_chunk_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Std.Usize × Std.Usize) => cb.chunks.val.length - k.val)
    (fun ((t, k) : Std.Usize × Std.Usize) =>
      k.val ≤ cb.chunks.val.length ∧ t.val = prefixLen cb.chunks.val k.val ∧ t.val < 4294967295)
    (fun (o : Option (Std.Usize × Std.Usize)) =>
      (o = none ∧ (allWords cb.chunks.val).length < 4294967295) ∨
      (∃ cap_c cap_base v, o = some (cap_c, cap_base) ∧
        cb.chunks.val[cap_c.val]? = some v ∧
        cap_base.val = prefixLen cb.chunks.val cap_c.val ∧
        cap_base.val < 4294967295 ∧
        4294967295 ≤ cap_base.val + (chunkWords v).length))
    _ (total, c) ?_ hinv
  intro ⟨t, k⟩ ⟨hkl, ht, htlt⟩
  unfold client_blocks.ClientBlocksCore.cap_chunk_loop.body
  simp only [client_blocks.MAX_BLOCKS]
  by_cases hlt : k < alloc.vec.Vec.len cb.chunks
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < cb.chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : cb.chunks.val[k.val]? = some v := get?_at hkv hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    step as ⟨rem, hrem⟩
    by_cases hge : rem <= clen
    · simp only [hge, ↓reduceIte, spec_ok]
      right
      exact ⟨k, t, v, rfl, hgv, ht, htlt, by scalar_tac⟩
    · simp only [hge, ↓reduceIte]
      have hsumlt : t.val + clen.val < 4294967295 := by scalar_tac
      have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      rw [hk1v, prefixLen_succ hgv, ← ht, ← hclv]
      scalar_tac
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = cb.chunks.val.length := by scalar_tac
    left
    refine ⟨trivial, ?_⟩
    rw [← prefixLen_all cb.chunks.val (Nat.le_refl _), ← hke, ← ht]
    exact htlt

@[step]
theorem cap_chunk_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.cap_chunk cb ⦃ o =>
      (o = none ∧ (allWords cb.chunks.val).length < 4294967295) ∨
      (∃ cap_c cap_base v, o = some (cap_c, cap_base) ∧
        cb.chunks.val[cap_c.val]? = some v ∧
        cap_base.val = prefixLen cb.chunks.val cap_c.val ∧
        cap_base.val < 4294967295 ∧
        4294967295 ≤ cap_base.val + (chunkWords v).length) ⦄ := by
  unfold client_blocks.ClientBlocksCore.cap_chunk
  exact cap_chunk_loop_spec cb 0#usize 0#usize
    ⟨by scalar_tac, by simp [prefixLen_zero], by scalar_tac⟩

theorem clear_chunks_loop_spec (v0 : List (alloc.vec.Vec Std.U128))
    (v : alloc.vec.Vec (alloc.vec.Vec Std.U128)) (c2 mid : Std.Usize)
    (hc2 : c2.val ≤ v0.length)
    (hinv : v.val.length = v0.length ∧ mid.val ≤ c2.val ∧
      (∀ k, k < mid.val → v.val[k]? = v0[k]?) ∧
      (∀ k, mid.val ≤ k → k < v0.length → v.val[k]? = v0[k]?)) :
    client_blocks.ClientBlocksCore.merge_cross_chunks_loop v c2 mid ⦃ r =>
      r.val.length = v0.length ∧
      (∀ k, k < mid.val → r.val[k]? = v0[k]?) ∧
      (∀ k, mid.val ≤ k → k < c2.val → ∀ w, r.val[k]? = some w → (chunkWords w).length = 0) ∧
      (∀ k, c2.val ≤ k → k < v0.length → r.val[k]? = v0[k]?) ⦄ := by
  unfold client_blocks.ClientBlocksCore.merge_cross_chunks_loop
  let m0 := mid.val
  refine loop.spec_decr_nat
    (fun ((_, k) : alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.Usize) => c2.val - k.val)
    (fun ((w, k) : alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.Usize) =>
      w.val.length = v0.length ∧ m0 ≤ k.val ∧ k.val ≤ c2.val ∧
      (∀ j, j < m0 → w.val[j]? = v0[j]?) ∧
      (∀ j, m0 ≤ j → j < k.val → ∀ u, w.val[j]? = some u → (chunkWords u).length = 0) ∧
      (∀ j, k.val ≤ j → j < v0.length → w.val[j]? = v0[j]?))
    (fun (r : alloc.vec.Vec (alloc.vec.Vec Std.U128)) =>
      r.val.length = v0.length ∧
      (∀ j, j < m0 → r.val[j]? = v0[j]?) ∧
      (∀ j, m0 ≤ j → j < c2.val → ∀ u, r.val[j]? = some u → (chunkWords u).length = 0) ∧
      (∀ j, c2.val ≤ j → j < v0.length → r.val[j]? = v0[j]?))
    _ (v, mid) ?_ ⟨hinv.1, Nat.le_refl _, hinv.2.1, hinv.2.2.1, fun _ h1 h2 => by omega, hinv.2.2.2⟩
  intro ⟨w, k⟩ ⟨hwl, hmk, hkc2, hlo, hmid, hhi⟩
  unfold client_blocks.ClientBlocksCore.merge_cross_chunks_loop.body
  simp only
  by_cases hlt : k < c2
  · simp only [hlt, ↓reduceIte]
    have hkl : k.val < w.val.length := by scalar_tac
    step as ⟨v1, back, hv1, hback⟩
    step as ⟨k1, hk1⟩
    have hbw : (back (alloc.vec.Vec.new Std.U128)).val =
        w.val.set k.val (alloc.vec.Vec.new Std.U128) := by rw [hback]; simp
    refine ⟨by rw [hbw, List.length_set]; exact hwl, by scalar_tac, by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
    · intro j hj; rw [hbw, get?_set, ite_eq_right (by omega)]; exact hlo j hj
    · intro j hj1 hj2 u hu
      rw [hbw, get?_set] at hu
      by_cases ej : j = k.val
      · rw [ite_eq_left ⟨ej, hkl⟩] at hu; cases hu; simp [chunkWords]
      · rw [ite_eq_right (fun h => ej h.1)] at hu
        exact hmid j hj1 (by scalar_tac) u hu
    · intro j hj1 hj2
      rw [hbw, get?_set, ite_eq_right (by scalar_tac)]
      exact hhi j (by scalar_tac) hj2
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = c2.val := by scalar_tac
    exact ⟨hwl, hlo, fun j hj1 hj2 => hmid j hj1 (by omega), fun j hj1 hj2 => hhi j (by omega) hj2⟩

theorem trim_to_cap_loop_spec (v0 : List (alloc.vec.Vec Std.U128))
    (v : alloc.vec.Vec (alloc.vec.Vec Std.U128)) (i : Std.Usize)
    (hinv : v.val.length = v0.length ∧ i.val ≤ v0.length ∧
      (∀ k, k < i.val → v.val[k]? = v0[k]?) ∧
      (∀ k, i.val ≤ k → k < v0.length → v.val[k]? = v0[k]?)) :
    client_blocks.ClientBlocksCore.trim_to_cap_loop v i ⦃ r =>
      r.val.length = v0.length ∧
      (∀ k, k < i.val → r.val[k]? = v0[k]?) ∧
      (∀ k, i.val ≤ k → k < v0.length → ∀ w, r.val[k]? = some w → (chunkWords w).length = 0) ⦄ := by
  unfold client_blocks.ClientBlocksCore.trim_to_cap_loop
  let i0 := i.val
  refine loop.spec_decr_nat
    (fun ((_, k) : alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.Usize) => v0.length - k.val)
    (fun ((w, k) : alloc.vec.Vec (alloc.vec.Vec Std.U128) × Std.Usize) =>
      w.val.length = v0.length ∧ i0 ≤ k.val ∧ k.val ≤ v0.length ∧
      (∀ j, j < i0 → w.val[j]? = v0[j]?) ∧
      (∀ j, i0 ≤ j → j < k.val → ∀ u, w.val[j]? = some u → (chunkWords u).length = 0))
    (fun (r : alloc.vec.Vec (alloc.vec.Vec Std.U128)) =>
      r.val.length = v0.length ∧
      (∀ j, j < i0 → r.val[j]? = v0[j]?) ∧
      (∀ j, i0 ≤ j → j < v0.length → ∀ u, r.val[j]? = some u → (chunkWords u).length = 0))
    _ (v, i) ?_ ⟨hinv.1, Nat.le_refl _, hinv.2.1, hinv.2.2.1, fun _ h1 h2 => by omega⟩
  intro ⟨w, k⟩ ⟨hwl, hik, hkl, hlo, hclr⟩
  unfold client_blocks.ClientBlocksCore.trim_to_cap_loop.body
  simp only
  by_cases hlt : k < alloc.vec.Vec.len w
  · simp only [hlt, ↓reduceIte]
    have hkw : k.val < w.val.length := by scalar_tac
    step as ⟨_, back, _, hback⟩
    step as ⟨k1, hk1⟩
    have hbw : (back (alloc.vec.Vec.new Std.U128)).val =
        w.val.set k.val (alloc.vec.Vec.new Std.U128) := by rw [hback]; simp
    refine ⟨by rw [hbw, List.length_set]; exact hwl, by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
    · intro j hj; rw [hbw, get?_set, ite_eq_right (by omega)]; exact hlo j hj
    · intro j hj1 hj2 u hu
      rw [hbw, get?_set] at hu
      by_cases ej : j = k.val
      · rw [ite_eq_left ⟨ej, hkw⟩] at hu; cases hu; simp [chunkWords]
      · rw [ite_eq_right (fun h => ej h.1)] at hu
        exact hclr j hj1 (by scalar_tac) u hu
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = v0.length := by scalar_tac
    exact ⟨hwl, hlo, fun j hj1 hj2 => hclr j hj1 (by omega)⟩

@[step]
theorem trim_to_cap_spec (cb : client_blocks.ClientBlocksCore) :
    client_blocks.ClientBlocksCore.trim_to_cap cb ⦃ cb' =>
      allWords cb'.chunks.val = wordsOf cb ∧
      cb'.chunks.val.length = cb.chunks.val.length ∧
      cb'.end_clock = cb.end_clock ∧
      (∀ c o v, cb.chunks.val[c]? = some v → o < (chunkWords v).length →
        prefixLen cb.chunks.val c + o < 4294967295 →
        ∃ v', cb'.chunks.val[c]? = some v' ∧ o < (chunkWords v').length ∧
          prefixLen cb'.chunks.val c = prefixLen cb.chunks.val c ∧
          ∀ j, j ≤ o → v'.val[j]? = v.val[j]?) ⦄ := by
  unfold client_blocks.ClientBlocksCore.trim_to_cap
  simp only [client_blocks.MAX_BLOCKS]
  step as ⟨o, ho⟩
  rcases ho with ⟨rfl, hlt⟩ | ⟨cap_c, cap_base, cv, rfl, hcv, hbase, hblt, hge⟩
  · simp only [spec_ok]
    refine ⟨?_, trivial, trivial, fun c o v hgv ho _ => ⟨v, hgv, ho, trivial, fun _ _ => rfl⟩⟩
    unfold wordsOf
    exact (List.take_of_length_le (by omega)).symm
  · simp only []
    have hclt : cap_c.val < cb.chunks.val.length := get?_lt hcv
    step as ⟨keep, hkeep⟩
    have hkv : keep.val = 4294967295 - cap_base.val := by scalar_tac
    have hkle : keep.val ≤ (chunkWords cv).length := by omega
    have hkvlen : keep.val ≤ cv.val.length := by
      have := length_chunkWords cv; omega
    step as ⟨v1, back, hv1, hback⟩
    have hv1eq : v1 = cv := by
      have := get?_at hclt hv1; rw [hcv] at this; exact Option.some.inj this.symm
    step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v1 keep 0#u128 rfl as ⟨v2, hv2⟩
    have hv2v : v2.val = cv.val.take keep.val := by
      rw [hv2, hv1eq, resize_take _ _ _ hkvlen]
    have hcw2 : chunkWords v2 = (chunkWords cv).take keep.val := by
      unfold chunkWords
      rw [hv2v, List.take_take, List.take_take, Nat.min_comm]
    let v3 := back v2
    have hv3v : v3.val = cb.chunks.val.set cap_c.val v2 := by
      dsimp only [v3]; rw [hback]; simp
    have hv3len : v3.val.length = cb.chunks.val.length := by rw [hv3v, List.length_set]
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = cap_c.val + 1 := by scalar_tac
    step with trim_to_cap_loop_spec v3.val v3 i1
      ⟨rfl, by omega, fun _ _ => rfl, fun _ _ _ => rfl⟩ as ⟨v4, hv4len, hv4lo, hv4hi⟩
    have hv4len' : v4.val.length = cb.chunks.val.length := by
      rw [hv4len]; exact hv3len
    have htake4 : v4.val.take cap_c.val = cb.chunks.val.take cap_c.val := by
      apply ext_get?
      intro k
      by_cases hk : k < cap_c.val
      · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
            hv4lo k (by omega), hv3v, get?_set, ite_eq_right (by omega)]
      · rw [get?_take_ge _ (by omega), get?_take_ge _ (by omega)]
    have hcv4 : v4.val[cap_c.val]? = some v2 := by
      rw [hv4lo cap_c.val (by omega), hv3v, get?_set, ite_eq_left ⟨rfl, hclt⟩]
    have hdrop4 : allWords (v4.val.drop (cap_c.val + 1)) = [] := by
      apply allWords_of_empty_chunks
      intro k u hu
      rw [List.getElem?_drop] at hu
      have hlt' : cap_c.val + 1 + k < (back v2).val.length := by
        have := get?_lt hu; omega
      exact hv4hi (cap_c.val + 1 + k) (by omega) hlt' u hu
    have haw4 : allWords v4.val = wordsOf cb := by
      rw [allWords_split_at hcv4, htake4, hdrop4, List.append_nil, hcw2]
      unfold wordsOf
      rw [allWords_split_at hcv, List.take_append, List.take_append]
      have hlen1 : (allWords (cb.chunks.val.take cap_c.val)).length = cap_base.val := hbase.symm
      have hlen2 : (allWords (cb.chunks.val.take cap_c.val) ++ chunkWords cv).length =
          cap_base.val + (chunkWords cv).length := by rw [List.length_append, hlen1]
      rw [List.take_of_length_le (l := allWords (cb.chunks.val.take cap_c.val)) (by omega),
          hlen1, hlen2,
          show 4294967295 - (cap_base.val + (chunkWords cv).length) = 0 by omega,
          List.take_zero, List.append_nil, hkv]
    refine ⟨haw4, hv4len', ?_⟩
    intro c o v hgv ho hcap
    by_cases hcc : c < cap_c.val
    · refine ⟨v, ?_, ho, ?_, fun _ _ => rfl⟩
      · rw [hv4lo c (by omega), hv3v, get?_set, ite_eq_right (by omega)]; exact hgv
      · unfold prefixLen
        have ht : v4.val.take c = cb.chunks.val.take c := by
          have h1 : (v4.val.take cap_c.val).take c = v4.val.take c := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          have h2 : (cb.chunks.val.take cap_c.val).take c = cb.chunks.val.take c := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [← h1, htake4, h2]
        rw [ht]
    · by_cases heq : c = cap_c.val
      · subst heq
        rw [hcv] at hgv; cases hgv
        refine ⟨v2, hcv4, ?_, ?_, ?_⟩
        · rw [hcw2, List.length_take]; omega
        · unfold prefixLen; rw [htake4]
        · intro j hj
          rw [hv2v, List.getElem?_take_of_lt (by omega)]
      · exfalso
        have hsucc := prefixLen_succ hcv
        have hmono := prefixLen_mono cb.chunks.val (by omega : cap_c.val + 1 ≤ c)
        omega

end YoctoCore.Properties.Ring
