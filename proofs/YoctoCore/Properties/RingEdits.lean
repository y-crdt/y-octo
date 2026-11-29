/-
Positioning, boundary lookup, and in-place structural edits on the chunked
array of words (`y_octo_core::client_blocks`):
- `valid_pos`, `locate_index`, `block_end_at`
- `shift_boundary_inner`
- `merge_same_chunk`, `merge_cross_chunks`
-/
import Aeneas
import YoctoCore.Code.Types
import YoctoCore.Code.Funs
import YoctoCore.Properties.ListAux
import YoctoCore.Properties.Ring
import YoctoCore.Properties.RingMoves

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow
open YoctoCore.Code
open YoctoCore.Properties.ListAux
open YoctoCore.Properties.Ring

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace YoctoCore.Properties.Ring

/-! ## `valid_pos` and `locate_index` -/

theorem prefixLen_lt_max_of_fast {chunks : List (alloc.vec.Vec Std.U128)} {c o : Nat}
    (hc : c < 16777214) (ho : o < 256) :
    prefixLen chunks c + o < 4294967295 := by
  have h1 := prefixLen_le_mul chunks c
  omega

theorem allWords_lt_max_of_fast {chunks : List (alloc.vec.Vec Std.U128)}
    (h : chunks.length < 16777214) :
    (allWords chunks).length < 4294967295 := by
  rw [← prefixLen_all chunks (Nat.le_refl _)]
  have h1 := prefixLen_le_mul chunks chunks.length
  omega

@[step]
theorem valid_pos_spec (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize) :
    client_blocks.ClientBlocksCore.valid_pos cb chunk off ⦃ b =>
      b = true ↔ ∃ v, cb.chunks.val[chunk.val]? = some v ∧
        off.val < (chunkWords v).length ∧
        prefixLen cb.chunks.val chunk.val + off.val < 4294967295 ⦄ := by
  unfold client_blocks.ClientBlocksCore.valid_pos
  simp only [client_blocks.MAX_FAST_CHUNKS, client_blocks.MAX_BLOCKS]
  by_cases hc : chunk >= alloc.vec.Vec.len cb.chunks
  · simp only [hc, ↓reduceIte, spec_ok]
    have hge : cb.chunks.val.length ≤ chunk.val := by scalar_tac
    constructor
    · intro h; cases h
    · rintro ⟨v, hv, _, _⟩
      have := get?_lt hv
      omega
  · simp only [hc, ↓reduceIte]
    have hclt : chunk.val < cb.chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : cb.chunks.val[chunk.val]? = some v := get?_at hclt hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    by_cases ho : off >= clen
    · simp only [ho, ↓reduceIte, spec_ok]
      have hoge : (chunkWords v).length ≤ off.val := by scalar_tac
      constructor
      · intro h; cases h
      · rintro ⟨v', hv', holt, _⟩
        rw [hgv] at hv'; cases hv'
        omega
    · simp only [ho, ↓reduceIte]
      have holt : off.val < (chunkWords v).length := by scalar_tac
      have ho256 : off.val < 256 := Nat.lt_of_lt_of_le holt (length_chunkWords_le v)
      by_cases hfast : chunk < 16777214#usize
      · simp only [hfast, ↓reduceIte, spec_ok]
        constructor
        · intro _
          exact ⟨v, hgv, holt, prefixLen_lt_max_of_fast (by scalar_tac) ho256⟩
        · intro _; trivial
      · simp only [hfast, ↓reduceIte]
        step with sum_prefix_len_spec (alloc.vec.Vec.deref cb.chunks) chunk (by simp; omega)
          as ⟨base, hbase⟩
        have hbv : base.val = min (prefixLen cb.chunks.val chunk.val) 4294967295 := by
          simpa using hbase
        by_cases hblt : base < 4294967295#usize
        · simp only [hblt, ↓reduceIte]
          have hbltv : base.val < 4294967295 := by scalar_tac
          have hpeq : prefixLen cb.chunks.val chunk.val = base.val := by omega
          step as ⟨rem, hrem⟩
          have hrv : rem.val = 4294967295 - base.val := hrem
          simp only [decide_eq_true_eq]
          constructor
          · intro hlt
            have : off.val < rem.val := hlt
            exact ⟨v, hgv, holt, by omega⟩
          · rintro ⟨v', hv', _, hcap⟩
            rw [hgv] at hv'; cases hv'
            show off.val < rem.val
            omega
        · simp only [hblt, ↓reduceIte, spec_ok]
          have hbge : 4294967295 ≤ prefixLen cb.chunks.val chunk.val := by scalar_tac
          constructor
          · intro h; cases h
          · rintro ⟨_, _, _, hcap⟩
            omega

theorem locate_index_loop_spec (chunks : alloc.vec.Vec (alloc.vec.Vec Std.U128))
    (n rem c : Std.Usize) (index : Nat)
    (hn : n.val = chunks.val.length) (_hmax : index < 4294967295)
    (hinv : c.val ≤ n.val ∧ prefixLen chunks.val c.val + rem.val = index) :
    client_blocks.ClientBlocksCore.locate_index_loop chunks n rem c ⦃ o =>
      (o = none ∧ (allWords chunks.val).length ≤ index) ∨
      (∃ c' off v, o = some (c', off) ∧
        chunks.val[c'.val]? = some v ∧
        off.val < (chunkWords v).length ∧
        prefixLen chunks.val c'.val + off.val = index) ⦄ := by
  unfold client_blocks.ClientBlocksCore.locate_index_loop
  refine loop.spec_decr_nat
    (fun ((_, k) : Std.Usize × Std.Usize) => n.val - k.val)
    (fun ((r, k) : Std.Usize × Std.Usize) =>
      k.val ≤ n.val ∧ prefixLen chunks.val k.val + r.val = index)
    (fun (o : Option (Std.Usize × Std.Usize)) =>
      (o = none ∧ (allWords chunks.val).length ≤ index) ∨
      (∃ c' off v, o = some (c', off) ∧
        chunks.val[c'.val]? = some v ∧
        off.val < (chunkWords v).length ∧
        prefixLen chunks.val c'.val + off.val = index))
    _ (rem, c) ?_ hinv
  intro ⟨r, k⟩ ⟨hkn, hsum⟩
  unfold client_blocks.ClientBlocksCore.locate_index_loop.body
  simp only
  by_cases hlt : k < n
  · simp only [hlt, ↓reduceIte]
    have hkv : k.val < chunks.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have hgv : chunks.val[k.val]? = some v := get?_at hkv hv
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
    by_cases hrlt : r < clen
    · simp only [hrlt, ↓reduceIte, spec_ok]
      right
      exact ⟨k, r, v, rfl, hgv, by scalar_tac, hsum⟩
    · simp only [hrlt, ↓reduceIte]
      have hrge : clen.val ≤ r.val := by scalar_tac
      step as ⟨r1, hr1⟩
      step as ⟨k1, hk1⟩
      have hk1v : k1.val = k.val + 1 := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hk1v, prefixLen_succ hgv, ← hclv]
      scalar_tac
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hke : k.val = chunks.val.length := by scalar_tac
    left
    refine ⟨trivial, ?_⟩
    rw [← prefixLen_all chunks.val (Nat.le_refl _), ← hke]
    omega

@[step]
theorem locate_index_spec (cb : client_blocks.ClientBlocksCore) (index : Std.Usize) :
    client_blocks.ClientBlocksCore.locate_index cb index ⦃ o =>
      (o = none ∧ (blocksOf cb).length ≤ index.val) ∨
      (∃ c off v, o = some (c, off) ∧
        cb.chunks.val[c.val]? = some v ∧
        off.val < (chunkWords v).length ∧
        prefixLen cb.chunks.val c.val + off.val = index.val ∧
        index.val < 4294967295) ⦄ := by
  unfold client_blocks.ClientBlocksCore.locate_index
  simp only [client_blocks.MAX_BLOCKS]
  by_cases hge : index >= 4294967295#usize
  · simp only [hge, ↓reduceIte, spec_ok]
    left
    have := length_blocksOf_le cb
    exact ⟨trivial, by scalar_tac⟩
  · simp only [hge, ↓reduceIte]
    have hmax : index.val < 4294967295 := by scalar_tac
    by_cases hn1 : alloc.vec.Vec.len cb.chunks = 1#usize
    · simp only [hn1, ↓reduceIte]
      have hlen1 : cb.chunks.val.length = 1 := by scalar_tac
      step as ⟨v, hv⟩
      have hgv : cb.chunks.val[0]? = some v := by
        have h0 : (0#usize : Std.Usize).val < cb.chunks.val.length := by simp; omega
        have := get?_at h0 hv
        simpa using this
      step as ⟨clen, hclen⟩
      have hclv : clen.val = (chunkWords v).length := by rw [length_chunkWords]; simpa using hclen
      have hall1 : allWords cb.chunks.val = chunkWords v := by
        have hlist : cb.chunks.val = [v] := by
          cases h : cb.chunks.val with
          | nil => simp [h] at hlen1
          | cons a t =>
            rw [h] at hlen1 hgv
            have htl : t.length = 0 := by simp only [List.length_cons] at hlen1; omega
            have ht : t = [] := List.eq_nil_of_length_eq_zero htl
            simp [ht] at hgv ⊢
            exact hgv
        rw [hlist]; simp [allWords]
      by_cases hilt : index < clen
      · simp only [hilt, ↓reduceIte, spec_ok]
        right
        refine ⟨0#usize, index, v, rfl, by simpa using hgv, by scalar_tac, ?_, hmax⟩
        simp [prefixLen_zero]
      · simp only [hilt, ↓reduceIte, spec_ok]
        left
        refine ⟨trivial, ?_⟩
        rw [length_blocksOf, hall1]
        scalar_tac
    · simp only [hn1, ↓reduceIte]
      refine spec_mono
        (locate_index_loop_spec cb.chunks (alloc.vec.Vec.len cb.chunks) index 0#usize index.val
          (by simp) hmax ⟨by scalar_tac, by simp [prefixLen_zero]⟩) ?_
      intro o ho
      rcases ho with ⟨rfl, hge'⟩ | ⟨c, off, v, rfl, hgv, holt, hsum⟩
      · left
        refine ⟨rfl, ?_⟩
        rw [length_blocksOf]
        omega
      · right
        exact ⟨c, off, v, rfl, hgv, holt, hsum, hmax⟩

/-! ## Successor word and `block_end_at` -/

theorem next_block_in_chunk {cb : client_blocks.ClientBlocksCore} {c off : Nat}
    {v : alloc.vec.Vec Std.U128} {w : Std.U128}
    (hc : cb.chunks.val[c]? = some v) (hoff : off + 1 < (chunkWords v).length)
    (hcap : prefixLen cb.chunks.val c + off + 1 < 4294967295)
    (hw : v.val[off + 1]? = some w) :
    (blocksOf cb)[prefixLen cb.chunks.val c + off + 1]? = some (blockOf w) := by
  have e : prefixLen cb.chunks.val c + off + 1 = prefixLen cb.chunks.val c + (off + 1) := by omega
  rw [e]
  exact get?_blocksOf_at hc hoff (by omega) hw

theorem next_block_cross_chunk {cb : client_blocks.ClientBlocksCore} {c nc off : Nat}
    {v vnc : alloc.vec.Vec Std.U128} {w : Std.U128}
    (hc : cb.chunks.val[c]? = some v) (hoff : off + 1 = (chunkWords v).length)
    (hcap : prefixLen cb.chunks.val c + off + 1 < 4294967295)
    (hlt : c + 1 ≤ nc) (hnc : cb.chunks.val[nc]? = some vnc)
    (hpos : 0 < (chunkWords vnc).length)
    (hemp : ∀ k, c + 1 ≤ k → k < nc → ∀ u, cb.chunks.val[k]? = some u → (chunkWords u).length = 0)
    (hw : vnc.val[0]? = some w) :
    (blocksOf cb)[prefixLen cb.chunks.val c + off + 1]? = some (blockOf w) := by
  have hp1 : prefixLen cb.chunks.val (c + 1) = prefixLen cb.chunks.val c + off + 1 := by
    rw [prefixLen_succ hc]; omega
  have hp2 : prefixLen cb.chunks.val (c + 1) = prefixLen cb.chunks.val nc :=
    prefixLen_eq_between hlt hemp
  have e : prefixLen cb.chunks.val c + off + 1 = prefixLen cb.chunks.val nc + 0 := by omega
  rw [e]
  exact get?_blocksOf_at hnc hpos (by omega) hw

theorem next_block_none_end {cb : client_blocks.ClientBlocksCore} {c off : Nat}
    {v : alloc.vec.Vec Std.U128}
    (hc : cb.chunks.val[c]? = some v) (hoff : off + 1 = (chunkWords v).length)
    (hemp : ∀ k, c + 1 ≤ k → k < cb.chunks.val.length →
      ∀ u, cb.chunks.val[k]? = some u → (chunkWords u).length = 0) :
    (blocksOf cb)[prefixLen cb.chunks.val c + off + 1]? = none := by
  have hp1 : prefixLen cb.chunks.val (c + 1) = prefixLen cb.chunks.val c + off + 1 := by
    rw [prefixLen_succ hc]; omega
  have hclt : c < cb.chunks.val.length := get?_lt hc
  have hp2 : prefixLen cb.chunks.val (c + 1) = prefixLen cb.chunks.val cb.chunks.val.length :=
    prefixLen_eq_between (by omega) hemp
  have hall : (allWords cb.chunks.val).length = prefixLen cb.chunks.val c + off + 1 := by
    rw [← prefixLen_all cb.chunks.val (Nat.le_refl _), ← hp2, hp1]
  apply get?_none
  rw [length_blocksOf, hall]
  omega

theorem block_end_at_spec (cb : client_blocks.ClientBlocksCore) (chunk off : Std.Usize)
    (v : alloc.vec.Vec Std.U128)
    (hc : cb.chunks.val[chunk.val]? = some v)
    (ho : off.val < (chunkWords v).length)
    (hcap : prefixLen cb.chunks.val chunk.val + off.val < 4294967295) :
    client_blocks.ClientBlocksCore.block_end_at cb chunk off ⦃ e =>
      (∀ b, (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val + 1]? = some b → e = b.clock) ∧
      ((blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val + 1]? = none → e = cb.end_clock) ⦄ := by
  have hclt : chunk.val < cb.chunks.val.length := get?_lt hc
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  have ho256 : off.val < 256 := Nat.lt_of_lt_of_le ho (length_chunkWords_le v)
  have htail : prefixLen cb.chunks.val chunk.val + off.val + 1 < 4294967295 →
      (do
        let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U128)) cb.chunks chunk
        let s := alloc.vec.Vec.deref v1
        let clen ← client_blocks.eff_len s
        let i ← off + 1#usize
        if i < clen
        then
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v1 i
          client_blocks.clock_of i1
        else
          let s1 := alloc.vec.Vec.deref cb.chunks
          let i1 ← chunk + 1#usize
          let i2 := alloc.vec.Vec.len cb.chunks
          let o ← client_blocks.next_non_empty s1 i1 i2
          match o with
          | none => ok cb.end_clock
          | some nc =>
            let v2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U128)) cb.chunks nc
            let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v2 0#usize
            client_blocks.clock_of i3) ⦃ e =>
        (∀ b, (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val + 1]? = some b → e = b.clock) ∧
        ((blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val + 1]? = none → e = cb.end_clock) ⦄ := by
    intro hcap1
    step as ⟨v1, hv1⟩
    have hv1eq : v1 = v := by
      have := get?_at hclt hv1; rw [hc] at this; exact Option.some.inj this.symm
    step as ⟨clen, hclen⟩
    have hclv : clen.val = (chunkWords v).length := by
      rw [hv1eq] at hclen; rw [length_chunkWords]; simpa using hclen
    step as ⟨i, hi⟩
    have hiv : i.val = off.val + 1 := by scalar_tac
    by_cases hilt : i < clen
    · simp only [hilt, ↓reduceIte]
      have hnextlt : off.val + 1 < (chunkWords v).length := by scalar_tac
      have hnextv : i.val < v1.val.length := by
        rw [hv1eq]; have := length_chunkWords v; omega
      step as ⟨w, hw⟩
      have hgw : v.val[off.val + 1]? = some w := by
        rw [← hiv, ← hv1eq]; exact get?_at hnextv hw
      step as ⟨clk, hclk⟩
      have hnb := next_block_in_chunk hc hnextlt hcap1 hgw
      refine ⟨fun b hb => ?_, fun hn => ?_⟩
      · rw [hnb] at hb; cases hb; exact hclk
      · rw [hnb] at hn; cases hn
    · simp only [hilt, ↓reduceIte]
      have hnexteq : off.val + 1 = (chunkWords v).length := by scalar_tac
      have hclt_max : chunk.val < Std.Usize.max := by
        have := cb.chunks.property; omega
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = chunk.val + 1 := by scalar_tac
      step with next_non_empty_spec (alloc.vec.Vec.deref cb.chunks) i1 (alloc.vec.Vec.len cb.chunks)
        (by simp; omega) (by simp) as ⟨o, ho'⟩
      rcases ho' with ⟨rfl, hemp⟩ | ⟨nc, vnc, rfl, hle, hnclt, hgvnc, hpos, hemp⟩
      · simp only [spec_ok]
        have hnb := next_block_none_end hc hnexteq (fun k hk1 hk2 => by simpa using hemp k (by omega) (by simpa using hk2))
        refine ⟨fun b hb => ?_, fun _ => trivial⟩
        rw [hnb] at hb; cases hb
      · simp only []
        have hgvnc' : cb.chunks.val[nc.val]? = some vnc := by simpa using hgvnc
        have hnclt' : nc.val < cb.chunks.val.length := get?_lt hgvnc'
        step as ⟨v2, hv2⟩
        have hv2eq : v2 = vnc := by
          have := get?_at hnclt' hv2; rw [hgvnc'] at this; exact Option.some.inj this.symm
        have h0lt : (0#usize : Std.Usize).val < v2.val.length := by
          rw [hv2eq]; have := length_chunkWords vnc; scalar_tac
        step as ⟨w, hw⟩
        have hgw : vnc.val[0]? = some w := by
          have := get?_at h0lt hw
          rw [hv2eq] at this; simpa using this
        step as ⟨clk, hclk⟩
        have hnb := next_block_cross_chunk hc hnexteq hcap1 (by omega) hgvnc' hpos
          (fun k hk1 hk2 => by simpa using hemp k (by omega) hk2) hgw
        refine ⟨fun b hb => ?_, fun hn => ?_⟩
        · rw [hnb] at hb; cases hb; exact hclk
        · rw [hnb] at hn; cases hn
  unfold client_blocks.ClientBlocksCore.block_end_at
  simp only [client_blocks.MAX_FAST_CHUNKS, client_blocks.MAX_BLOCKS]
  by_cases hge : chunk >= 16777214#usize
  · simp only [hge, ↓reduceIte]
    step with sum_prefix_len_spec (alloc.vec.Vec.deref cb.chunks) chunk (by simp; omega)
      as ⟨base, hbase⟩
    have hbv : base.val = prefixLen cb.chunks.val chunk.val := by
      have : base.val = min (prefixLen cb.chunks.val chunk.val) 4294967295 := by simpa using hbase
      omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = prefixLen cb.chunks.val chunk.val + off.val + 1 := by scalar_tac
    by_cases hcap' : i2 >= 4294967295#usize
    · simp only [hcap', ↓reduceIte, spec_ok]
      have hgemax : 4294967295 ≤ prefixLen cb.chunks.val chunk.val + off.val + 1 := by scalar_tac
      have hnone : (blocksOf cb)[prefixLen cb.chunks.val chunk.val + off.val + 1]? = none :=
        get?_none (by have := length_blocksOf_le cb; omega)
      refine ⟨fun b hb => ?_, fun _ => trivial⟩
      rw [hnone] at hb; cases hb
    · simp only [hcap', ↓reduceIte]
      exact htail (by scalar_tac)
  · simp only [hge, ↓reduceIte]
    have hfast : chunk.val < 16777214 := by scalar_tac
    have h1 := prefixLen_le_mul cb.chunks.val chunk.val
    exact htail (by omega)

/-! ## `shift_boundary_inner` -/

theorem shift_boundary_inner_spec (cb : client_blocks.ClientBlocksCore)
    (c1 o1 c2 o2 : Std.Usize) (clock : Std.U64)
    (v1 v2 : alloc.vec.Vec Std.U128) (b1 b2 : client_blocks.BlockRefCore)
    (hc1 : cb.chunks.val[c1.val]? = some v1) (ho1 : o1.val < (chunkWords v1).length)
    (hc2 : cb.chunks.val[c2.val]? = some v2) (ho2 : o2.val < (chunkWords v2).length)
    (hadj : prefixLen cb.chunks.val c2.val + o2.val = prefixLen cb.chunks.val c1.val + o1.val + 1)
    (hcap : prefixLen cb.chunks.val c2.val + o2.val < 4294967295)
    (hb1 : (blocksOf cb)[prefixLen cb.chunks.val c1.val + o1.val]? = some b1)
    (hb2 : (blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val]? = some b2) :
    client_blocks.ClientBlocksCore.shift_boundary_inner cb c1 o1 c2 o2 clock ⦃ r cb' =>
      (∀ e, r = core.result.Result.Err e → cb' = cb) ∧
      (r = core.result.Result.Ok () →
        b1.clock.val < clock.val ∧
        (∀ b3, (blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val + 1]? = some b3 →
          clock.val < b3.clock.val) ∧
        ((blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val + 1]? = none →
          clock.val < cb.end_clock.val) ∧
        blocksOf cb' = (blocksOf cb).set (prefixLen cb.chunks.val c2.val + o2.val)
          { clock := clock, kind := b2.kind } ∧
        cb'.end_clock = cb.end_clock) ∧
      (b1.clock.val < clock.val →
        (∀ b3, (blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val + 1]? = some b3 →
          clock.val < b3.clock.val) →
        ((blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val + 1]? = none →
          clock.val < cb.end_clock.val) →
        r = core.result.Result.Ok ()) ⦄ := by
  unfold client_blocks.ClientBlocksCore.shift_boundary_inner
  have hc1lt : c1.val < cb.chunks.val.length := get?_lt hc1
  have hc2lt : c2.val < cb.chunks.val.length := get?_lt hc2
  have ho1v : o1.val < v1.val.length := by have := length_chunkWords v1; omega
  have ho2v : o2.val < v2.val.length := by have := length_chunkWords v2; omega
  step as ⟨u1, hu1⟩
  have hu1eq : u1 = v1 := by
    have := get?_at hc1lt hu1; rw [hc1] at this; exact Option.some.inj this.symm
  step as ⟨w1, hw1⟩
  have hgw1 : v1.val[o1.val]? = some w1 := by rw [← hu1eq]; exact get?_at (by rw [hu1eq]; exact ho1v) hw1
  have hb1eq : blockOf w1 = b1 := by
    have := get?_blocksOf_at hc1 ho1 (by omega) hgw1
    rw [hb1] at this; exact Option.some.inj this.symm
  step as ⟨start1, hstart1⟩
  have hs1eq : start1 = b1.clock := by rw [hstart1, hb1eq]
  step with block_end_at_spec cb c2 o2 v2 hc2 ho2 hcap as ⟨end2, hend2_some, hend2_none⟩
  by_cases h1 : clock <= start1
  · simp only [h1, ↓reduceIte]; rw [spec_ok]
    refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun hlt _ _ => ?_⟩
    exfalso; rw [hs1eq] at h1; scalar_tac
  · simp only [h1, ↓reduceIte]
    have hgt1 : b1.clock.val < clock.val := by rw [hs1eq] at h1; scalar_tac
    by_cases h2 : clock >= end2
    · simp only [h2, ↓reduceIte]; rw [spec_ok]
      refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun _ hsome hnone => ?_⟩
      exfalso
      cases hnext : (blocksOf cb)[prefixLen cb.chunks.val c2.val + o2.val + 1]? with
      | none =>
        have h1' := hend2_none hnext
        have h2' := hnone hnext
        rw [h1'] at h2; scalar_tac
      | some b3 =>
        have h1' := hend2_some b3 hnext
        have h2' := hsome b3 hnext
        rw [h1'] at h2; scalar_tac
    · simp only [h2, ↓reduceIte]
      have hlt2 : clock.val < end2.val := by scalar_tac
      step as ⟨u2, hu2⟩
      have hu2eq : u2 = v2 := by
        have := get?_at hc2lt hu2; rw [hc2] at this; exact Option.some.inj this.symm
      step as ⟨w2, hw2⟩
      have hgw2 : v2.val[o2.val]? = some w2 := by rw [← hu2eq]; exact get?_at (by rw [hu2eq]; exact ho2v) hw2
      have hb2eq : blockOf w2 = b2 := by
        have := get?_blocksOf_at hc2 ho2 hcap hgw2
        rw [hb2] at this; exact Option.some.inj this.symm
      step as ⟨brc, hbrc⟩
      have hbrceq : brc = b2 := by rw [hbrc, hb2eq]
      step as ⟨w2', hw2'⟩
      step as ⟨u2m, back, hu2m, hback⟩
      have hu2meq : u2m = v2 := by
        have := get?_at hc2lt hu2m; rw [hc2] at this; exact Option.some.inj this.symm
      step as ⟨_, back1, _, hback1⟩
      let v2' := back1 w2'
      have hv2'v : v2'.val = v2.val.set o2.val w2' := by
        have : v2'.val = u2m.val.set o2.val w2' := by dsimp only [v2']; rw [hback1]; simp
        rw [this, hu2meq]
      let chunks' := back v2'
      have hch'v : chunks'.val = cb.chunks.val.set c2.val v2' := by
        dsimp only [chunks']; rw [hback]; simp
      have hcw' : chunkWords v2' = (chunkWords v2).set o2.val w2' := by
        unfold chunkWords
        rw [hv2'v]
        apply ext_get?
        intro j
        by_cases hj : j < 256
        · rw [List.getElem?_take_of_lt hj, get?_set, get?_set, List.getElem?_take_of_lt hj]
          by_cases ej : j = o2.val
          · rw [ite_eq_left ⟨ej, ho2v⟩, ite_eq_left ⟨ej, by rw [List.length_take]; have := length_chunkWords v2; omega⟩]
          · rw [ite_eq_right (fun h => ej h.1), ite_eq_right (fun h => ej h.1)]
        · rw [get?_take_ge _ (by omega), get?_set, ite_eq_right (by have := length_chunkWords_le v2; omega),
              get?_take_ge _ (by omega)]
      have haw' : allWords chunks'.val = (allWords cb.chunks.val).set (prefixLen cb.chunks.val c2.val + o2.val) w2' := by
        rw [hch'v]
        exact allWords_set_word hc2 ho2 hcw'
      have hbl' : blocksOf { cb with chunks := chunks' } =
          (blocksOf cb).set (prefixLen cb.chunks.val c2.val + o2.val) { clock := clock, kind := b2.kind } := by
        apply ext_get?
        intro p
        rw [get?_blocksOf, get?_wordsOf, haw', get?_set, get?_set, length_blocksOf]
        by_cases hp : p = prefixLen cb.chunks.val c2.val + o2.val
        · have hall_lt : prefixLen cb.chunks.val c2.val + o2.val < (allWords cb.chunks.val).length := by
            have := get?_allWords_at_some hc2 ho2 hgw2; exact get?_lt this
          rw [ite_eq_left (by omega), ite_eq_left ⟨hp, hall_lt⟩, ite_eq_left ⟨hp, by omega⟩]
          simp [hw2', hbrceq]
        · by_cases hpcap : p < 4294967295
          · rw [ite_eq_left hpcap, ite_eq_right (fun h => hp h.1), ite_eq_right (fun h => hp h.1),
                get?_blocksOf, get?_wordsOf, ite_eq_left hpcap]
          · rw [ite_eq_right hpcap, ite_eq_right (fun h => hp h.1),
                get?_blocksOf, get?_wordsOf, ite_eq_right hpcap]
      refine ⟨(fun _ h => nomatch h), fun _ => ⟨hgt1, ?_, ?_, hbl'⟩, fun _ _ _ => trivial⟩
      · intro b3 h3; rw [← hend2_some b3 h3]; exact hlt2
      · intro hn; rw [← hend2_none hn]; exact hlt2

/-! ## `merge_same_chunk` and `merge_cross_chunks` -/

theorem merge_same_chunk_spec (cb : client_blocks.ClientBlocksCore) (c o1 o2 : Std.Usize)
    (v : alloc.vec.Vec Std.U128)
    (hc : cb.chunks.val[c.val]? = some v) (ho12 : o1.val < o2.val)
    (ho2 : o2.val < (chunkWords v).length)
    (hcap : prefixLen cb.chunks.val c.val + o2.val < 4294967295) :
    client_blocks.ClientBlocksCore.merge_same_chunk cb c o1 o2 ⦃ r cb' =>
      (∀ e, r = core.result.Result.Err e → cb' = cb) ∧
      (r = core.result.Result.Ok () →
        (∀ w1, v.val[o1.val]? = some w1 →
          ∀ j, o1.val ≤ j → j ≤ o2.val → ∀ w2, v.val[j]? = some w2 →
            tagOfKind (blockOf w2).kind = tagOfKind (blockOf w1).kind) ∧
        blocksOf cb' =
          (blocksOf cb).take (prefixLen cb.chunks.val c.val + o1.val + 1) ++
            (blocksOf cb).drop (prefixLen cb.chunks.val c.val + o2.val + 1) ∧
        cb'.end_clock = cb.end_clock) ∧
      ((∀ w1, v.val[o1.val]? = some w1 →
          ∀ j, o1.val ≤ j → j ≤ o2.val → ∀ w2, v.val[j]? = some w2 →
            tagOfKind (blockOf w2).kind = tagOfKind (blockOf w1).kind) →
        r = core.result.Result.Ok ()) ⦄ := by
  unfold client_blocks.ClientBlocksCore.merge_same_chunk
  simp only [client_blocks.MAX_FAST_CHUNKS]
  have hclt : c.val < cb.chunks.val.length := get?_lt hc
  have ho2v : o2.val < v.val.length := by have := length_chunkWords v; omega
  have ho2_256 : o2.val < 256 := Nat.lt_of_lt_of_le ho2 (length_chunkWords_le v)
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  step as ⟨u0, hu0⟩
  have hu0eq : u0 = v := by
    have := get?_at hclt hu0; rw [hc] at this; exact Option.some.inj this.symm
  step as ⟨w1, hw1⟩
  have hgw1 : v.val[o1.val]? = some w1 := by
    rw [← hu0eq]; exact get?_at (by rw [hu0eq]; omega) hw1
  step as ⟨tag, htag⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi1v : i1.val = o1.val + 1 := by scalar_tac
  have hi2v : i2.val = o2.val + 1 := by scalar_tac
  step as ⟨s, hs⟩
  have hsv : s.val = v.val.slice (o1.val + 1) (o2.val + 1) := by
    rw [← hu0eq, ← hi1v, ← hi2v]; simpa using hs
  have hslen : s.val.length = o2.val - o1.val := by rw [hsv, List.slice_length]; omega
  step as ⟨b, hb⟩
  have hall_iff : (b = true) ↔
      (∀ w1', v.val[o1.val]? = some w1' →
        ∀ j, o1.val ≤ j → j ≤ o2.val → ∀ w2, v.val[j]? = some w2 →
          tagOfKind (blockOf w2).kind = tagOfKind (blockOf w1').kind) := by
    rw [hb]
    constructor
    · intro h w1' hw1' j hj1 hj2 w2 hw2
      rw [hgw1] at hw1'; cases hw1'
      by_cases ej : j = o1.val
      · rw [ej, hgw1] at hw2; cases hw2; rfl
      · have hsj : s.val[j - (o1.val + 1)]? = some w2 := by
          rw [hsv, get?_slice v.val (o1.val + 1) (o2.val + 1) (j - (o1.val + 1)) (by omega),
              ite_eq_left (by omega)]
          have : o1.val + 1 + (j - (o1.val + 1)) = j := by omega
          rw [this, hw2]
        rw [h (j - (o1.val + 1)) (by omega) w2 hsj, htag]
    · intro h j hj w2 hw2
      rw [hsv, get?_slice v.val (o1.val + 1) (o2.val + 1) j (by omega), ite_eq_left (by omega)] at hw2
      rw [h w1 hgw1 (o1.val + 1 + j) (by omega) (by omega) w2 hw2, htag]
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    have htags := hall_iff.mp hbt
    have hfinish : ∀ (cb1 : client_blocks.ClientBlocksCore) (v1 : alloc.vec.Vec Std.U128),
        allWords cb1.chunks.val = wordsOf cb →
        cb1.chunks.val[c.val]? = some v1 →
        o2.val < (chunkWords v1).length →
        prefixLen cb1.chunks.val c.val = prefixLen cb.chunks.val c.val →
        cb1.end_clock = cb.end_clock →
        (do
          let v1' ← cb1.chunks.index_usize c
          let clen ← client_blocks.eff_len v1'.deref
          let gap ← o2 - o1
          if i2 = clen then do
            let (v2, index_mut_back) ← cb1.chunks.index_mut_usize c
            let v3 ← alloc.vec.Vec.resize core.clone.CloneU128 v2 i1 0#u128
            ok ((core.result.Result.Ok () : core.result.Result Unit client_blocks.StoreError), { cb1 with chunks := index_mut_back v3 })
          else
            if gap = 1#usize then do
              let (v2, index_mut_back) ← cb1.chunks.index_mut_usize c
              let (s2, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U128) v2 { start := i1, «end» := clen }
              let s3 ← client_blocks.slide_down s2
              let (v5, index_mut_back2) ← (index_mut_back (index_mut_back1 s3)).index_mut_usize c
              let i4 ← clen - 1#usize
              let v6 ← alloc.vec.Vec.resize core.clone.CloneU128 v5 i4 0#u128
              ok ((core.result.Result.Ok () : core.result.Result Unit client_blocks.StoreError), { cb1 with chunks := index_mut_back2 v6 })
            else do
              let (v2, index_mut_back) ← cb1.chunks.index_mut_usize c
              let (s2, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U128) v2 { start := 0#usize, «end» := clen }
              let s3 ← client_blocks.shift_down_by s2 i2 gap
              let (v5, index_mut_back2) ← (index_mut_back (index_mut_back1 s3)).index_mut_usize c
              let i4 ← clen - gap
              let v6 ← alloc.vec.Vec.resize core.clone.CloneU128 v5 i4 0#u128
              ok ((core.result.Result.Ok () : core.result.Result Unit client_blocks.StoreError), { cb1 with chunks := index_mut_back2 v6 })) ⦃ r cb' =>
          (∀ e, r = core.result.Result.Err e → cb' = cb) ∧
          (r = core.result.Result.Ok () →
            (∀ w1, v.val[o1.val]? = some w1 →
              ∀ j, o1.val ≤ j → j ≤ o2.val → ∀ w2, v.val[j]? = some w2 →
                tagOfKind (blockOf w2).kind = tagOfKind (blockOf w1).kind) ∧
            blocksOf cb' =
              (blocksOf cb).take (prefixLen cb.chunks.val c.val + o1.val + 1) ++
                (blocksOf cb).drop (prefixLen cb.chunks.val c.val + o2.val + 1) ∧
            cb'.end_clock = cb.end_clock) ∧
          ((∀ w1, v.val[o1.val]? = some w1 →
              ∀ j, o1.val ≤ j → j ≤ o2.val → ∀ w2, v.val[j]? = some w2 →
                tagOfKind (blockOf w2).kind = tagOfKind (blockOf w1).kind) →
            r = core.result.Result.Ok ()) ⦄ := by
      intro cb1 v1 haw1 hcv1 ho2_1 hpre1 hend1
      have hc1lt : c.val < cb1.chunks.val.length := get?_lt hcv1
      have hwrap : ∀ (vnew : alloc.vec.Vec Std.U128) (ch' : alloc.vec.Vec (alloc.vec.Vec Std.U128)),
          ch'.val = cb1.chunks.val.set c.val vnew →
          chunkWords vnew = (chunkWords v1).take (o1.val + 1) ++ (chunkWords v1).drop (o2.val + 1) →
          blocksOf { cb1 with chunks := ch' } =
            (blocksOf cb).take (prefixLen cb.chunks.val c.val + o1.val + 1) ++
              (blocksOf cb).drop (prefixLen cb.chunks.val c.val + o2.val + 1) := by
        intro vnew ch' hch' hcwnew
        have haw' : allWords ch'.val =
            (wordsOf cb).take (prefixLen cb.chunks.val c.val + o1.val + 1) ++
              (wordsOf cb).drop (prefixLen cb.chunks.val c.val + o2.val + 1) := by
          rw [hch', allWords_del_in_chunk hcv1 (by omega) ho2_1 hcwnew, haw1, hpre1]
        have hlen' : (allWords ch'.val).length ≤ 4294967295 := by
          rw [haw', List.length_append, List.length_take, List.length_drop, length_wordsOf]
          omega
        unfold blocksOf
        have hw' : wordsOf { cb1 with chunks := ch' } = allWords ch'.val :=
          List.take_of_length_le hlen'
        rw [hw', haw', List.map_append, List.map_take, List.map_drop]
      step as ⟨v1', hv1'⟩
      have hv1'eq : v1' = v1 := by
        have := get?_at hc1lt hv1'; rw [hcv1] at this; exact Option.some.inj this.symm
      step as ⟨clen, hclen⟩
      have hclv : clen.val = (chunkWords v1).length := by
        rw [hv1'eq] at hclen; rw [length_chunkWords]; simpa using hclen
      have hclle : clen.val ≤ v1.val.length := by have := length_chunkWords v1; omega
      have hcl256 : clen.val ≤ 256 := by rw [hclv]; exact length_chunkWords_le v1
      step as ⟨gap, hgap⟩
      have hgapv : gap.val = o2.val - o1.val := by scalar_tac
      by_cases heq : i2 = clen
      · simp only [heq, ↓reduceIte]
        have hcl_eq : (chunkWords v1).length = o2.val + 1 := by scalar_tac
        step as ⟨v2, back, hv2, hback⟩
        have hv2eq : v2 = v1 := by
          have := get?_at hc1lt hv2; rw [hcv1] at this; exact Option.some.inj this.symm
        step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v2 i1 0#u128 rfl as ⟨v3, hv3⟩
        have hv3v : v3.val = v1.val.take (o1.val + 1) := by
          rw [hv3, hv2eq, hi1v, resize_take _ _ _ (by omega)]
        refine ⟨(fun _ h => nomatch h), fun _ => ⟨htags, ?_, hend1⟩, fun _ => trivial⟩
        apply hwrap v3 (back v3) (by rw [hback]; simp)
        unfold chunkWords
        rw [hv3v, List.take_take, Nat.min_eq_right (by omega),
            List.drop_eq_nil_of_le (by rw [← hcl_eq]; exact Nat.le_refl _), List.append_nil,
            List.take_take, Nat.min_eq_left (by omega)]
      · simp only [heq, ↓reduceIte]
        have ho2lt : o2.val + 1 < (chunkWords v1).length := by scalar_tac
        by_cases hg1 : gap = 1#usize
        · simp only [hg1, ↓reduceIte]
          have ho2eq : o2.val = o1.val + 1 := by scalar_tac
          step as ⟨v2, back, hv2, hback⟩
          have hv2eq : v2 = v1 := by
            have := get?_at hc1lt hv2; rw [hcv1] at this; exact Option.some.inj this.symm
          step as ⟨s2, back1, hs2, _hs2len, hback1⟩
          have hs2v : s2.val = v1.val.slice (o1.val + 1) clen.val := by
            rw [← hv2eq, ← hi1v]; simpa using hs2
          have hs2len : s2.val.length = clen.val - (o1.val + 1) := by
            rw [hs2v, List.slice_length]; omega
          step as ⟨s3, hs3len, hs3g⟩
          let v3 := back1 s3
          have hv3v : v3.val = v1.val.setSlice! (o1.val + 1) s3.val := by
            have : v3.val = v2.val.setSlice! i1.val s3.val := by
              dsimp only [v3]; rw [hback1]
              simp only [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]
            rw [this, hv2eq, hi1v]
          have hv3len : v3.val.length = v1.val.length := by rw [hv3v, List.length_setSlice!]
          let v4 := back v3
          have hv4v : v4.val = cb1.chunks.val.set c.val v3 := by dsimp only [v4]; rw [hback]; simp
          have hv4len : (back (back1 s3)).val.length = cb1.chunks.val.length := by
            change v4.val.length = _; rw [hv4v, List.length_set]
          step as ⟨v5, back2, hv5, hback2⟩
          have hv5eq : v5 = v3 := by
            have := get?_at (by rw [hv4v, List.length_set]; exact hc1lt) hv5
            rw [hv4v, get?_set, ite_eq_left ⟨rfl, hc1lt⟩] at this; exact Option.some.inj this.symm
          step as ⟨i4, hi4⟩
          have hi4v : i4.val = clen.val - 1 := by scalar_tac
          step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v5 i4 0#u128 rfl as ⟨v6, hv6⟩
          have hv6v : v6.val = v3.val.take (clen.val - 1) := by
            rw [hv6, hv5eq, hi4v, resize_take _ _ _ (by omega)]
          let v7 := back2 v6
          have hv7v : v7.val = cb1.chunks.val.set c.val v6 := by
            have : v7.val = v4.val.set c.val v6 := by dsimp only [v7, v4, v3]; rw [hback2]; simp
            rw [this, hv4v, List.set_set]
          refine ⟨(fun _ h => nomatch h), fun _ => ⟨htags, ?_, hend1⟩, fun _ => trivial⟩
          apply hwrap v6 v7 hv7v
          apply ext_get?
          intro p
          unfold chunkWords
          rw [hv6v, List.take_take, Nat.min_eq_right (by omega)]
          by_cases hp : p < o1.val + 1
          · rw [List.getElem?_take_of_lt (by omega), hv3v, get?_setSlice v1.val s3.val (o1.val + 1) p (by omega),
                ite_eq_right (by omega), get?_append_left (by rw [List.length_take, List.length_take]; omega),
                List.getElem?_take_of_lt hp, List.getElem?_take_of_lt (by omega)]
          · have htlen : ((v1.val.take 256).take (o1.val + 1)).length = o1.val + 1 := by
              rw [List.length_take, List.length_take]; have := length_chunkWords v1; omega
            rw [List.getElem?_append_right (by omega), htlen, List.getElem?_drop]
            by_cases hp2 : p < clen.val - 1
            · rw [List.getElem?_take_of_lt hp2, hv3v, get?_setSlice v1.val s3.val (o1.val + 1) p (by omega),
                  ite_eq_left (by omega), hs3g (p - (o1.val + 1)), ite_eq_left (by omega),
                  hs2v, get?_slice v1.val (o1.val + 1) clen.val (p - (o1.val + 1) + 1) hclle,
                  ite_eq_left (by omega), List.getElem?_take_of_lt (by omega)]
              congr 1; omega
            · rw [get?_take_ge _ (by omega), get?_none (by rw [List.length_take]; have := length_chunkWords v1; omega)]
        · simp only [hg1, ↓reduceIte]
          step as ⟨v2, back, hv2, hback⟩
          have hv2eq : v2 = v1 := by
            have := get?_at hc1lt hv2; rw [hcv1] at this; exact Option.some.inj this.symm
          step as ⟨s2, back1, hs2, _hs2len, hback1⟩
          have hs2v : s2.val = v1.val.slice 0 clen.val := by rw [← hv2eq]; simpa using hs2
          have hs2len : s2.val.length = clen.val := by rw [hs2v, List.slice_length]; omega
          step with shift_down_by_spec s2 i2 gap (by omega) (by omega) as ⟨s3, hs3len, hs3g⟩
          let v3 := back1 s3
          have hv3v : v3.val = v1.val.setSlice! 0 s3.val := by
            have : v3.val = v2.val.setSlice! 0 s3.val := by
              dsimp only [v3]; rw [hback1]
              simp only [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]
            rw [this, hv2eq]
          have hv3len : v3.val.length = v1.val.length := by rw [hv3v, List.length_setSlice!]
          let v4 := back v3
          have hv4v : v4.val = cb1.chunks.val.set c.val v3 := by dsimp only [v4]; rw [hback]; simp
          have hv4len : (back (back1 s3)).val.length = cb1.chunks.val.length := by
            change v4.val.length = _; rw [hv4v, List.length_set]
          step as ⟨v5, back2, hv5, hback2⟩
          have hv5eq : v5 = v3 := by
            have := get?_at (by rw [hv4v, List.length_set]; exact hc1lt) hv5
            rw [hv4v, get?_set, ite_eq_left ⟨rfl, hc1lt⟩] at this; exact Option.some.inj this.symm
          step as ⟨i4, hi4⟩
          have hi4v : i4.val = clen.val - gap.val := by scalar_tac
          step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v5 i4 0#u128 rfl as ⟨v6, hv6⟩
          have hv6v : v6.val = v3.val.take (clen.val - gap.val) := by
            rw [hv6, hv5eq, hi4v, resize_take _ _ _ (by omega)]
          let v7 := back2 v6
          have hv7v : v7.val = cb1.chunks.val.set c.val v6 := by
            have : v7.val = v4.val.set c.val v6 := by dsimp only [v7, v4, v3]; rw [hback2]; simp
            rw [this, hv4v, List.set_set]
          refine ⟨(fun _ h => nomatch h), fun _ => ⟨htags, ?_, hend1⟩, fun _ => trivial⟩
          apply hwrap v6 v7 hv7v
          apply ext_get?
          intro p
          unfold chunkWords
          rw [hv6v, List.take_take, Nat.min_eq_right (by omega)]
          by_cases hp : p < o1.val + 1
          · rw [List.getElem?_take_of_lt (by omega), hv3v, get?_setSlice v1.val s3.val 0 p (by omega),
                ite_eq_left (by omega), Nat.sub_zero, hs3g p, ite_eq_right (by omega),
                hs2v, get?_slice v1.val 0 clen.val p hclle, ite_eq_left (by omega), Nat.zero_add,
                get?_append_left (by rw [List.length_take, List.length_take]; omega),
                List.getElem?_take_of_lt hp, List.getElem?_take_of_lt (by omega)]
          · have htlen : ((v1.val.take 256).take (o1.val + 1)).length = o1.val + 1 := by
              rw [List.length_take, List.length_take]; have := length_chunkWords v1; omega
            rw [List.getElem?_append_right (by omega), htlen, List.getElem?_drop]
            by_cases hp2 : p < clen.val - gap.val
            · rw [List.getElem?_take_of_lt hp2, hv3v, get?_setSlice v1.val s3.val 0 p (by omega),
                  ite_eq_left (by omega), Nat.sub_zero, hs3g p, ite_eq_left (by omega),
                  hs2v, get?_slice v1.val 0 clen.val (p + gap.val) hclle, ite_eq_left (by omega),
                  Nat.zero_add, List.getElem?_take_of_lt (by omega)]
              congr 1; omega
            · rw [get?_take_ge _ (by omega), get?_none (by rw [List.length_take]; have := length_chunkWords v1; omega)]
    by_cases hfast : alloc.vec.Vec.len cb.chunks >= 16777214#usize
    · simp only [hfast, ↓reduceIte]
      step as ⟨cb1, haw1, _, hend1, hpres⟩
      obtain ⟨v1, hcv1, ho2_1, hpre1, _⟩ := hpres c.val o2.val v hc ho2 hcap
      exact hfinish cb1 v1 haw1 hcv1 ho2_1 hpre1 hend1
    · simp only [hfast, ↓reduceIte, bind_ok]
      have haw_eq : allWords cb.chunks.val = wordsOf cb := by
        unfold wordsOf
        have := allWords_lt_max_of_fast (by scalar_tac : cb.chunks.val.length < 16777214)
        exact (List.take_of_length_le (by omega)).symm
      exact hfinish cb v haw_eq hc ho2 rfl rfl
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun hall => ?_⟩
    exact absurd (hall_iff.mpr hall) hbt

theorem merge_cross_chunks_spec (cb : client_blocks.ClientBlocksCore) (c1 o1 c2 o2 : Std.Usize)
    (v1 v2 : alloc.vec.Vec Std.U128)
    (hc1 : cb.chunks.val[c1.val]? = some v1) (ho1 : o1.val < (chunkWords v1).length)
    (hc2 : cb.chunks.val[c2.val]? = some v2) (ho2 : o2.val < (chunkWords v2).length)
    (hc12 : c1.val < c2.val)
    (hcap : prefixLen cb.chunks.val c2.val + o2.val < 4294967295) :
    client_blocks.ClientBlocksCore.merge_cross_chunks cb c1 o1 c2 o2 ⦃ r cb' =>
      let idx1 := prefixLen cb.chunks.val c1.val + o1.val
      let idx2 := prefixLen cb.chunks.val c2.val + o2.val
      (∀ e, r = core.result.Result.Err e → cb' = cb) ∧
      (r = core.result.Result.Ok () →
        (∀ w1, v1.val[o1.val]? = some w1 →
          ∀ p b, idx1 ≤ p → p ≤ idx2 → (blocksOf cb)[p]? = some b →
            tagOfKind b.kind = tagOfKind (blockOf w1).kind) ∧
        blocksOf cb' = (blocksOf cb).take (idx1 + 1) ++ (blocksOf cb).drop (idx2 + 1) ∧
        cb'.end_clock = cb.end_clock) ∧
      ((∀ w1, v1.val[o1.val]? = some w1 →
          ∀ p b, idx1 ≤ p → p ≤ idx2 → (blocksOf cb)[p]? = some b →
            tagOfKind b.kind = tagOfKind (blockOf w1).kind) →
        r = core.result.Result.Ok ()) ⦄ := by
  unfold client_blocks.ClientBlocksCore.merge_cross_chunks
  simp only [client_blocks.MAX_FAST_CHUNKS]
  have hc1lt : c1.val < cb.chunks.val.length := get?_lt hc1
  have hc2lt : c2.val < cb.chunks.val.length := get?_lt hc2
  have ho1v : o1.val < v1.val.length := by have := length_chunkWords v1; omega
  have ho2v : o2.val < v2.val.length := by have := length_chunkWords v2; omega
  have ho1_256 : o1.val < 256 := Nat.lt_of_lt_of_le ho1 (length_chunkWords_le v1)
  have ho2_256 : o2.val < 256 := Nat.lt_of_lt_of_le ho2 (length_chunkWords_le v2)
  have hmaxu : 4294967295 ≤ Std.Usize.max := by scalar_tac
  have hidx_lt : prefixLen cb.chunks.val c1.val + o1.val < prefixLen cb.chunks.val c2.val + o2.val :=
    allWords_chunk_idx_lt hc1 hc2 ho1 hc12
  step as ⟨u1, hu1⟩
  have hu1eq : u1 = v1 := by
    have := get?_at hc1lt hu1; rw [hc1] at this; exact Option.some.inj this.symm
  step as ⟨w1, hw1⟩
  have hgw1 : v1.val[o1.val]? = some w1 := by rw [← hu1eq]; exact get?_at (by rw [hu1eq]; exact ho1v) hw1
  step as ⟨tag, htag⟩
  step as ⟨c1len, hc1len⟩
  have hc1lv : c1len.val = (chunkWords v1).length := by rw [hu1eq] at hc1len; rw [length_chunkWords]; simpa using hc1len
  have hc1lle : c1len.val ≤ v1.val.length := by have := length_chunkWords v1; omega
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = o1.val + 1 := by scalar_tac
  step as ⟨s1, hs1⟩
  have hs1v : s1.val = v1.val.slice (o1.val + 1) c1len.val := by rw [← hu1eq, ← hi1v]; simpa using hs1
  have hs1len : s1.val.length = c1len.val - (o1.val + 1) := by rw [hs1v, List.slice_length]; omega
  step as ⟨b, hb⟩
  have hpart1 : b = true ↔
      (∀ o, o1.val + 1 ≤ o → o < (chunkWords v1).length →
        ∀ w, v1.val[o]? = some w → tagOfKind (blockOf w).kind = tagOfKind (blockOf w1).kind) := by
    rw [hb, htag]
    constructor
    · intro h o ho_lo ho_hi w hw
      have hsg : s1.val[o - (o1.val + 1)]? = some w := by
        rw [hs1v, get?_slice v1.val (o1.val + 1) c1len.val (o - (o1.val + 1)) hc1lle,
            ite_eq_left (by omega)]
        have : o1.val + 1 + (o - (o1.val + 1)) = o := by omega
        rw [this, hw]
      exact h (o - (o1.val + 1)) (by omega) w hsg
    · intro h j hj w hw
      rw [hs1v, get?_slice v1.val (o1.val + 1) c1len.val j hc1lle, ite_eq_left (by omega)] at hw
      exact h (o1.val + 1 + j) (by omega) (by omega) w hw
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    have hp1 := hpart1.mp hbt
    have hc1_max : c1.val < Std.Usize.max := by have := cb.chunks.property; omega
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = c1.val + 1 := by scalar_tac
    step with same_kind_chunks_spec (alloc.vec.Vec.deref cb.chunks) i2 c2 tag (by omega) (by simp; omega)
      as ⟨b1, hb1⟩
    by_cases hb1t : b1 = true
    · simp only [hb1t, ↓reduceIte]
      have hp2 : ∀ k, c1.val + 1 ≤ k → k < c2.val → ∀ u, cb.chunks.val[k]? = some u →
          ∀ o, o < (chunkWords u).length → ∀ w, u.val[o]? = some w →
            tagOfKind (blockOf w).kind = tagOfKind (blockOf w1).kind := by
        intro k hk1 hk2 u hu o ho w hw
        have := (hb1.mp hb1t) k (by omega) hk2 u (by simpa using hu) o ho w hw
        rw [this, htag]
      step as ⟨u2, hu2⟩
      have hu2eq : u2 = v2 := by
        have := get?_at hc2lt hu2; rw [hc2] at this; exact Option.some.inj this.symm
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = o2.val + 1 := by scalar_tac
      step as ⟨s3, hs3⟩
      have hs3v : s3.val = v2.val.slice 0 (o2.val + 1) := by rw [← hu2eq, ← hi3v]; simpa using hs3
      have hs3len : s3.val.length = o2.val + 1 := by rw [hs3v, List.slice_length]; omega
      step as ⟨b2, hb2⟩
      have hpart3 : b2 = true ↔
          (∀ o, o ≤ o2.val → ∀ w, v2.val[o]? = some w →
            tagOfKind (blockOf w).kind = tagOfKind (blockOf w1).kind) := by
        rw [hb2, htag]
        constructor
        · intro h o ho_hi w hw
          have hsg : s3.val[o]? = some w := by
            rw [hs3v, get?_slice v2.val 0 (o2.val + 1) o (by omega), ite_eq_left (by omega)]
            simpa using hw
          exact h o (by omega) w hsg
        · intro h j hj w hw
          rw [hs3v, get?_slice v2.val 0 (o2.val + 1) j (by omega), ite_eq_left (by omega)] at hw
          simp only [Nat.zero_add] at hw
          exact h j (by omega) w hw
      by_cases hb2t : b2 = true
      · simp only [hb2t, ↓reduceIte]
        have hp3 := hpart3.mp hb2t
        have htags : ∀ w1', v1.val[o1.val]? = some w1' →
            ∀ p blk, prefixLen cb.chunks.val c1.val + o1.val ≤ p →
              p ≤ prefixLen cb.chunks.val c2.val + o2.val →
              (blocksOf cb)[p]? = some blk →
              tagOfKind blk.kind = tagOfKind (blockOf w1').kind := by
          intro w1' hw1' p blk hp_lo hp_hi hbp
          rw [hgw1] at hw1'; cases hw1'
          have hplt : p < (allWords cb.chunks.val).length := by
            have := get?_lt hbp; rw [length_blocksOf] at this; omega
          obtain ⟨ck, ok, vk, hck, hok, hidx⟩ := exists_chunk_of_allWords cb.chunks.val p hplt
          obtain ⟨wk, hwk⟩ := get?_some (by have := length_chunkWords vk; omega : ok < vk.val.length)
          have hbk := get?_blocksOf_at hck hok (by omega) hwk
          rw [hidx, hbp] at hbk; cases hbk
          by_cases hlt1 : ck < c1.val
          · exfalso
            have := allWords_chunk_idx_lt (o2 := o1.val) hck hc1 hok hlt1
            omega
          · by_cases heq1 : ck = c1.val
            · subst heq1; rw [hc1] at hck; cases hck
              by_cases eok : ok = o1.val
              · rw [eok, hgw1] at hwk; cases hwk; rfl
              · exact hp1 ok (by omega) hok wk hwk
            · by_cases hlt2 : ck < c2.val
              · exact hp2 ck (by omega) hlt2 vk hck ok hok wk hwk
              · by_cases heq2 : ck = c2.val
                · subst heq2; rw [hc2] at hck; cases hck
                  exact hp3 ok (by omega) wk hwk
                · exfalso
                  have := allWords_chunk_idx_lt (o2 := ok) hc2 hck ho2 (by omega : c2.val < ck)
                  omega
        have hfinish : ∀ (cb1 : client_blocks.ClientBlocksCore) (u1' u2' : alloc.vec.Vec Std.U128),
            allWords cb1.chunks.val = wordsOf cb →
            cb1.chunks.val.length = cb.chunks.val.length →
            cb1.chunks.val[c1.val]? = some u1' →
            o1.val < (chunkWords u1').length →
            prefixLen cb1.chunks.val c1.val = prefixLen cb.chunks.val c1.val →
            cb1.chunks.val[c2.val]? = some u2' →
            o2.val < (chunkWords u2').length →
            prefixLen cb1.chunks.val c2.val = prefixLen cb.chunks.val c2.val →
            cb1.end_clock = cb.end_clock →
            (do
              let (v2', index_mut_back) ← cb1.chunks.index_mut_usize c1
              let v3 ← alloc.vec.Vec.resize core.clone.CloneU128 v2' i1 0#u128
              let v5 ← client_blocks.ClientBlocksCore.merge_cross_chunks_loop (index_mut_back v3) c2 i2
              let v6 ← v5.index_usize c2
              let c2len ← client_blocks.eff_len v6.deref
              let drop_n ← o2 + 1#usize
              let v7 ←
                if drop_n = c2len then do
                  let (v8, index_mut_back1) ← v5.index_mut_usize c2
                  ok (index_mut_back1 (alloc.vec.Vec.new Std.U128))
                else do
                  let (v8, index_mut_back1) ← v5.index_mut_usize c2
                  let (s5, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U128) v8 { start := 0#usize, «end» := c2len }
                  let s6 ← client_blocks.shift_down_by s5 drop_n drop_n
                  let (v11, index_mut_back3) ← (index_mut_back1 (index_mut_back2 s6)).index_mut_usize c2
                  let i5 ← c2len - drop_n
                  let v12 ← alloc.vec.Vec.resize core.clone.CloneU128 v11 i5 0#u128
                  ok (index_mut_back3 v12)
              let self2 ← client_blocks.ClientBlocksCore.compact_empty_chunks { cb1 with chunks := v7 }
              ok ((core.result.Result.Ok () : core.result.Result Unit client_blocks.StoreError), self2)) ⦃ r cb' =>
              (∀ e, r = core.result.Result.Err e → cb' = cb) ∧
              (r = core.result.Result.Ok () →
                (∀ w1, v1.val[o1.val]? = some w1 →
                  ∀ p b, prefixLen cb.chunks.val c1.val + o1.val ≤ p →
                    p ≤ prefixLen cb.chunks.val c2.val + o2.val →
                    (blocksOf cb)[p]? = some b →
                    tagOfKind b.kind = tagOfKind (blockOf w1).kind) ∧
                blocksOf cb' =
                  (blocksOf cb).take (prefixLen cb.chunks.val c1.val + o1.val + 1) ++
                    (blocksOf cb).drop (prefixLen cb.chunks.val c2.val + o2.val + 1) ∧
                cb'.end_clock = cb.end_clock) ∧
              ((∀ w1, v1.val[o1.val]? = some w1 →
                  ∀ p b, prefixLen cb.chunks.val c1.val + o1.val ≤ p →
                    p ≤ prefixLen cb.chunks.val c2.val + o2.val →
                    (blocksOf cb)[p]? = some b →
                    tagOfKind b.kind = tagOfKind (blockOf w1).kind) →
                r = core.result.Result.Ok ()) ⦄ := by
          intro cb1 u1' u2' haw1 hlen1 hcu1 ho1' hpre1 hcu2 ho2' hpre2 hend1
          have hc1lt1 : c1.val < cb1.chunks.val.length := get?_lt hcu1
          have hc2lt1 : c2.val < cb1.chunks.val.length := get?_lt hcu2
          step as ⟨v2', back, hv2', hback⟩
          have hv2'eq : v2' = u1' := by
            have := get?_at hc1lt1 hv2'; rw [hcu1] at this; exact Option.some.inj this.symm
          have ho1'v : o1.val + 1 ≤ u1'.val.length := by have := length_chunkWords u1'; omega
          step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v2' i1 0#u128 rfl as ⟨v3, hv3⟩
          have hv3v : v3.val = u1'.val.take (o1.val + 1) := by
            rw [hv3, hv2'eq, hi1v, resize_take _ _ _ ho1'v]
          have hcw3 : chunkWords v3 = (chunkWords u1').take (o1.val + 1) := by
            unfold chunkWords
            rw [hv3v, List.take_take, List.take_take, Nat.min_eq_right (by omega), Nat.min_eq_left (by omega)]
          let v4 := back v3
          have hv4v : v4.val = cb1.chunks.val.set c1.val v3 := by dsimp only [v4]; rw [hback]; simp
          have hv4len : v4.val.length = cb1.chunks.val.length := by rw [hv4v, List.length_set]
          step with clear_chunks_loop_spec v4.val v4 c2 i2 (by omega)
            ⟨rfl, by omega, fun _ _ => rfl, fun _ _ _ => rfl⟩ as ⟨v5, hv5len, hv5lo, hv5mid, hv5hi⟩
          have hv5len' : v5.val.length = cb1.chunks.val.length := by rw [hv5len]; exact hv4len
          have hv5c2 : v5.val[c2.val]? = some u2' := by
            rw [hv5hi c2.val (Nat.le_refl _) (by omega), hv4v, get?_set, ite_eq_right (by omega), hcu2]
          step as ⟨v6, hv6⟩
          have hv6eq : v6 = u2' := by
            have := get?_at (by omega : c2.val < v5.val.length) hv6
            rw [hv5c2] at this; exact Option.some.inj this.symm
          step as ⟨c2len, hc2len⟩
          have hc2lv : c2len.val = (chunkWords u2').length := by
            rw [hv6eq] at hc2len; rw [length_chunkWords]; simpa using hc2len
          have hc2lle : c2len.val ≤ u2'.val.length := by have := length_chunkWords u2'; omega
          step as ⟨drop_n, hdn⟩
          have hdnv : drop_n.val = o2.val + 1 := by scalar_tac
          have hcompact : ∀ (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U128)) (u2new : alloc.vec.Vec Std.U128),
              v7.val = v5.val.set c2.val u2new →
              chunkWords u2new = (chunkWords u2').drop (o2.val + 1) →
              (do
                let self2 ← client_blocks.ClientBlocksCore.compact_empty_chunks { cb1 with chunks := v7 }
                ok ((core.result.Result.Ok () : core.result.Result Unit client_blocks.StoreError), self2)) ⦃ r cb' =>
                (∀ e, r = core.result.Result.Err e → cb' = cb) ∧
                (r = core.result.Result.Ok () →
                  (∀ w1, v1.val[o1.val]? = some w1 →
                    ∀ p b, prefixLen cb.chunks.val c1.val + o1.val ≤ p →
                      p ≤ prefixLen cb.chunks.val c2.val + o2.val →
                      (blocksOf cb)[p]? = some b →
                      tagOfKind b.kind = tagOfKind (blockOf w1).kind) ∧
                  blocksOf cb' =
                    (blocksOf cb).take (prefixLen cb.chunks.val c1.val + o1.val + 1) ++
                      (blocksOf cb).drop (prefixLen cb.chunks.val c2.val + o2.val + 1) ∧
                  cb'.end_clock = cb.end_clock) ∧
                ((∀ w1, v1.val[o1.val]? = some w1 →
                    ∀ p b, prefixLen cb.chunks.val c1.val + o1.val ≤ p →
                      p ≤ prefixLen cb.chunks.val c2.val + o2.val →
                      (blocksOf cb)[p]? = some b →
                      tagOfKind b.kind = tagOfKind (blockOf w1).kind) →
                  r = core.result.Result.Ok ()) ⦄ := by
            intro v7 u2new hv7 hcw_u2new
            step as ⟨self2, haw2, _, hend2⟩
            refine ⟨(fun _ h => nomatch h), fun _ => ⟨htags, ?_, hend2.trans hend1⟩, fun _ => trivial⟩
            -- Compute `allWords v7.val`
            have hv7_take_c1 : v7.val.take c1.val = cb1.chunks.val.take c1.val := by
              apply ext_get?; intro k
              by_cases hk : k < c1.val
              · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, hv7, get?_set,
                    ite_eq_right (by omega), hv5lo k (by omega), hv4v, get?_set, ite_eq_right (by omega)]
              · rw [get?_take_ge _ (by omega), get?_take_ge _ (by omega)]
            have hv7_c1 : v7.val[c1.val]? = some v3 := by
              rw [hv7, get?_set, ite_eq_right (by omega), hv5lo c1.val (by omega), hv4v, get?_set,
                  ite_eq_left ⟨rfl, hc1lt1⟩]
            have hv7_c2 : v7.val[c2.val]? = some u2new := by
              rw [hv7, get?_set, ite_eq_left ⟨rfl, by omega⟩]
            have hv7_drop_c2 : v7.val.drop (c2.val + 1) = cb1.chunks.val.drop (c2.val + 1) := by
              apply ext_get?; intro k
              rw [List.getElem?_drop, List.getElem?_drop, hv7, get?_set, ite_eq_right (by omega)]
              by_cases hk : c2.val + 1 + k < cb1.chunks.val.length
              · rw [hv5hi (c2.val + 1 + k) (by omega) (by omega), hv4v, get?_set, ite_eq_right (by omega)]
              · rw [get?_none (by omega), get?_none (by omega)]
            have hv7_mid_empty : allWords ((v7.val.drop (c1.val + 1)).take (c2.val - (c1.val + 1))) = [] := by
              apply allWords_of_empty_chunks
              intro k u hu
              have hlt_k0 : k < c2.val - (c1.val + 1) := by
                have := get?_lt hu; rw [List.length_take] at this; omega
              rw [List.getElem?_take_of_lt hlt_k0, List.getElem?_drop] at hu
              have hlt_k : c1.val + 1 + k < c2.val := by omega
              rw [hv7, get?_set, ite_eq_right (by omega)] at hu
              exact hv5mid (c1.val + 1 + k) (by omega) hlt_k u hu
            -- Decompose `v7.val` around `c1` and `c2`
            have hdecomp7 : v7.val =
                v7.val.take c1.val ++ [v3] ++
                  ((v7.val.drop (c1.val + 1)).take (c2.val - (c1.val + 1))) ++
                  [u2new] ++ v7.val.drop (c2.val + 1) := by
              have hlen7 : v7.val.length = cb1.chunks.val.length := by rw [hv7, List.length_set]; omega
              apply ext_get?; intro k
              have l1 : (v7.val.take c1.val).length = c1.val := by rw [List.length_take]; omega
              have l2 : ((v7.val.drop (c1.val + 1)).take (c2.val - (c1.val + 1))).length = c2.val - (c1.val + 1) := by
                rw [List.length_take, List.length_drop]; omega
              simp only [List.append_assoc, List.cons_append, List.nil_append]
              by_cases h1 : k < c1.val
              · rw [get?_append_left (by omega), List.getElem?_take_of_lt h1]
              · rw [List.getElem?_append_right (by omega), l1]
                by_cases h2 : k = c1.val
                · rw [h2, Nat.sub_self]; exact hv7_c1
                · have e1 : k - c1.val = (k - (c1.val + 1)) + 1 := by omega
                  rw [e1, List.getElem?_cons_succ]
                  by_cases h3 : k < c2.val
                  · rw [get?_append_left (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                    exact congrArg (v7.val[·]?) (by omega)
                  · rw [List.getElem?_append_right (by omega), l2]
                    by_cases h4 : k = c2.val
                    · have e2 : k - (c1.val + 1) - (c2.val - (c1.val + 1)) = 0 := by omega
                      rw [e2]; simp [h4, hv7_c2]
                    · have e2 : k - (c1.val + 1) - (c2.val - (c1.val + 1)) = (k - (c2.val + 1)) + 1 := by omega
                      rw [e2, List.getElem?_cons_succ, List.getElem?_drop]
                      exact congrArg (v7.val[·]?) (by omega)
            have haw7 : allWords v7.val =
                (allWords (cb1.chunks.val.take c1.val) ++ (chunkWords u1').take (o1.val + 1)) ++
                  ((chunkWords u2').drop (o2.val + 1) ++ allWords (cb1.chunks.val.drop (c2.val + 1))) := by
              conv_lhs => rw [hdecomp7]
              rw [allWords_append, allWords_append, allWords_append, allWords_append,
                  hv7_take_c1, hv7_mid_empty, hv7_drop_c2]
              simp [allWords, hcw3, hcw_u2new, List.append_assoc]
            have htake_cb1 : (allWords cb1.chunks.val).take (prefixLen cb1.chunks.val c1.val + o1.val + 1) =
                allWords (cb1.chunks.val.take c1.val) ++ (chunkWords u1').take (o1.val + 1) := by
              rw [allWords_split_at hcu1, List.take_append, List.take_append]
              unfold prefixLen
              have hlen_a : (allWords (cb1.chunks.val.take c1.val) ++ chunkWords u1').length =
                  (allWords (cb1.chunks.val.take c1.val)).length + (chunkWords u1').length := List.length_append
              rw [List.take_of_length_le (by omega), hlen_a,
                  show (allWords (cb1.chunks.val.take c1.val)).length + o1.val + 1 -
                    (allWords (cb1.chunks.val.take c1.val)).length = o1.val + 1 by omega,
                  show (allWords (cb1.chunks.val.take c1.val)).length + o1.val + 1 -
                    ((allWords (cb1.chunks.val.take c1.val)).length + (chunkWords u1').length) = 0 by omega,
                  List.take_zero, List.append_nil]
            have hdrop_cb1 : (allWords cb1.chunks.val).drop (prefixLen cb1.chunks.val c2.val + o2.val + 1) =
                (chunkWords u2').drop (o2.val + 1) ++ allWords (cb1.chunks.val.drop (c2.val + 1)) := by
              rw [allWords_split_at hcu2, List.drop_append, List.drop_append]
              unfold prefixLen
              have hlen_a : (allWords (cb1.chunks.val.take c2.val) ++ chunkWords u2').length =
                  (allWords (cb1.chunks.val.take c2.val)).length + (chunkWords u2').length := List.length_append
              rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hlen_a,
                  show (allWords (cb1.chunks.val.take c2.val)).length + o2.val + 1 -
                    (allWords (cb1.chunks.val.take c2.val)).length = o2.val + 1 by omega,
                  show (allWords (cb1.chunks.val.take c2.val)).length + o2.val + 1 -
                    ((allWords (cb1.chunks.val.take c2.val)).length + (chunkWords u2').length) = 0 by omega,
                  List.drop_zero]
            have haw_final : allWords self2.chunks.val =
                (wordsOf cb).take (prefixLen cb.chunks.val c1.val + o1.val + 1) ++
                  (wordsOf cb).drop (prefixLen cb.chunks.val c2.val + o2.val + 1) := by
              rw [haw2, haw7, ← htake_cb1, ← hdrop_cb1, haw1, hpre1, hpre2]
            have hlen_final : (allWords self2.chunks.val).length ≤ 4294967295 := by
              rw [haw_final, List.length_append, List.length_take, List.length_drop, length_wordsOf]
              omega
            unfold blocksOf
            have hw' : wordsOf self2 = allWords self2.chunks.val :=
              List.take_of_length_le hlen_final
            rw [hw', haw_final, List.map_append, List.map_take, List.map_drop]
          by_cases hdrop : drop_n = c2len
          · simp only [hdrop, ↓reduceIte]
            have hc2eq : (chunkWords u2').length = o2.val + 1 := by scalar_tac
            step as ⟨p8, hp8_1, hp8_2⟩
            obtain ⟨v8, back1⟩ := p8
            dsimp only at hp8_1 hp8_2
            let v7 := back1 (alloc.vec.Vec.new Std.U128)
            have hv7 : v7.val = v5.val.set c2.val (alloc.vec.Vec.new Std.U128) := by
              dsimp only [v7]; rw [hp8_2]; simp
            change (do
              let v7' ← ok v7
              let self2 ← client_blocks.ClientBlocksCore.compact_empty_chunks { cb1 with chunks := v7' }
              ok ((core.result.Result.Ok () : core.result.Result Unit client_blocks.StoreError), self2)) ⦃ _ _ => _ ⦄
            rw [bind_ok]
            refine hcompact v7 (alloc.vec.Vec.new Std.U128) hv7 ?_
            have hdnil : (chunkWords u2').drop (o2.val + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hdnil]; simp [chunkWords]
          · simp only [hdrop, ↓reduceIte]
            have ho2lt' : o2.val + 1 < (chunkWords u2').length := by scalar_tac
            step as ⟨p8, hp8_1, hp8_2⟩
            obtain ⟨v8, back1⟩ := p8
            dsimp only at hp8_1 hp8_2
            have hv8eq : v8 = u2' := by
              have := get?_at (by omega : c2.val < v5.val.length) hp8_1
              rw [hv5c2] at this; exact Option.some.inj this.symm
            step as ⟨p5, hp5_1, _hp5_2, hp5_3⟩
            obtain ⟨s5, back2⟩ := p5
            dsimp only at hp5_1 hp5_3
            have hs5v : s5.val = u2'.val.slice 0 c2len.val := by rw [← hv8eq]; simpa using hp5_1
            have hs5len : s5.val.length = c2len.val := by rw [hs5v, List.slice_length]; omega
            step with shift_down_by_spec s5 drop_n drop_n (Nat.le_refl _) (by omega) as ⟨s6, hs6len, hs6g⟩
            let v9 := back2 s6
            have hv9v : v9.val = u2'.val.setSlice! 0 s6.val := by
              have : v9.val = v8.val.setSlice! 0 s6.val := by
                dsimp only [v9]; rw [hp5_3]
                simp only [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]
              rw [this, hv8eq]
            have hv9len : v9.val.length = u2'.val.length := by rw [hv9v, List.length_setSlice!]
            let v10 := back1 v9
            have hv10v : v10.val = v5.val.set c2.val v9 := by dsimp only [v10]; rw [hp8_2]; simp
            have hv10len : (back1 (back2 s6)).val.length = v5.val.length := by
              change v10.val.length = _; rw [hv10v, List.length_set]
            step as ⟨p11, hp11_1, hp11_2⟩
            obtain ⟨v11, back3⟩ := p11
            dsimp only at hp11_1 hp11_2
            have hv11eq : v11 = v9 := by
              have := get?_at (by rw [hv10v, List.length_set]; omega : c2.val < v10.val.length) hp11_1
              rw [hv10v, get?_set, ite_eq_left ⟨rfl, by omega⟩] at this; exact Option.some.inj this.symm
            step as ⟨i5, hi5⟩
            have hi5v : i5.val = c2len.val - (o2.val + 1) := by scalar_tac
            step with alloc.vec.Vec.resize_spec core.clone.CloneU128 v11 i5 0#u128 rfl as ⟨v12, hv12⟩
            have hv12v : v12.val = v9.val.take (c2len.val - (o2.val + 1)) := by
              rw [hv12, hv11eq, hi5v, resize_take _ _ _ (by omega)]
            let v7 := back3 v12
            have hv7v : v7.val = v5.val.set c2.val v12 := by
              have : v7.val = v10.val.set c2.val v12 := by dsimp only [v7, v10, v9]; rw [hp11_2]; simp
              rw [this, hv10v, List.set_set]
            refine hcompact v7 v12 hv7v ?_
            apply ext_get?
            intro p
            unfold chunkWords
            rw [hv12v, List.take_take, Nat.min_eq_right (by have := length_chunkWords_le u2'; omega),
                List.getElem?_drop]
            by_cases hp : p < c2len.val - (o2.val + 1)
            · rw [List.getElem?_take_of_lt hp, hv9v, get?_setSlice u2'.val s6.val 0 p (by omega),
                  ite_eq_left (by omega), Nat.sub_zero, hs6g p, ite_eq_left (by omega),
                  hs5v, get?_slice u2'.val 0 c2len.val (p + drop_n.val) hc2lle, ite_eq_left (by omega),
                  Nat.zero_add, List.getElem?_take_of_lt (by have := length_chunkWords_le u2'; omega)]
              congr 1; omega
            · rw [get?_take_ge _ (by omega), get?_none (by rw [List.length_take]; have := length_chunkWords u2'; omega)]
        by_cases hfast : alloc.vec.Vec.len cb.chunks >= 16777214#usize
        · simp only [hfast, ↓reduceIte]
          step as ⟨cb1, haw1, hlen1, hend1, hpres⟩
          obtain ⟨u1', hcu1, ho1', hpre1, _⟩ := hpres c1.val o1.val v1 hc1 ho1 (by omega)
          obtain ⟨u2', hcu2, ho2', hpre2, _⟩ := hpres c2.val o2.val v2 hc2 ho2 hcap
          exact hfinish cb1 u1' u2' haw1 hlen1 hcu1 ho1' hpre1 hcu2 ho2' hpre2 hend1
        · simp only [hfast, ↓reduceIte, bind_ok]
          have haw_eq : allWords cb.chunks.val = wordsOf cb := by
            unfold wordsOf
            have := allWords_lt_max_of_fast (by scalar_tac : cb.chunks.val.length < 16777214)
            exact (List.take_of_length_le (by omega)).symm
          exact hfinish cb v1 v2 haw_eq rfl hc1 ho1 rfl hc2 ho2 rfl rfl
      · simp only [hb2t, Bool.false_eq_true, ↓reduceIte]
        rw [spec_ok]
        refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun hall => ?_⟩
        exfalso; apply hb2t
        apply hpart3.mpr
        intro o ho_hi w hw
        have hbp := get?_blocksOf_at hc2 (by omega) (by omega) hw
        have hlo : prefixLen cb.chunks.val c1.val + o1.val ≤ prefixLen cb.chunks.val c2.val + o := by
          have := allWords_chunk_idx_lt (o2 := o) hc1 hc2 ho1 hc12; omega
        exact hall w1 hgw1 (prefixLen cb.chunks.val c2.val + o) (blockOf w) hlo (by omega) hbp
    · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
      rw [spec_ok]
      refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun hall => ?_⟩
      exfalso; apply hb1t
      apply hb1.mpr
      intro k hk1 hk2 u hu o ho w hw
      have hku : cb.chunks.val[k]? = some u := by simpa using hu
      have hlo : prefixLen cb.chunks.val c1.val + o1.val ≤ prefixLen cb.chunks.val k + o := by
        have := allWords_chunk_idx_lt (o2 := o) hc1 hku ho1 (by omega); omega
      have hhi : prefixLen cb.chunks.val k + o ≤ prefixLen cb.chunks.val c2.val + o2.val := by
        have := allWords_chunk_idx_lt (o2 := o2.val) hku hc2 ho hk2; omega
      have hbp := get?_blocksOf_at hku ho (by omega) hw
      rw [hall w1 hgw1 (prefixLen cb.chunks.val k + o) (blockOf w) hlo hhi hbp, htag]
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    refine ⟨fun _ _ => rfl, (fun h => nomatch h), fun hall => ?_⟩
    exfalso; apply hbt
    apply hpart1.mpr
    intro o ho_lo ho_hi w hw
    have hhi : prefixLen cb.chunks.val c1.val + o ≤ prefixLen cb.chunks.val c2.val + o2.val := by
      have := allWords_chunk_idx_lt (o2 := o2.val) hc1 hc2 ho_hi hc12; omega
    have hbp := get?_blocksOf_at hc1 ho_hi (by omega) hw
    exact hall w1 hgw1 (prefixLen cb.chunks.val c1.val + o) (blockOf w) (by omega) hhi hbp

end YoctoCore.Properties.Ring
