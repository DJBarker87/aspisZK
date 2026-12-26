import Step12
import Recorded12

namespace V2.Prover12.Geo
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ProverRefine2 V2.ProverRefine4 V2.Prover8.Witness
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
attribute [local irreducible] inverse log atLine recorded hintVec

def PartialRows (n : ℕ) (inv : Vec InvRow) (z : Vec M31) :=
  ∀ i : Fin 21, i.val < n → ∃ r x,
    inv.val[i.val]? = some r ∧ z.val[i.val]? = some x ∧
    rowOK (atLine i) r ∧ CanonM31 x ∧ absM31 x = replayLineZ (Exchange.line (atLine i)).val

def Valid (g : QueryGeometryF5) :=
  g.inverses.val.length = 21 ∧ g.line_z.val.length = 21 ∧ PartialRows 21 g.inverses g.line_z

theorem rows (xs : List (Slice U8)) (rem : Slice U8) (idx : Usize)
    (inv : Vec InvRow) (z : Vec M31)
    (hsum : idx.val + xs.length = 21)
    (hi : inv.val.length = idx.val) (hz : z.val.length = idx.val)
    (hrows : ∀ k (c : Slice U8), xs[k]? = some c →
      c.val.length = 20 ∧ bytes c.val = slice inverse (20 * (idx.val + k)) 20)
    (prev : PartialRows idx.val inv z) :
    ∃ g, checked_geometry_f5_loop (enumChunks xs rem idx) recorded.queries inv z =
      Result.ok (.Ok g) ∧ Valid g := by
  induction xs generalizing idx inv z with
  | nil =>
    have h21 : idx.val = 21 := by simpa using hsum
    have stop : checked_geometry_f5_loop.body recorded.queries (enumChunks [] rem idx) inv z =
        Result.ok (ControlFlow.done (.Ok ⟨inv,z⟩)) := by
      simp [checked_geometry_f5_loop.body,enumChunks,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next,Aeneas.Std.uncurry]
    refine ⟨⟨inv,z⟩,?_,hi.trans h21,hz.trans h21,h21 ▸ prev⟩
    unfold checked_geometry_f5_loop
    rw [loop]
    simp only [stop,bind_ok]
  | cons row xs ih =>
    rw [List.length_cons] at hsum
    have lt : idx.val < 21 := by omega
    let j : Fin 21 := ⟨idx.val,lt⟩
    have bound : idx.val < recorded.queries.val.length := by rw [recorded.queries.property]; exact lt
    have hq : Array.index_usize recorded.queries idx =
        .ok (recorded.queries.val[idx.val]'bound) := by
      simp [Array.index_usize,List.getElem?_eq_getElem bound]
    obtain ⟨len,b⟩ := hrows 0 row rfl
    have rowbytes : bytes row.val = rowAt (atLine j) := by
      rw [b,Nat.add_zero,← inverse_eq]
      unfold Wire.hintsAt
      rw [indices]
      exact cut (fun i => rowAt (atLine i)) 20 (fun i => row_len _) j
    obtain ⟨r,x,inv1,z1,go,ei,ez,hr,cx,vx⟩ :=
      step _ _ _ (ord j) row xs rem idx lt hq inv z hi hz len rowbytes
    let next := Usize.wrapping_add idx 1#usize
    have n : next.val = idx.val + 1 := usize_add_wrap_eq idx 1#usize (by simp; omega)
    have prev1 : PartialRows next.val inv1 z1 := by
      intro i le
      rw [ei,ez]
      by_cases before : i.val < idx.val
      · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
        exact prev i before
      · have eq : i = j := Fin.ext (by change i.val = idx.val; omega)
        subst i
        rw [List.getElem?_append_right (by exact hi.le),List.getElem?_append_right (by exact hz.le)]
        refine ⟨r,x,?_,?_,hr,cx,by rw [ord]; exact vx⟩ <;> simp [j,hi,hz]
    obtain ⟨g,hg,valid⟩ := ih next inv1 z1 (by omega)
      (by simp [ei,hi,n]) (by simp [ez,hz,n]) (by
        intro k c e
        rw [n,show idx.val + 1 + k = idx.val + (k+1) by omega]
        exact hrows (k+1) c e) prev1
    refine ⟨g,?_,valid⟩
    unfold checked_geometry_f5_loop
    rw [loop]
    simp only [go,bind_ok]
    exact hg

theorem usize_mul_result' (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

theorem checked : ∃ g, checked_geometry_f5 recorded.queries (Vec.deref hintVec) =
    Result.ok (.Ok g) ∧ Valid g := by
  have len : (Vec.deref hintVec).val.length = 420 := by
    simp [Vec.deref,hintVec,vector,inverse_len]
  have data : bytes (Vec.deref hintVec).val = inverse := by
    simp [Vec.deref,hintVec]
    exact vector_bytes inverse (by rw [inverse_len]; decide)
  obtain ⟨xs,rem,hce,hcard,hpart⟩ := chunk_list _ 20#usize (by decide) 21 len
  have hne : (Slice.len (Vec.deref hintVec) != 420#usize) = false := by
    have eq : Slice.len (Vec.deref hintVec) = 420#usize := UScalar.eq_of_val_eq (by simp [Slice.len,len])
    simp [eq]
  have fmt : f5w24_format.GEOMETRY_BYTES = Result.ok 420#usize := by
    unfold f5w24_format.GEOMETRY_BYTES f5w24_format.QUERIES
    exact usize_mul_result' _ _ _ (by decide)
  simp only [checked_geometry_f5,fmt,bind_ok,hne,Bool.false_eq_true,↓reduceIte,
    hce,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [data] at hpart
  exact rows xs rem 0#usize _ _ (by simp [hcard]) rfl rfl (by simpa using hpart)
    (fun i h => False.elim (Nat.not_lt_zero i.val h))

#print axioms checked
end
end V2.Prover12.Geo
