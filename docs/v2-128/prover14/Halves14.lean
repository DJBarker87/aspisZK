import Batch14
import Line14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.IOP
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] row batch hint opens Poly.geo Poly.proj atLine V2.Prover12.recorded openings9

def foldCell (i : Fin 21) (l : Lane) (n : ℕ) :=
  read5 (row i) (736 + 20*(2*l.val + n))

theorem fold_cell (i : Fin 21) (l : Lane) (n : ℕ) (hn : n < 2) :
    foldedHalfF buf i l n = evalF (foldCell i l n) := by
  let base := 20*(2*l.val+n)
  have small : base ≤ 140 := by unfold base; omega
  have e (j : Fin 5) :
      Payload.word (slice buf (928*i.val+736) 160) (base + 4*j.val) =
      Payload.word (row i) ((736+base) + 4*j.val) := by
    rw [slice_word _ _ _ _ (by omega), Nat.add_assoc (928*i.val), inside i _ (by omega),
      Nat.add_assoc 736]
  rw [foldedHalfF,readF,basis5]
  change eval5 (Payload.word (slice buf (928*i.val+736) 160) (base+4*(0:Fin 5).val)) (Payload.word (slice buf (928*i.val+736) 160) (base+4*(1:Fin 5).val))
    (Payload.word (slice buf (928*i.val+736) 160) (base+4*(2:Fin 5).val)) (Payload.word (slice buf (928*i.val+736) 160) (base+4*(3:Fin 5).val))
    (Payload.word (slice buf (928*i.val+736) 160) (base+4*(4:Fin 5).val)) = _
  rw [e 0,e 1,e 2,e 3,e 4]
  rfl

def lineTerm (n : ℕ) (k : Fin 5) (i : Fin 21) :=
  let w := rpower i
  let q := fMul w (fOfM inv4Nat)
  let z := fMul q (fOfM (hint i 4))
  let a := foldCell i 0 n
  let b := foldCell i 1 n
  let c := foldCell i 2 n
  let d := foldCell i 3 n
  let x := fMul (fSub a b) (fOfM (hint i 2))
  let y := fMul (fSub d c) (fOfM (hint i 3))
  match k.val with
  | 0 => fMul (fAdd (fAdd (fAdd a b) c) d) q
  | 1 => fMul (fAdd x y) q
  | 2 => fMul (fSub (fSub (fAdd a b) c) d) z
  | 3 => fMul (fSub x y) z
  | _ => fMul (foldCell i (atLine i).2 n) w

def total (n : ℕ) (k : Fin 5) := Num.sumF (lineTerm n k)

theorem ids (j : Fin 21) :
    (at21 recorded.queries j).val = (Exchange.line (atLine j)).val := by
  rw [at21,List.getElem?_eq_getElem (by rw [recorded.queries.property]; exact j.isLt)]
  exact (ord j).symm

theorem factor (i : Fin 21) (k : Fin 5) :
    evalF (fOfM (hint i k)) = algebraMap M F (divisor (atLine i) k)⁻¹ := by
  rw [embed,inv_cast]

theorem sum_f {n : ℕ} (f : Fin n → FNat) : evalF (Num.sumF f) = ∑ i, evalF (f i) :=
  Num.evalSumF f

theorem half (n : Usize) (hn : n.val < 2) (target : Array Quintic 5#usize)
    (canon : ∀ k : Fin 5, CanonF (target.val[k.val]?.getD Quintic.ZERO))
    (ok : ∀ k : Fin 5, total n.val k = raw (target.val[k.val]?.getD Quintic.ZERO)) :
    line_sums_half_g openings9 recorded.queries Poly.geo Geo.w
      (alloc.vec.Vec.deref Poly.proj.line) n = .ok target := by
  obtain ⟨out,go,vals⟩ := line_sums_half_g_refines _ _ _ _ _ n open_length fold_ok ids valid
    powers_ok project.2 hn
  rw [go]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [out.property,target.property]
  intro j hj ht
  let k : Fin 5 := ⟨j,by rw [out.property] at hj; exact hj⟩
  obtain ⟨q,read,cq,vq⟩ := vals k
  have eq : absF q = evalF (total n.val k) := by
    rw [vq,total,sum_f]
    apply Finset.sum_congr rfl
    intro i _
    generalize k = idx
    fin_cases idx <;> simp [lineTerm,evalF_fMul, evalF_fAdd, evalF_fSub, factor, quarter14, ← power_eq,
      ← fold_cell _ _ n.val hn,buf]
  rw [ok] at eq
  have h := absF_injective cq (canon k) eq
  change out.val[j]? = some q at read
  rw [List.getElem?_eq_getElem hj] at read
  change q = target.val[j]?.getD Quintic.ZERO at h
  rw [List.getElem?_eq_getElem ht] at h
  exact (Option.some.inj read).trans h

#print axioms fold_cell
#print axioms half
end
end V2.Prover14.Opening
