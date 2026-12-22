import Words14
import Regions14
import Batch14
import First14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.IOP
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12
open aspis_core.field.quintic aspis_core.field.decic f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def evalColumn (c : Col) : FNat :=
  let t := raw recorded.kappa
  let v := fun i => read5 answers27 (20*i)
  let o := fun i => read5 foldsPart0 (20*i)
  let x := fAdd (fMul (o (60+c.val)) t) (o (30+c.val))
  let y := fAdd (fMul (fAdd (fMul x t) (o c.val)) t) (v (90+c.val))
  let z := fAdd (fMul y t) (v (60+c.val))
  fAdd (fMul (fAdd (fMul z t) (v (30+c.val))) t) (v c.val)

theorem five_words (x : Bytes) (n : ℕ) : evalF (read5 x (20*n)) = readF x n := by
  rw [readF,basis5]
  rfl

theorem col_value (c : Col) : evalF (evalColumn c) =
    columnValue answers27 foldsPart0 (absF recorded.kappa) c.val := by
  simp only [evalColumn,columnValue,evalF_fAdd,evalF_fMul,five_words]
  rfl

theorem ood_ok : wordsOK foldsPart0 1800 := by
  have good : ∀ i : Fin 450, Payload.word foldsPart0 (4*i.val) < p :=
    valid_words 450 foldsPart0 (by decide +kernel)
  exact ⟨foldsPart0_len,fun j h => good ⟨j,h⟩⟩

theorem k_ok : CanonF recorded.kappa := by
  unfold CanonF CanonM31
  decide +kernel

attribute [local irreducible] V2.Prover12.recorded batch answers27 foldsPart0

theorem claim_of_columns {data ood : Slice U8} {values : alloc.vec.Vec Quintic}
    (decoded : Decoded data 120 values) (h : bytes data.val = answers27)
    (ho : bytes ood.val = foldsPart0)
    (num : gMulF (raw recorded.kappa) (affine evalColumn) = claim0) :
    ∃ z, batch_parts_and_horner_g_commuted batch (alloc.vec.Vec.deref values) ood
      Decic.ZERO recorded.kappa = Result.ok z ∧ CanonG z ∧ absG z = evalG claim0 := by
  have cg : ∀ a ∈ batch.val, CanonG a := by
    intro a ha
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
    rw [batch.property] at hi
    obtain ⟨b,eb,cb⟩ := batch_ok i hi
    have rd := (List.getElem?_eq_getElem (by rw [batch.property]; exact hi :
        i < batch.val.length)).trans (congrArg some eq)
    exact (Option.some.inj (eb.symm.trans rd)) ▸ cb
  let g (j : Fin 29) := absG (batch.val[j.val + 1]?.getD Decic.ZERO)
  have gv : ∀ j : Fin 29, ∃ v, batch.val[j.val+1]? = some v ∧ CanonG v ∧ g j = absG v := by
    intro j
    obtain ⟨v,ev,cv⟩ := batch_ok (j.val+1) (by omega)
    exact ⟨v,ev,cv,by simp only [g,ev,Option.getD_some]⟩
  obtain ⟨z,run,cz,vz⟩ := batch_parts_value decoded (ood := ood) (by rw [ho]; exact ood_ok)
    cg k_ok g_zero_canon g gv
  refine ⟨z,run,cz,?_⟩
  rw [vz,g_zero_abs,zero_add,h,ho,← num,evalG_gMulF,eval_affine]
  simp only [col_value]
  rfl

#print axioms claim_of_columns
#print axioms ood_ok
end
end V2.Prover14.Opening
