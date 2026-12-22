import Witness7

-- Trace operations adapted from prover7/Noise7.lean.

namespace V2.Coupling.R3.Witness
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096



def word (m : M) : U32 :=
  UScalar.ofNatCore m.val (lt_trans m.val_lt (by decide : p < 2^32))

def column (f : Fin 1024 → M) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.ofFn (word ∘ f)) (by
    rw [List.length_ofFn]
    cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits, UScalarTy.numBits])

def trace (a : Rows) : Trace24 :=
  ⟨Array.make 24#usize (List.ofFn fun c : Fin 24 => column (a ⟨c.val, by omega⟩)),
   Array.make 3#usize (List.ofFn fun c : Fin 3 => column (a ⟨24+c.val, by omega⟩))⟩

theorem readColumn (f : Fin 1024 → M) (r : Fin 1024) :
    (column f).val[r.val]?.getD 0#u32 = word (f r) := by
  rw [column, alloc.vec.Vec.from_val, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt),
      List.getElem_ofFn]
  rfl

theorem readTrace (a : Rows) (c : Fin 27) (r : Fin 1024) :
    traceCell (trace a) c.val r.val = word (a c r) := by
  unfold traceCell
  split
  · simp only [trace, Array.make_val, List.getElem_ofFn, readColumn]
  next h =>
    rw [dite_eq_left c.isLt]
    have e : (⟨24 + (c.val - 24), by omega⟩ : Fin 27) = c := Fin.ext (by simp; omega)
    simp only [trace, Array.make_val, List.getElem_ofFn, readColumn, e]

theorem traceWF (a : Rows) : Trace24WF (trace a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [trace, Array.make_val, List.getElem_ofFn, column, alloc.vec.Vec.from_val, List.length_ofFn]
  · intro c hc
    simp only [trace, Array.make_val, List.getElem_ofFn, column, alloc.vec.Vec.from_val, List.length_ofFn]
  · intro c r hc hr
    rw [readTrace a ⟨c,hc⟩ ⟨r,hr⟩]
    exact (a ⟨c,hc⟩ ⟨r,hr⟩).val_lt

theorem absTrace (a : Rows) (c : Fin 27) (r : Fin 1024) :
    absM31 (traceCell (trace a) c.val r.val) = a c r := by
  rw [readTrace]
  exact ZMod.natCast_zmod_val (a c r)

def coeff (a : Rows) : IOP.Witness M := fun c i => a c (Payment.rowOrder.symm i)


theorem cellsEq (a : Rows) : coeff a = Wire.Attempted.coeffWitness (logical a) := by
  funext c j
  obtain ⟨r,rfl⟩ := Payment.rowOrder.surjective j
  rw [coeff,Equiv.symm_apply_apply]
  change _ = logical a c (Payment.perm (Payment.perm (Payment.number.symm r)))
  rw [ZK3.P15.perm_number_symm,ZK3.P15.perm_number_symm,Payment.involution,logical,Equiv.apply_symm_apply]

theorem clean_balance (a : Rows) (c : Fin 27) :
    (∑ r : Fin 1024, if inactive r then clean a c r else 0) = 0 := by
  rw [Fin.sum_univ_castSucc]
  have last : inactive (Fin.last 1023) = true := by decide
  simp only [clean,last,Fin.val_last,Fin.val_castSucc,Fin.isLt,lt_self_iff_false,
    ite_true,ite_false,add_neg_cancel]

variable {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block)
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq O seed 8246 0 = some (ms,cnt))

include hO seq in
theorem replaceFree (tr : Trace24) (wf : Trace24WF tr) :
    ∃ u v, apply_hiding_noise_24 inst tr hash seed = Result.ok u ∧ Trace24WF u ∧
      apply_hiding_noise_24 inst (trace (clean (raw tr))) hash seed = Result.ok v ∧
      raw u = raw v := by
  obtain ⟨u,a,hu,f,_,su⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed tr wf ms cnt seq
  obtain ⟨v,b,_,g,_,sv⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed _ (traceWF (clean (raw tr))) ms cnt seq
  refine ⟨u,v,a,hu,b,?_⟩
  funext c
  have eq (r : Fin 1023) : raw u c r.castSucc = raw v c r.castSucc := by
    have l := f c.val r.val c.isLt r.isLt
    have k := g c.val r.val c.isLt r.isLt
    by_cases hit : isFreeCell r.val c.val = true
    · rw [ite_eq_left hit] at l k
      exact l.trans k.symm
    rw [ite_eq_right hit] at l k
    simp only [raw,Fin.val_castSucc,l,k]
    rw [absTrace _ c ⟨r.val,by omega⟩]
    simp only [clean,Fin.val_castSucc,r.isLt,ite_true,hit,Bool.false_eq_true,ite_false,raw]
  funext r
  cases r using Fin.lastCases with
  | cast i => exact eq i
  | last =>
    have total (t : Trace24) (h : (∑ j : Fin 1024, if inactive j then raw t c j else 0) = 0) :
        raw t c (Fin.last 1023) = -(∑ j : Fin 1023, if inactive j.castSucc then raw t c j.castSucc else 0) := by
      rw [Fin.sum_univ_castSucc,ite_eq_left (show inactive (Fin.last 1023) = true by decide)] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [total u (su _ c.isLt),total v (sv _ c.isLt)]
    simp only [eq]

include hO seq in
theorem noise (tr : Trace24) (wf : Trace24WF tr) :
    let x : V2.ZK.V M 8246 := fun j => ms[(rustToModelOrder.symm j).val]?.getD 0
    ∃ u, apply_hiding_noise_24 inst tr hash seed = Result.ok u ∧ Trace24WF u ∧
      ∀ c r, raw u c r = (Wire.Attempted.coeffWitness (logical (clean (raw tr))) +
        ZK3.Concrete.freeMap x) c (Payment.rowOrder r) := by
  intro x
  let b := clean (raw tr)
  have lookup (c : Fin 27) (r : Fin 1024) :
      absM31 (traceCell (trace b) c.val r.val) = coeff b c (Payment.perm (Payment.number.symm r)) := by
    rw [absTrace]
    exact (congrArg (b c) (Payment.rowOrder.symm_apply_apply r)).symm
  have zero (c r : ℕ) (hc : c < 27) (hr : r < 1023) (hf : isFreeCell r c = true) :
      absM31 (traceCell (trace b) c r) = 0 := by
    rw [absTrace b ⟨c,hc⟩ ⟨r,by omega⟩]
    simp only [b,clean,hr,hf,ite_true]
  have bal (c : Fin 27) :
      (∑ r : Fin 1024, if inactive r then absM31 (traceCell (trace b) c.val r.val) else 0) = 0 := by
    simp only [absTrace]
    exact clean_balance _ c
  obtain ⟨u,v,run,hu,alsoRun,same⟩ := replaceFree inst hash O hO seed ms cnt seq tr wf
  obtain ⟨out,res,_,cells⟩ := apply_hiding_noise_24_eq_freeMap inst hash O hO seed
    (trace b) (traceWF b) (coeff b) lookup zero bal ms cnt seq
  have eq : v = out := by simpa only [Result.ok.injEq] using alsoRun.symm.trans res
  refine ⟨u,run,hu,?_⟩
  rw [same,eq,← cellsEq]
  intro c r
  have hr : Payment.rowOrder r = Payment.perm (Payment.number.symm r) := rfl
  rw [hr]
  have cr := cells c r
  dsimp only [x,b,raw] at cr ⊢
  exact cr

#print axioms cellsEq
#print axioms replaceFree
#print axioms noise
end
end V2.Coupling.R3.Witness
