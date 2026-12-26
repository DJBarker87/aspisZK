import UniversalJoin
noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine5 Prover7
open aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def rowsOf (tr : Trace24) : Rows := fun c r => absM31 (traceCell tr c.val r.val)

theorem decode (tr : Trace24) (wf : Trace24WF tr) : Prover7.trace (rowsOf tr) = tr := by
  have cell (c : Fin 27) (r : Fin 1024) :
      Prover7.word (rowsOf tr c r) = traceCell tr c.val r.val := by
    apply UScalar.val_eq_imp
    change (absM31 (traceCell tr c.val r.val)).val = _
    rw [absM31,ZMod.val_natCast,Nat.mod_eq_of_lt (wf.2.2 _ _ c.isLt r.isLt)]
  have state : (Prover7.trace (rowsOf tr)).state = tr.state := by
    rw [Array.eq_iff]
    apply List.ext_getElem
    · rw [Array.property,Array.property]
    intro k hk hk'
    rw [tr.state.property] at hk'
    change k < 24 at hk'
    simp only [Prover7.trace,Array.make_val,List.getElem_ofFn]
    apply alloc.vec.Vec.ext
    rw [column,alloc.vec.Vec.from_val]
    apply List.ext_getElem
    · rw [List.length_ofFn,wf.1 k hk']
    intro j hj hj'
    rw [List.length_ofFn] at hj
    rw [List.getElem_ofFn,Function.comp_apply,cell,traceCell,dite_eq_left hk']
    simp only [List.getElem?_eq_getElem hj',Option.getD_some]
  have aux : (Prover7.trace (rowsOf tr)).aux = tr.aux := by
    rw [Array.eq_iff]
    apply List.ext_getElem
    · rw [Array.property,Array.property]
    intro k hk hk'
    rw [tr.aux.property] at hk'
    change k < 3 at hk'
    simp only [Prover7.trace,Array.make_val,List.getElem_ofFn]
    apply alloc.vec.Vec.ext
    rw [column,alloc.vec.Vec.from_val]
    apply List.ext_getElem
    · rw [List.length_ofFn,wf.2.1 k hk']
    intro j hj hj'
    rw [List.length_ofFn] at hj
    rw [List.getElem_ofFn,Function.comp_apply,cell,traceCell,
      dite_eq_right (show ¬24+k < 24 by omega),dite_eq_left (show 24+k < 27 by omega)]
    simp only [Nat.add_sub_cancel_left,List.getElem?_eq_getElem hj',Option.getD_some]
  exact (congrArg₂ Trace24.mk state aux)

theorem encodeRows (a : Rows) : rowsOf (Prover7.trace a) = a :=
  funext fun c => funext fun r => absTrace a c r

def cells (t : IOP.Witness M) : Rows :=
  fun c r => Wire.Attempted.coeffWitness t c (IOP.Payment.rowOrder r)

theorem represented (t : IOP.Witness M) (a : Rows) :
    t = logical a ↔ cells t = clean a := by
  constructor
  · rintro rfl
    funext c r
    rw [cells,correspondence,representative,witness,Equiv.symm_apply_apply]
  · intro eq
    have ew : Wire.Attempted.coeffWitness t = representative a := by
      funext c r
      rw [representative,witness,← eq,cells,Equiv.apply_symm_apply]
    rw [logical,← ew,Wire.Attempted.coeffWitness,Wire.Attempted.coeffWitness,Wire.Attempted.unpermute_perm_invol]

variable {I V : Type} {n r : ℕ}
  (e : Fin orderF ≃ F) (family : I → Wire.PublicPayment)
  (w : ∀ j, Online.Witness (Wire.statement (family j))) (input : I → InputPair)
  (lib : Prover11.Pinned11)
def raw (j : I) := rowsOf (input j).trace
def statements (j : I) := (input j).pub

theorem physical (fields : ∀ j, PublicFields (family j) (input j).pub)
    (wf : ∀ j, Trace24WF (input j).trace)
    (data : ∀ j, cells (w j).2.1.1 = clean (raw input j))
    (rest : Remaining sequential e family w (statements input) (raw input) lib)
    (other : Retry5.Output → Wire.Result) (t : Wire.Client I V n r) :
    MultiRho3.RefinesUntilFailure e family t (witnesses e family w)
      (Coupling.actual sequential.perm e family (witnesses e family w) input other t) := by
  have eq : inputs (statements input) (raw input) = input := by
    funext j
    rw [inputs,pair,raw,decode _ (wf j)]
    rfl
  have h := universal e family w (statements input) (raw input) lib fields
    (fun j => (represented _ _).mpr (data j)) other t rest
  rwa [eq] at h

#print axioms decode
#print axioms encodeRows
#print axioms represented
#print axioms physical
end V2.Coupling.Universal
