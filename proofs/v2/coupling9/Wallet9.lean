import Builder8
noncomputable section
namespace V2.Coupling.R3.Witness
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO
open aspis_statement.pool_v1.f5w24_trace ProverRefine2 ProverRefine3
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

private theorem byCells (a b : alloc.vec.Vec U32) (ha : a.val.length = 1024)
    (hb : b.val.length = 1024) (eq : ∀ j : Fin 1024,
      a.val[j.val]?.getD 0#u32 = b.val[j.val]?.getD 0#u32) : a = b := by
  have h : a.val = b.val := by
    apply List.ext_getElem (ha.trans hb.symm)
    intro i hi hj
    simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
      using eq ⟨i,by omega⟩
  cases a; cases b
  congr 1
  exact Slice.ext_getElem (congrArg List.length h) (fun _ hi _ => List.getElem_of_eq h hi)

theorem roundTrip (t : Trace24) (wf : Trace24WF t) : trace (raw t) = t := by
  have cell (c : Fin 27) (r : Fin 1024) :
      traceCell (trace (raw t)) c.val r.val = traceCell t c.val r.val := by
    rw [readTrace]
    apply UScalar.val_eq_imp
    change ((↑(traceCell t c.val r.val).val : ZMod p)).val = _
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (wf.2.2 _ _ c.isLt r.isLt)]
  let u := trace (raw t)
  have hu := traceWF (raw t)
  have state : u.state = t.state := by
    rw [Array.eq_iff]
    apply List.ext_getElem (u.state.property.trans t.state.property.symm)
    intro c hc _
    have h : c < 24 := by rw [u.state.property] at hc; exact hc
    apply byCells _ _ (hu.1 c h) (wf.1 c h)
    intro j
    simpa only [traceCell,dite_eq_left h] using cell ⟨c,by omega⟩ j
  have aux : u.aux = t.aux := by
    rw [Array.eq_iff]
    apply List.ext_getElem (u.aux.property.trans t.aux.property.symm)
    intro c hc _
    have h : c < 3 := by rw [u.aux.property] at hc; exact hc
    apply byCells _ _ (hu.2.1 c h) (wf.2.1 c h)
    intro j
    simpa only [traceCell,dite_eq_right (show ¬24+c < 24 by omega),
      dite_eq_left (show 24+c < 27 by omega),Nat.add_sub_cancel_left] using cell ⟨24+c,by omega⟩ j
  change u = t
  generalize huq : u = u₁ at state aux ⊢
  cases u₁; cases t; congr

theorem reconstruct (a : Wire.PublicPayment) (D : Geometry M F G) (t : Trace24)
    (wf : Trace24WF t)
    (valid : IOP.Valid (Payment.Pin3.relation (Wire.statement a).statement D) (logical (raw t))) :
    Builder.input a D ⟨logical (raw t),valid⟩ = ⟨Builder.pub a,t⟩ := by
  have e : Builder.rows a D ⟨logical (raw t),valid⟩ = raw t := by
    funext c r
    simp only [Builder.rows,logical,Equiv.apply_symm_apply]
  rw [Builder.input,e,roundTrip t wf]

#print axioms roundTrip
#print axioms reconstruct
end V2.Coupling.R3.Witness
