import CausalSumcheck4

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude

structure CircleResult4 where
  state : State
  records : List Bytes
  rows : List Row4
  z0 : Circle4
  z1 : Circle4
  equalPoints : Bool
  nextRow : Nat

def circleCode {C : Type} (a : Arith4 C) (columns : C) (x : Public) (c : Cursor4) :
    Program Bytes State CircleResult4 :=
  let p0 := (a.encodeClaims (a.claimsRecord columns c.alpha)).1
  bind (rowCode4 x c.state 25 4 p0) fun u =>
  let z0 := circleSample4 false u.squeezed
  let p1 := (a.encodeEndpoint (a.endpointRecord columns z0)).1
  bind (rowCode4 x u.advanced 26 5 p1) fun v =>
  let z1 := circleSample4 true v.squeezed
  .done ⟨v.advanced,c.records ++ [framed4 4 p0,framed4 5 p1],
    [u,v],z0,z1,decide (z0=z1),27⟩

/-- Both branches, including EqualCirclePoints, retain all six reads and
both appended records. Row 26 depends on the received row-25 squeeze. -/
theorem circleCode_eval {C : Type} (a : Arith4 C) (columns : C) (x : Public) (H : Hash)
    (c : Cursor4) :
    let p0 := (a.encodeClaims (a.claimsRecord columns c.alpha)).1
    let u := rowAnswers4 x H c.state 25 4 p0
    let z0 := circleSample4 false u.squeezed
    let p1 := (a.encodeEndpoint (a.endpointRecord columns z0)).1
    let v := rowAnswers4 x H u.advanced 26 5 p1
    let z1 := circleSample4 true v.squeezed
    eval H (circleCode a columns x c) =
      (u.reads x ++ v.reads x,
       ⟨v.advanced,c.records ++ [framed4 4 p0,framed4 5 p1],
         [u,v],z0,z1,decide (z0=z1),27⟩) := by
  simp [circleCode,eval_bind,rowCode4_eval,eval]

theorem circleCode_readback {C : Type} (a : Arith4 C) (columns : C) (x : Public) (H : Hash)
    (c : Cursor4) :
    let o := (eval H (circleCode a columns x c)).2
    o.z0 = circleSample4 false (((o.rows[0]?).map Row4.squeezed).getD zero) ∧
    o.z1 = circleSample4 true (((o.rows[1]?).map Row4.squeezed).getD zero) ∧ o.nextRow = 27 := by
  simp [circleCode_eval]

theorem circleCode_slots {C : Type} (a : Arith4 C) (columns : C) (x : Public) (H : Hash)
    (c : Cursor4) : (eval H (circleCode a columns x c)).1.length = 6 := by
  simp [circleCode_eval,Row4.reads]

#print axioms circleCode_eval
#print axioms circleCode_readback
#print axioms circleCode_slots
end PVSim.Causal
end
