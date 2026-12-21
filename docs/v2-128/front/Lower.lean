import front.Assemble

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}


def stage (ph : Phase) : Program α → (α → Front h k) → Front h k
  | .done a, f => f a
  | .ask s m next, f => .permute ph .outside s m fun y => stage ph (next y) f

def emit (ph : Phase) : Trace → Front h k → Front h k
  | [], tail => tail
  | (b,d)::xs, tail => .sha ph .outside b d fun _ => emit ph xs tail

open RunsMeter (start)

theorem stage_setup (a : Program α) (f : α → Front h k) :
    start (stage .setup a f) =
      let r := start (f (eval a).1)
      {r with setup := calls k (eval a).2 ++ r.setup} := by
  induction a with
  | done => rfl
  | ask s m next ih =>
    simp only [stage,start,eval_block,ih,RunsMeter.record,eval,calls,List.replicate_succ,List.cons_append]

theorem stage_batch (a : Program α) (f : α → Front h k) :
    start (stage .batch a f) =
      let r := start (f (eval a).1)
      {r with batch := calls k (eval a).2 ++ r.batch} := by
  induction a with
  | done => rfl
  | ask s m next ih =>
    simp only [stage,start,eval_block,ih,RunsMeter.record,eval,calls,List.replicate_succ,List.cons_append]


theorem emit_caller (tr : Trace) (tail : Front h k) :
    start (emit .caller tr tail) =
      let r := start tail
      {r with caller := transcript k tr ++ r.caller} := by
  induction tr with
  | nil => rfl
  | cons a xs ih =>
    cases a
    simp only [emit,start,RunsMeter.record,ih,transcript,List.map_cons,List.cons_append]

theorem emit_sim (tr : Trace) (tail : Front h k) :
    start (emit .sim tr tail) =
      let r := start tail
      {r with sim := transcript k tr ++ r.sim} := by
  induction tr with
  | nil => rfl
  | cons a xs ih =>
    cases a
    simp only [emit,start,RunsMeter.record,ih,transcript,List.map_cons,List.cons_append]

variable [Fintype I] (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g)
    (s : Source h I) (z : Redirect3.Sample h n r)

/-- Projection to the original Front interface. That interface forgets the
target table, which invoke retains for the subsequent search. -/
def program : Front h k :=
  stage .setup (menu g W s.outs z.1) fun m =>
  let b := clientPlan g z.1 m.2.2
  let sim := simulate b z.2
  let v := (sim.1.tr_ask,sim.1.qs)
  let enabled := allowed m.2.2
  emit .caller v.1 <| emit .sim sim.2 <|
  stage .batch (batch b sim.1 enabled (s.saved z.1)) fun e =>
  stage .setup (walk checkDeposit (p.deposits z.1 v)) fun ds =>
  let a := combine g p (owned m.2.1 (s.inventory z.1 v)) z.1 v enabled e ds
  stage .setup (gather z.1 m.1 a.wanted) fun _ => .ready a

theorem projection : start (program g W p s z) = (runFront g W p s z).receipt := by
  simp only [program,stage_setup,emit_caller,emit_sim,stage_batch,start,runFront,
    split_calls,List.append_nil,List.append_assoc]

theorem noErasure (ok : Agree g W s) (pos : 0 < h) (a : Frame h k) :
    start (program g W p s z) ≠ start (.ready a) := by
  intro eq
  have test := congrArg (fun x => Work.charge x.setup) eq
  simp only [projection,front_eq g W p s ok,expected,price_calls,start,setup] at test
  change _ = 0 at test
  omega

#print axioms stage_setup
#print axioms stage_batch
#print axioms emit_caller
#print axioms emit_sim
#print axioms projection
#print axioms noErasure
end V2Model.D1Route.Concrete
