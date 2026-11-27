import CausalPackedTrees11

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
attribute [local instance] Classical.propDecidable

theorem published_prefix_shape11 (pass : PublicChallenges7 → Bool) (d : AttemptData)
    (x : Public) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (rs : List (Bytes × State)) (o : Result6) (pub : Publication)
    (hp : (finishAttempt7 pass d x helper padding enc mask rs o).outcome = .published pub) :
    ∃ r v sem, (prefixRun7 d x rs helper padding enc mask).1.outcome = .Accepted r ∧
      (prefixRun7 d x rs helper padding enc mask).2 = some v ∧ v.outcome = .success sem := by
  unfold finishAttempt7 at hp
  generalize he : prefixRun7 d x rs helper padding enc mask = p at hp ⊢
  rcases p with ⟨p,op⟩
  dsimp only at hp ⊢
  cases ho : p.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure7] at hp
  | Accepted r =>
    cases hv : op with
    | none => simp [ho,hv] at hp
    | some v =>
      cases hs : v.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hv,hs,semanticFailure7,preludeFailure7] at hp
        | helper why => cases why <;> simp [ho,hv,hs,semanticFailure7] at hp
        | padding => simp [ho,hv,hs,semanticFailure7] at hp
        | helperLength => simp [ho,hv,hs,semanticFailure7] at hp
        | helperSum => simp [ho,hv,hs,semanticFailure7] at hp
      | success sem => exact ⟨r,v,sem,rfl,rfl,hs⟩

def preludeRun11 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :=
  eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)

def semanticRun11 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) (r : Ready) :=
  let p := preludeRun11 H s d
  let tr := (eval H (treeCode s.publicInput (input (nonceId d.coins.1) r) 18)).2
  eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins p.2.store r (lastState3 tr)
    (p.2.trace.map EEvent.read ++ tr.events.map (fun e => .structured (relocate p.2.trace.length e)))
    s.helper (Semantic.applyPadding s.padding) s.encodeC2 s.maskSum)

/-- The success premise is the actual publishing outcome, not supplied tree data. -/
theorem actual_published_prefix11 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (pub : Publication)
    (hp : let r := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)
      (finishAttempt7 s.pass d s.publicInput s.helper s.padding s.encodeC2 s.maskSum r.1 r.2).outcome = .published pub) :
    ∃ r sem, (preludeRun11 H s d).2.outcome = .Accepted r ∧
      (semanticRun11 H s d r).2.outcome = .success sem := by
  obtain ⟨r,v,sem,ha,hv,hs⟩ := published_prefix_shape11 _ _ _ _ _ _ _ _ _ _ hp
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper s.padding
    s.encodeC2 s.maskSum s.arith4 s.arith5
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun11 H s d).2.outcome with
  | Rejected why =>
    simp only [preludeRun11] at ho
    simp [ho,eval] at ha
  | Accepted ready =>
    have hacc := ho
    simp only [preludeRun11] at hacc
    simp only [hacc,eval_bind,eval] at hv
    have he : (semanticRun11 H s d ready).2 = v := Option.some.inj hv
    exact ⟨ready,sem,rfl,by rw [he]; exact hs⟩

#print axioms published_prefix_shape11
#print axioms actual_published_prefix11
end PVSim.Causal
end
