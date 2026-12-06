import CausalSemanticCode3

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge

/-- The final C1 event contains the received start answer. -/
def lastState3 (t : SRun) : State :=
  match t.events.getLast? with
  | some (.ordinary (.query _ v _ _ _)) => v
  | _ => zero

def call3 (x : Public) (h : History) (H : Hash) (n : Nat) (v : Semantic.Run) : JointCall SRun :=
  toCall x h H n ⟨v.coins,v.store,v.events,.Rejected .entropyZero⟩

/-- Literal reuse of the causal prelude and C1 programs by bind. -/
def honestCode3 {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) : Program Bytes State (JointCall SRun) :=
  let d := data seed
  bind (record (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)) fun r =>
    let p := r.2
    match p.outcome with
    | .Rejected why => .done (call3 x h (received r.1) p.trace.length
        ⟨d.coins,p.store,p.trace.map EEvent.read,.stopped (.prelude why)⟩)
    | .Accepted ready =>
      bind (treeCode x (input (nonceId d.coins.1) ready) 18) fun tree =>
      let prior := p.trace.map EEvent.read ++ tree.events.map
        (fun e => .structured (relocate p.trace.length e))
      bind (semanticCode x (nonceId d.coins.1) d.coins p.store ready (lastState3 tree)
        prior helper (Semantic.applyPadding padding) enc mask) fun v =>
      .done (call3 x h (received r.1) p.trace.length v)

def honestCodeGuarded3 {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) : Program Bytes State (JointCall SRun) :=
  if sourcePublicCheck x then honestCode3 data seed x h helper padding enc mask
    else .done (rejectedCall h)

theorem lastState3_run (x : Public) (H : Hash) (d : PModel.Input) (height : Nat) :
    lastState3 (PModel.run x H d height) =
      H (frameAddress x (.start (PModel.foldRow x H d height 0))) := by
  simp [lastState3,PModel.run,PModel.build_exact,PModel.events_exact]

#print axioms lastState3_run
end PVSim.Causal
end
