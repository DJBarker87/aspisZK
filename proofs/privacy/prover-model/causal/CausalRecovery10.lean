import CausalPrefixRecovery9

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Material recovery is a projection of the same retained prefix execution. -/
def materialOfPrefix10 (d : AttemptData) (x : Public)
    (p : Prelude.Result × Option Semantic.Run) : Option Material4 :=
  match p.1.outcome,p.2 with
  | .Accepted r,some v => match v.outcome with
    | .success s => some (restrictMaterial4 ⟨x,d.variant,d.witness,r,s⟩)
    | _ => none
  | _,_ => none

theorem prefixMaterial_projection10 (d : AttemptData) (x : Public)
    (rs : List (Bytes × State)) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    prefixMaterial4 d x rs helper padding enc mask =
      materialOfPrefix10 d x (prefixRun7 d x rs helper padding enc mask) := by
  unfold prefixMaterial4 prefixRun7
  dsimp only
  generalize (eval (received rs)
    (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 = p
  cases hp : p.outcome <;> simp only [materialOfPrefix10,hp]
  split <;> simp_all

/-- Replay and the material projection agree on ANY containing actual trace. -/
theorem prefix_recovery_in_trace10 {A : Type} (d : AttemptData) (x : Public)
    (H : Hash) (q : Program Bytes State A) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sub : ∀ av ∈ (eval H (prefixExecution9 d x helper padding enc mask)).1,
      av ∈ (eval H q).1) :
    prefixRun7 d x (eval H q).1 helper padding enc mask =
      (eval H (prefixExecution9 d x helper padding enc mask)).2 ∧
    prefixMaterial4 d x (eval H q).1 helper padding enc mask =
      materialOfPrefix10 d x (eval H (prefixExecution9 d x helper padding enc mask)).2 := by
  have he : prefixRun7 d x (eval H q).1 helper padding enc mask =
      (eval H (prefixExecution9 d x helper padding enc mask)).2 := by
    rw [prefixRun7_as_execution9]
    exact congrArg Prod.snd (received_subprogram9 H _ q sub)
  exact ⟨he,by rw [prefixMaterial_projection10,he]⟩

/-- Shape of the ORIGINAL prefix: acceptance requires successful entropy. -/
theorem prefix_accept_secrets10 (d : AttemptData) (x : Public) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (r : Ready)
    (hr : (eval H (prefixExecution9 d x helper padding enc mask)).2.1.outcome = .Accepted r) :
    ∃ sec, getSecrets d.coins d.available = .ok sec := by
  unfold prefixExecution9 at hr
  simp only [eval_bind,preludeCode_eval] at hr
  cases hs : getSecrets d.coins d.available with
  | ok sec => exact ⟨sec,rfl⟩
  | error os =>
    simp [prelude,hs,finiteResult,finiteOutcome,eval] at hr

/-- Every successful slice-4 result has BOTH arithmetic return carriers. -/
theorem suffix_success_shape10 {C : Type} (a : Arith4 C) (columns : C)
    (s : Semantic.Success) (x : Public) (H : Hash) (p : JointCall SRun)
    (hs : (eval H (suffixCode4 a columns s x p)).2.cut = .success) :
    ∃ sc circ, (eval H (suffixCode4 a columns s x p)).2.sumcheck = some sc ∧
      (eval H (suffixCode4 a columns s x p)).2.circle = some circ := by
  obtain ⟨o,_,he⟩ := suffixCode4_eval a columns s x H p
  rw [he] at hs ⊢
  cases hc : o.cut with
  | some why => simp [hc,finishSum4] at hs
  | none => simp [hc,finishCircle4]

/-- A suffix can never fabricate the prefix-cut tag. -/
theorem suffix_not_prefix10 {C : Type} (a : Arith4 C) (columns : C)
    (s : Semantic.Success) (x : Public) (H : Hash) (p : JointCall SRun) :
    (eval H (suffixCode4 a columns s x p)).2.cut ≠ .prefix := by
  obtain ⟨o,_,he⟩ := suffixCode4_eval a columns s x H p
  rw [he]
  cases hc : o.cut with
  | some why => simp [hc,finishSum4]
  | none => simp only [hc,finishCircle4]; split <;> simp

def OpeningComplete10 (o : OpeningResult6) : Prop :=
  ∃ g k a0 a1 qr rho, o.first = [g,k,a0] ∧ o.second = some a1 ∧
    o.queries = some qr ∧ o.rho = some rho

theorem opening_success_complete10 {C : Type} (a : Arith5 C) (m : Material5)
    (x : Public) (H : Hash) (v : Fin 256) (s : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (hs : (closedOpening6 a m x H v s attempt ctx seed).cut = .success) :
    OpeningComplete10 (closedOpening6 a m x H v s attempt ctx seed) := by
  unfold closedOpening6 at hs ⊢
  try dsimp only at hs ⊢
  split at hs
  · simp_all [emptyOpening6]
  · simp_all only [ite_false]
    try dsimp only at hs ⊢
    split at hs
    · simp_all
    · try simp_all only
      try dsimp only at hs ⊢
      split at hs
      · simp_all
      · try simp_all only
        try dsimp only at hs ⊢
        split at hs <;> simp_all [OpeningComplete10,emptyOpening6]

theorem complete_challenges10 (sem : Semantic.Success) (sc : SumResult4)
    (circ : CircleResult4) (op : OpeningResult6) (hc : OpeningComplete10 op) :
    ∃ c, challenges7 sem sc circ op = some c := by
  obtain ⟨g,k,a0,a1,qr,rho,hf,ha,hq,hr⟩ := hc
  simp [challenges7,hf,ha,hq,hr]

#print axioms opening_success_complete10
#print axioms complete_challenges10
#print axioms prefixMaterial_projection10
#print axioms prefix_recovery_in_trace10
#print axioms prefix_accept_secrets10
#print axioms suffix_success_shape10
#print axioms suffix_not_prefix10
end PVSim.Causal
end
