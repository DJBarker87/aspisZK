import AspisRRSalt149NoRead

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt149
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148
attribute [local instance] Classical.propDecidable

/-- Proof-only data used to score the actual observable event. Only the last
component is passed to the score's adversary-view argument. -/
abbrev Observation := Built × (Exit × View Bytes State Input)

def forcedBuild {Private : Type} (D : OrderedData Private) (m : Nat)
    (s : CallSeeds) (k : Nat) : Program Bytes State Built :=
  let p := D.privateInput m k
  bind (family D.P m s k 0 (D.pay m k p 0 [])) fun t0 =>
  bind (family D.P m s k 1 (D.pay m k p 1 [t0.tree.2])) fun t1 =>
  bind (receivedTranscript (D.transcript m k p t0.tree.2 t1.tree.2)) fun cs =>
  bind (family D.P m s k 2 (D.pay m k p 2 ([t0.tree.2,t1.tree.2] ++ cs))) fun t2 =>
  .done ⟨t0,t1,cs,t2⟩

/-- The forced build supplies event diagnostics for an unexecuted attempt too.
Those reads are proof-only; the last component is exactly the actual call's
published reply followed by the adversary's original program. -/
def observationProgram {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) : Program Bytes State Observation :=
  bind (forcedBuild D m.val (tapeOf s m.val) k.val) fun b =>
  bind (Round87.capture (enrichedCall D m.val (tapeOf s m.val))) fun c =>
  bind (Round87.capture (call D m.val (tapeOf s m.val))) fun plain =>
  bind (Round87.capture (post (reply D m.val (tapeOf s m.val) plain))) fun z =>
  .done (b,c.2.exit,z)

private theorem forced_build_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (H : Bytes → State) :
    (eval (RoundSalt147.installed D s v H)
      (forcedBuild D m.val (tapeOf s m.val) k.val)).2 = builtAt D v m k H := by
  simp only [forcedBuild, eval_bind, global_family D s distinct, global_transcript, eval, builtAt]

/-- Characteristic equation for all event diagnostics and the actual view. -/
theorem observation_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) :
    (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 =
      (builtAt D v m k H,
        (eval (RoundSalt147.installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit,
        afterCall D s v m H post) := by
  simp only [observationProgram, eval_bind, Round87.capture_eval, forced_build_at D s distinct,
    eval, afterCall, executedReply]

def dataGood {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (r : State)
    (d : Observation) : Prop :=
  (d.2.1 = .accepted k.val → ∀ j ∈ shown m.val k.val (rootsOf d.1) f, j ≠ i) ∧
    ¬ (derivAddress (inventoryData D) s (coordinate m k f i) ∈ d.2.2.1.map Prod.fst ∨
      (familyLeaf f (familyAt d.1 f).payload (saltsAt v m k f) i.val).address ∈
        d.2.2.1.map Prod.fst ∨
      (familyLeaf f (familyAt d.1 f).payload (Function.update (saltsAt v m k f) i r)
        i.val).address ∈ d.2.2.1.map Prod.fst)

def dataScore {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (r a : State)
    (score : State → View Bytes State Input → ℚ) (d : Observation) : ℚ :=
  if dataGood D shown s v m k f i r d then score a d.2.2 else 0

/-- No new semantic event is substituted: the data score is exactly the
accepted-only opening and three-input no-read score from M1'. -/
theorem data_score_actual {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r a : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    dataScore D shown s v m k f i r a score
      (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 =
      if observableGood D shown s v m k f i r H post then
        score a (afterCall D s v m H post) else 0 := by
  rw [observation_at D s distinct]
  rfl

#print axioms observation_at
#print axioms data_score_actual
end AspisRR.RoundSalt149
end
