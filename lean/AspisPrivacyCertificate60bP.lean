import AspisPrivacyCertificate60aP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate60b.lean (sha256 2634cd098736b29a): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Oracle-relative factorization and its decoder consumer. The evaluator
parameter is explicit: no concrete replay identification is asserted here. -/
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate60bP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59qP
open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate39P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048

/-- The table belonging to the run, including the shared table. -/
def runTable60 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) : Bytes → State :=
  hashOf38 (sourceShared35 s store) (enc38 s store) sigma G.g

/-- ADDED named premise `factor`: oracle-relative readback. `replay` is an
explicit evaluator parameter, still to be instantiated by the complete replay;
its nonce argument is the public nonce already present in Obs51. Its table
argument is the actual run table, not a publication-only choice. -/
def OracleFactor60 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (replay : Publication → State → (Bytes → State) → ExtObs59) : Prop :=
  ∀ (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) (k : Nat) (p : Publication),
    G.g.out.outcome = .published k p →
      runObs59 s store sigma rho G = some (replay p (s.data k).coins.1 (runTable60 G))

/-- The decoder consumer needs only oracle-relative factorization and actual
run readback. ADDED premises: `factor` and `readback`, both named. -/
theorem decoder_event_of_oracle_readback60 {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (replay : Publication → State → (Bytes → State) → ExtObs59)
    (factor : OracleFactor60 s store replay)
    (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) (readback : RunReadback59 s store sigma rho G)
    (k : Nat) (p : Publication) (hp : G.g.out.outcome = .published k p)
    (shared : Bytes → Prop) (a : Bytes) (b : State)
    (hd : detOfLog39 shared (replay p (s.data k).coins.1 (runTable60 G)).2 a = some b) :
    ¬ shared a ∧ ∃ ev ∈ G.g.evs, ev.ra.2 = a ∧ ev.val = b := by
  exact decoder_event_of_readback59 s store sigma rho G readback
    (replay p (s.data k).coins.1 (runTable60 G)) (factor sigma rho G k p hp) shared a b hd

#print axioms decoder_event_of_oracle_readback60
end PTOP.AspisPrivacyCertificate60bP
