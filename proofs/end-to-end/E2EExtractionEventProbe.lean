import E2ETheoremB6

/-! Comparison at the extraction interface. Both predicates below inspect
the same accepted input, decoder, extractor coins and coupled table. The
comparison does not identify the simulated journal with a Rust execution. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.ExtractionEventProbe
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open HonestCall HonestCall.Rev2
open AspisRR.RealKSBridge AspisRR.RealAssemble AspisRR.RealDelivered
open AspisRR.RealStatement

variable {S W R C T U Seed Sample Sim : Type}

abbrev Journal (R C : Type) :=
  List (Entry AspisRR.Public R Input Bytes State C ⊕ Aux Bytes State)

abbrev ProviderI (S W R C T U Seed Sample Sim : Type) :=
  ProgProvider S AspisRR.Public W R Input Bytes State C T U Seed Sample Sim

/-- Use the statement of the submitted verifier input as the public projection. -/
def projectInput (P : ProviderI S W R C T U Seed Sample Sim) :=
  { P with base := { P.base with publicationStatement := Input.statement } }

/-- On a common table the F2 fresh failure is exactly node failure restricted
to parsed, fresh submissions. This comparison uses the same coins pointwise. -/
theorem fresh_iff (P : ProviderI S W R C T U Seed Sample Sim)
    (D : Decoder) (c : Coins) (J : Journal R C) :
    FreshFailureC (projectInput P) AspisRREnv.realSourceParser RelS (extF D c) J ↔
    ∃ pos j pub s,
      (entries J)[pos]? = some (.event (.submitted j pub true)) ∧
      AspisRREnv.realSourceParser.parse pub.statement = some s ∧
      s ∉ deliveredBook (projectInput P).base AspisRREnv.realSourceParser (visible (entries J)) ∧
      s ∉ ownBook (projectInput P).base AspisRREnv.realSourceParser ((entries J).take pos) ∧
      AspisRR.RoundKSC2.nodeFails D (cTbl J (pos+1), (pub, true)) c := by
  constructor
  · rintro ⟨pos, j, pub, s, he, hp, hd, ho, hn⟩
    refine ⟨pos, j, pub, s, he, hp, hd, ho, nodeFails_of D c _ pub true rfl ?_⟩
    cases hx : extF D c (cTbl J (pos+1)) pub with
    | none => rfl
    | some w => exact (hn ⟨w, hx, extF_valid D c _ pub w hx⟩).elim
  · rintro ⟨pos, j, pub, s, he, hp, hd, ho, hf⟩
    refine ⟨pos, j, pub, s, he, hp, hd, ho, ?_⟩
    rintro ⟨w, hw, _⟩
    have hn : extF D c (cTbl J (pos+1)) pub = none := hf.2
    rw [hn] at hw
    cases hw

open AspisBlitzRustConvW5 (callerImage)
open AspisRefine.Stage2 (EntryContext)

/-- On the real campaign, F1 uses the same extractor at the actual ghost
log. No freshness test or delivered-book exclusion occurs here. -/
theorem rust_iff (D : Decoder) (d : Input)
    (adv : AspisBlitzRustCampW2.Adversary Bytes State EntryContext)
    (k : Nat) (H : Bytes → State) (c : Coins) :
    CostK.BadExtractV D d adv k H c ↔
    ∃ r ∈ CostK.campaignRunsV D d adv k H,
      r.reply = true ∧
      ¬ ∃ w, extF D c r.log (callerImage d r.context) = some w ∧
        RelS (callerImage d r.context).statement w := by
  constructor
  · rintro ⟨r, hr, hf⟩
    have hv : r.reply = true := hf.1
    refine ⟨r, hr, hv, ?_⟩
    have hn := hf.2
    unfold AspisBlitzRustEmb.rustRunView at hn
    rw [hv] at hn
    change extF D c r.log (callerImage d r.context) = none at hn
    rintro ⟨w, hw, _⟩
    rw [hn] at hw
    cases hw
  · rintro ⟨r, hr, hv, hn⟩
    refine ⟨r, hr, nodeFails_of D c r.log (callerImage d r.context) _ hv ?_⟩
    cases hx : extF D c r.log (callerImage d r.context) with
    | none => rfl
    | some w => exact (hn ⟨w, hx, extF_valid D c _ _ w hx⟩).elim

/-- An arbitrary recorded verdict need not respect the parser. This synthetic
record separates the two predicates on journals. The verifier rejects the
empty statement, so the record supplies no reachable campaign example. -/
theorem node_without_fresh (P : ProviderI S W R C T U Seed Sample Sim)
    (D : Decoder) (c : Coins) :
    ∃ (J : Journal R C) (pub : Input),
      (entries J)[0]? = some (.event (.submitted 0 pub true)) ∧
      AspisRR.RoundKSC2.nodeFails D (cTbl J 1, (pub, true)) c ∧
      ¬ FreshFailureC (projectInput P) AspisRREnv.realSourceParser RelS (extF D c) J := by
  let pub : Input := ⟨⟨[], by decide, 0⟩, fun _ => .payload ⟨[], by decide⟩, []⟩
  let J : Journal R C := [.inl (.event (.submitted 0 pub true))]
  have hp : SemanticPublicWire.parsePublic pub.statement.pubBytes = none := by
    unfold SemanticPublicWire.parsePublic
    exact ite_eq_left (by decide)
  refine ⟨J, pub, rfl, nodeFails_of D c _ pub true rfl ?_, ?_⟩
  · unfold extF AspisRR.RoundKS83.extractWords
    rw [hp, Option.bind_none]
  · intro hf
    obtain ⟨pos, j, p, s, he, hparse, _⟩ := (fresh_iff P D c J).mp hf
    cases pos with
    | succ n => simp [J, entries] at he
    | zero =>
      change some (Entry.event (Event.submitted 0 pub true) : Entry AspisRR.Public R Input Bytes State C) =
        some (.event (.submitted j p true)) at he
      cases he
      change SemanticPublicWire.parsePublic pub.statement.pubBytes = some s at hparse
      rw [hp] at hparse
      cases hparse

#print axioms rust_iff
#print axioms fresh_iff
#print axioms node_without_fresh
end AspisE2E.ExtractionEventProbe
