import Provenance
import AspisDigTransport
import AspisHonestPublic
import AspisHonestDecisionAssembly
import AspisRRKS23Auth

/-! COMPLETENESS, round 1 at the v2 pin (30 November 2026). Statement only, plus the
parse-independent decision lemmas below. Status: target not yet established.

The verifier is the one the soundness campaign runs: its accept bit is
`AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision AspisRR.RoundKS23.node) input`
(`AspisRR.RoundKS2.camp` runs `HitMass.original D d`, and `AspisRR.RoundKSC2.nodeCampaignWin`
instantiates `d` with `decision separatedNode`, which is `decision RoundKS23.node`, `separated_eq_node`).
The event producer, refusal annotation and byte output are named parameters, as on 17 November; none
has a concrete instance. `SemanticPublicWire.parsePublic` is named, not unfolded: the soundness lead
is switching its content in place to the v2 public bytes (1596/1600), so every use of it is
"after the switch". -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- The soundness experiment's accept bit for a submitted input, at the node the campaign theorem uses. -/
def AcceptsAt (node : AspisRR.RoundKS14.Node) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (input : Input) : Prop :=
  (eval H (AspisR33.HitMass.verifier D (AspisRR.RoundKS14.decision node) input)).2 = true

/-- Acceptance at the release node layout (item 29: tag byte 0xFF, 66-byte node input). -/
abbrev Accepts := AcceptsAt AspisRR.RoundKS23.node

theorem separated_eq_node : AspisRR.RoundKS14.separatedNode = AspisRR.RoundKS23.node := rfl

/-- The old accept bit is the same predicate at the old node (so nothing earlier is silently reused). -/
theorem acceptsAt_old (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) :
    AcceptsAt AspisRR.RoundKS14.oldNode D H i ↔ AspisRefine.Transport.ModelAccepts D H i := by
  unfold AcceptsAt AspisRefine.Transport.ModelAccepts
  rw [AspisRR.RoundKS14.decision_old]

/-- The predicate is the verdict of the campaign's per-submission run `HitMass.original`. -/
theorem verdict_is_accepts (node : AspisRR.RoundKS14.Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) :
    (eval H (AspisR33.HitMass.original D (AspisRR.RoundKS14.decision node) P)).2.2 = true ↔
      AcceptsAt node D H (eval H P).2 := by
  simp only [AspisR33.HitMass.original, eval_bind, eval, AcceptsAt]

/-- Parse-independent decision lemma at an arbitrary node: the node-dependent part of the decision
is `mergedAll node`; guard, parse, query decode and arithmetic are hypotheses, exactly as in
`HonestDecisionAssembly.forward` (which is this statement at `oldNode`). -/
theorem decision_forward_node (node : AspisRR.RoundKS14.Node) (H : Bytes → State) (stored : Bytes)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hg : OraclePortAdmission.Guard (AspisOneTx.take33 tr)) (hl : tr.rounds.length = 40)
    (hp : AspisOneTx.parseReachedS stored tr = some p)
    (hq : queries (AspisOneTx.take33 tr) = some q)
    (hm : (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 = true)
    (hi : input p q (AspisOneTx.take33 tr) = some i)
    (hv : AspisR33.verifySR33 (typedRows p q tr) i = true) :
    (eval H (AspisRR.RoundKS14.decision node stored tr m)).2 = true := by
  rw [AspisRR.RoundKS14.decision, ite_eq_left (And.intro hg hl), hp, hq, eval_bind]
  change (eval H (AspisRR.RoundKS14.mergedAll node p q)).2 && AspisR33.arithmeticSR33 p q tr = true
  rw [hm, Bool.true_and, AspisR33.arithmeticSR33, hi]
  exact hv

/-- Canonical base-q encoding of QM31, q=(2^31-1)^4; not a 256-bit state. -/
abbrev Challenge := Fin ((2^31-1)^4)

/-- One reached pole cut per attempt, in order. Compilation is an opaque compilation identifier. -/
structure Attempt (Compilation : Type) where
  compilation : Compilation
  lambda : Challenge
  chi : Challenge

/-- The 1088 bound is per compilation and lambda, never a global chi set. -/
def RefusalBound {C : Type} (refusing : C → Challenge → Finset Challenge) : Prop :=
  ∀ c lambda, (refusing c lambda).card ≤ 1088

/-- Refusal event: a reached pole cut, no attempt, more than eight attempts, or bottom at eight.
No acceptance test, parser success or verifier equation defines it. -/
def Failure {C : Type} (refusing : C → Challenge → Finset Challenge)
    (attempts : List (Attempt C)) (reply : AspisRR.Reply) : Prop :=
  (∃ a ∈ attempts, a.chi ∈ refusing a.compilation a.lambda) ∨
  attempts = [] ∨ 8 < attempts.length ∨ (attempts.length = 8 ∧ reply = none)

/-- Byte output of the model prover: public data, coins, structured events; no witness, no oracle. -/
abbrev ByteOutput := AspisRR.Public → Bytes → List SEvent → AspisRR.Reply

def output (byteOutput : ByteOutput) (pub : AspisRR.Public) (r : SRun) : AspisRR.Reply :=
  byteOutput pub r.coins r.events

/-- The causal honest provider (data only; no validity or acceptance field). -/
abbrev HonestEvents := AspisRR.Public → AspisRR.Witness → Bytes → Program Bytes State SRun

def Prove_h (honestEvents : HonestEvents) (byteOutput : ByteOutput)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes)
    (H : Bytes → State) : AspisRR.Reply :=
  output byteOutput pub (eval H (honestEvents pub w coins)).2

/-- Output obligations of the interface (separate from completeness; none assumes acceptance). -/
def OutputProperties (honestEvents : HonestEvents) (byteOutput : ByteOutput) : Prop :=
  (∀ pub r s, r.erase = s.erase → output byteOutput pub r = output byteOutput pub s) ∧
  (∀ pub w coins H,
    let r := (eval H (honestEvents pub w coins)).2
    output byteOutput pub r = r.result ∧
    ∀ i, output byteOutput pub r = some i → i.statement = pub ∧
      ∃ p, AspisOneTx.parseSummed i.stored = some p)

/-- Provider coherence: coins, the actual oracle log and the reached-attempt count are preserved. -/
def ProviderProperties {C : Type} (honestEvents : HonestEvents)
    (audit : SRun → List (Attempt C)) : Prop :=
  ∀ pub w coins H,
    let executed := eval H (honestEvents pub w coins)
    let r := executed.2
    r.coins = coins ∧
    (PVSim.Round23.execute pub PVSim.Round23.Provenance.empty.history r.erase).log = executed.1 ∧
    (audit r).length = (PVSim.Round23.attempts r.erase.events).length

/-- THE TARGET (a Prop, no proof). For every relation instance (x, w), every public record carrying
the canonical tag and the bytes of x, every total oracle H and every coin tape outside the refusal
event, the model prover publishes a proof and the model verifier of the soundness campaign accepts it.
The existential requires publication as well as acceptance. -/
def Completeness {C : Type} (D : LiteralByteProtocol.Decoder)
    (honestEvents : HonestEvents) (byteOutput : ByteOutput)
    (audit : SRun → List (Attempt C))
    (refusing : C → Challenge → Finset Challenge) : Prop :=
  ∀ (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (pub : AspisRR.Public),
    pub.tag = 2 →
    SemanticPublicWire.parsePublic pub.pubBytes = some x →
    SpendRelation.Rspend x w →
    ∀ (H : Bytes → State) (coins : Bytes),
      let run := (eval H (honestEvents pub w coins)).2
      ¬ Failure refusing (audit run) run.result →
      ∃ input, Prove_h honestEvents byteOutput pub w coins H = some input ∧
        Accepts D H input

theorem pole_violator {C : Type} (refusing : C → Challenge → Finset Challenge)
    (a : Attempt C) (hit : a.chi ∈ refusing a.compilation a.lambda)
    (reply : AspisRR.Reply) : Failure refusing [a] reply :=
  Or.inl ⟨a, List.mem_singleton_self a, hit⟩

theorem cap_violator {C : Type} (refusing : C → Challenge → Finset Challenge)
    (a : Attempt C) : Failure refusing (List.replicate 8 a) none :=
  Or.inr (Or.inr (Or.inr ⟨List.length_replicate, rfl⟩))

theorem off_pole_allowed {C : Type} (refusing : C → Challenge → Finset Challenge)
    (a : Attempt C) (miss : a.chi ∉ refusing a.compilation a.lambda)
    (reply : AspisRR.Reply) : ¬ Failure refusing [a] reply := by
  simp only [Failure, List.mem_singleton, exists_eq_left, List.cons_ne_nil,
    List.length_singleton, Nat.reduceLT, Nat.reduceEqDiff, false_and, or_false]
  exact miss

#print Completeness
#print axioms separated_eq_node
#print axioms acceptsAt_old
#print axioms verdict_is_accepts
#print axioms decision_forward_node
#print axioms pole_violator
#print axioms cap_violator
#print axioms off_pole_allowed
end AspisRefine.CompleteV2
end
