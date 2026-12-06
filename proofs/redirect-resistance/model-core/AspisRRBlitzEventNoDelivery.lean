import AspisRRBlitzEventPartition
import AspisRRBlitzEventTheftBound

/-! No-delivery corollary in the fresh-oracle, public-data-only theft experiment.
The diagnostic log may retain hidden honest calls, but is NOT given to A.
Structural parser/submission/target receipts below connect it to the concrete
verifier runs. Identifying an arbitrary RR Draw law/execution with this
experiment remains a separate system obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzEvent
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14 AspisRR.RoundKSC2
open Theft
attribute [local instance] Classical.propDecidable

variable {Secrets Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement : Type}
variable (P : HonestCall.Provider Secrets RawCutProverCompiler.Public Witness Request Publication
  Q A Ctx Store SimStore Seed Sample SimSample)
  (V : PublicParser RawCutProverCompiler.Public Statement Digest)

/-- Structural projection: every accepted publication in the diagnostic log
is one of the actual concrete verifier runs, with identical public bytes.
This says nothing about freshness, contact, extraction, or success probability. -/
def AcceptedRunProjection (L : List (Entry RawCutProverCompiler.Public Request Publication Q A Ctx))
    (runs : List RunView) : Prop :=
  ∀ pub, Seen.verdict pub true ∈ visible L →
    ∃ r ∈ runs, (view r).2.2 = true ∧ (view r).2.1.1 = P.publicationStatement pub

/-- A concrete one-input parser receipt; no assumption of security. -/
def SingleInputParser : Prop :=
  ∀ x s, V.parse x = some s → ∃ dec,
    SemanticPublicWire.parsePublic x.pubBytes = some dec ∧ V.nullifiers s = [dec.nullifier]

/-- Every active honest nullifier in the log belongs to the supplied note family. -/
def HonestTargetProjection (L : List (Entry RawCutProverCompiler.Public Request Publication Q A Ctx))
    (ts : List Digest) : Prop :=
  ∀ u ∈ honestBook V L, ∀ nf ∈ V.nullifiers u, nf ∈ ts

/-- This inclusion does not need freshness or non-delivery: theft protects the
larger accepted-contact event. The observation restriction enters the experiment. -/
theorem contract_to_theft
    (L : List (Entry RawCutProverCompiler.Public Request Publication Q A Ctx))
    (runs : List RunView) (ts : List Digest)
    (hp : SingleInputParser V) (hr : AcceptedRunProjection P L runs)
    (ht : HonestTargetProjection V L ts) :
    RedirectContract P V L → Theft.Theft ts runs := by
  rintro ⟨k, pub, s, hk, hs, _, u, hu, nf, hnf, hnu⟩
  obtain ⟨r, hmem, ha, heq⟩ := hr pub (List.mem_of_getElem? hk)
  obtain ⟨dec, hdec, hn⟩ := hp _ _ hs
  have hnf' : nf = dec.nullifier := by simpa only [hn, List.mem_singleton] using hnf
  refine ⟨r, hmem, ha, dec, ?_, ?_⟩
  · unfold parsed
    rw [heq]
    exact hdec
  · rw [← hnf']
    exact ht u hu nf hnu

/-- The actual corollary: withholding adds no probability loss once the
execution is in the theft experiment and the structural projections hold. -/
theorem no_delivery_theft_bound
    (D : LiteralByteProtocol.Decoder) (adv : Adv) (k q : Nat) (ts : List Digest)
    (logOf : List RunView → List (Entry RawCutProverCompiler.Public Request Publication Q A Ctx))
    (hp : SingleInputParser V)
    (hr : ∀ runs, AcceptedRunProjection P (logOf runs) runs)
    (ht : ∀ runs, HonestTargetProjection V (logOf runs) ts)
    (hadv : ∀ H : Bytes → State,
      advReads D (decision separatedNode) adv H k [] [] ≤ q) :
    lazyMean (Theft.experiment D adv k) emptyTable
      (fun z => indicator (NoDelivery (logOf z.2) ∧ RedirectWithheldOnly P V (logOf z.2))) ≤
      ((q : ℚ) + (k : ℚ)) / 2^100 +
      fixedAdv D adv k (fun runs coins => ListOW ts (candidates D runs coins)) := by
  apply le_trans _ (fixed_list_theft D adv k q ts hadv)
  unfold fixedTheft
  apply lazyMean_mono
  intro z
  apply indicator_mono
  rintro ⟨hn, hw⟩
  exact contract_to_theft P V (logOf z.2) z.2 ts hp (hr _) (ht _)
    ((no_delivery_contract_iff P V _ hn).mpr hw)

/-- Finite-law lifting over independently chosen honest outcomes. -/
theorem expect_bound {Ω : Type} (μ : HonestCall.Law Ω) (f g : Ω → ℚ) (eps : ℚ)
    (h : ∀ x, f x ≤ eps + g x) : μ.expect f ≤ eps + μ.expect g := by
  have aux : ∀ ws : List (Ω × ℚ), (∀ z ∈ ws, 0 ≤ z.2) →
      (ws.map fun z => z.2 * f z.1).sum ≤
        (ws.map Prod.snd).sum * eps + (ws.map fun z => z.2 * g z.1).sum := by
    intro ws
    induction ws with
    | nil => intro _; simp
    | cons z ws ih =>
      intro hn
      have hi := ih (fun y hy => hn y (List.mem_cons_of_mem z hy))
      have hz := mul_le_mul_of_nonneg_left (h z.1) (hn z (List.mem_cons_self))
      simp only [List.map_cons, List.sum_cons]
      nlinarith
  simpa only [μ.normalized, one_mul, HonestCall.Law.expect] using aux μ.weights μ.nonnegative

/-- Honest notes and disclosure are fixed by the game designer before the fresh
oracle. A receives only `publicOf (notes x)`, never x or logOf. Requests can be
encoded in the public-data adversary; the real Campaign embedding is not assumed. -/
theorem no_delivery_campaign_theft {Ω PublicData : Type}
    (μ : HonestCall.Law Ω) (notes : Ω → List HonestNote)
    (publicOf : List HonestNote → PublicData) (D : LiteralByteProtocol.Decoder)
    (adv : PublicData → Adv) (k q : Nat)
    (logOf : Ω → List RunView → List (Entry RawCutProverCompiler.Public Request Publication Q A Ctx))
    (hp : SingleInputParser V)
    (hr : ∀ x runs, AcceptedRunProjection P (logOf x runs) runs)
    (ht : ∀ x runs, HonestTargetProjection V (logOf x runs) (targets (notes x)))
    (hadv : ∀ x H, advReads D (decision separatedNode) (adv (publicOf (notes x))) H k [] [] ≤ q) :
    μ.expect (fun x => lazyMean (Theft.experiment D (adv (publicOf (notes x))) k) emptyTable
      (fun z => indicator (NoDelivery (logOf x z.2) ∧ RedirectWithheldOnly P V (logOf x z.2)))) ≤
      ((q : ℚ) + (k : ℚ)) / 2^100 +
      μ.expect (fun x => fixedAdv D (adv (publicOf (notes x))) k
        (fun runs coins => ListOW (targets (notes x)) (candidates D runs coins))) := by
  apply expect_bound
  intro x
  exact no_delivery_theft_bound P V D (adv (publicOf (notes x))) k q (targets (notes x))
    (logOf x) hp (hr x) (ht x) (hadv x)

/-- Exact remaining experiment identification for an actual no-delivery
Campaign. The arbitrary RR law is not automatically the theft law. This asks
for joint reference/visible distributions, NOT the desired security bound.
It is a named residual, not a hypothesis of the proved corollary above. -/
def NoDeliveryExperimentBridge {Ω PublicData : Type}
    (RP : ProgProvider Secrets RawCutProverCompiler.Public Witness Request Publication
      Q A Ctx Store SimStore Seed Sample SimSample) [DecidableEq Q]
    (E : Environment RawCutProverCompiler.Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (law : HonestCall.Law (Draw Secrets Q A Seed))
    (C : Campaign RawCutProverCompiler.Public Witness Request Publication Q A Ctx)
    (μ : HonestCall.Law Ω) (notes : Ω → List HonestNote)
    (publicOf : List HonestNote → PublicData) (D : LiteralByteProtocol.Decoder)
    (adv : PublicData → Adv) (k : Nat)
    (logOf : Ω → List RunView → List (Entry RawCutProverCompiler.Public Request Publication Q A Ctx)) : Prop :=
  ∀ test : List RawCutProverCompiler.Public ×
      List (Seen RawCutProverCompiler.Public Request Publication Q A Ctx) → Prop,
    law.mass (fun d => test (referenceView (realLog RP E ctx C d))) =
      μ.expect (fun x => lazyMean (Theft.experiment D (adv (publicOf (notes x))) k) emptyTable
        (fun z => indicator (test (referenceView (logOf x z.2)))))

#check @NoDeliveryExperimentBridge
#check @contract_to_theft
#check @no_delivery_theft_bound
#check @no_delivery_campaign_theft
#print axioms contract_to_theft
#print axioms no_delivery_theft_bound
#print axioms expect_bound
#print axioms no_delivery_campaign_theft
#print OraclePortStoredExperimentC4.Input
end AspisRR.BlitzEvent
end
