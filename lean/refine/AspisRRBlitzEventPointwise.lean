import AspisRRBlitzEventCoverage

/-! Pointwise-family privacy permits tests chosen after the family. This is
postprocessing and finite-law averaging, not a new privacy or instance proof.
No privacy-lane modules are imported. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzEvent
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealAssemble
attribute [local instance] Classical.propDecidable

/-- Visible requests and context changes suffice to compute the intended honest
book once the hidden family is fixed. The execution reconstruction receipt below
must identify this scan with the diagnostic checked-true book. -/
def requestedStatements
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (family : Secrets) : Ctx → List (Seen Public Request Publication Q A Ctx) → List Public
  | _, [] => []
  | c, .called r :: tail =>
      if @decide (P.allowed c r) (P.allowedDecidable c r) then
        P.publicOf family c r :: requestedStatements P family c tail
      else requestedStatements P family c tail
  | _, .context c :: tail => requestedStatements P family c tail
  | c, _ :: tail => requestedStatements P family c tail

section Generic
variable {Family Draw Observation Reference : Type}

/-- A fixed-family comparison may be instantiated with a test depending on that
family. The reference is deterministic postprocessing of family and observation.
The law may itself depend on family, as it does in the concrete privacy theorem. -/
theorem pointwise_reference_postprocess
    (familyLaw : Family → HonestCall.Law Draw)
    (realObs simObs : Family → Draw → Observation)
    (reference : Family → Observation → Reference) (eps : ℚ)
    (hPrivacy : ∀ (f : Family) (test : Observation → Prop), distributionDistance
      ((familyLaw f).mass (fun d => test (realObs f d)))
      ((familyLaw f).mass (fun d => test (simObs f d))) ≤ eps)
    (f : Family) (test : Family → Reference → Prop) :
    (familyLaw f).mass (fun d => test f (reference f (realObs f d))) ≤
      (familyLaw f).mass (fun d => test f (reference f (simObs f d))) + eps := by
  have h := hPrivacy f (fun z => test f (reference f z))
  have hl := le_max_left
    ((familyLaw f).mass (fun d => test f (reference f (realObs f d))) -
      (familyLaw f).mass (fun d => test f (reference f (simObs f d))))
    ((familyLaw f).mass (fun d => test f (reference f (simObs f d))) -
      (familyLaw f).mass (fun d => test f (reference f (realObs f d))))
  unfold distributionDistance at h
  linarith

/-- Averaging a uniform pointwise bound preserves it. This statement specifies
the nested experiment explicitly; identifying an existing RR law with this
mixture is a separate law equality, not an inference from marginal privacy. -/
theorem pointwise_reference_average
    (mu : HonestCall.Law Family) (familyLaw : Family → HonestCall.Law Draw)
    (realObs simObs : Family → Draw → Observation)
    (reference : Family → Observation → Reference) (eps : ℚ)
    (hPrivacy : ∀ (f : Family) (test : Observation → Prop), distributionDistance
      ((familyLaw f).mass (fun d => test (realObs f d)))
      ((familyLaw f).mass (fun d => test (simObs f d))) ≤ eps)
    (test : Family → Reference → Prop) :
    mu.expect (fun f => (familyLaw f).mass (fun d => test f (reference f (realObs f d)))) ≤
      eps + mu.expect (fun f => (familyLaw f).mass (fun d => test f (reference f (simObs f d)))) := by
  apply expect_bound
  intro f
  have h := pointwise_reference_postprocess familyLaw realObs simObs reference eps hPrivacy f test
  linarith
end Generic

section Interface
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
  (ctx : Ctx) (law : HonestCall.Law (HonestCall.Draw Secrets Q A Seed))
  (C : Campaign Public Witness Request Publication Q A Ctx)

/-- Exact structural reconstruction receipt, separate from probability/security.
It is not claimed for arbitrary lists; checked fields in a fabricated list need
not agree with publicOf, allowed, or the visible request/context sequence. -/
def ReferenceReconstruction : Prop :=
  ∀ d, honestStatements (realLog RP E ctx C d) =
      requestedStatements RP.base d.family ctx (visible (realLog RP E ctx C d)) ∧
    honestStatements (simLog RP E ctx C d) =
      requestedStatements RP.base d.family ctx (visible (simLog RP E ctx C d))

/-- Family-dependent privacy plus structural reconstruction gives precisely the
reference transport consumed by contract_real_boundC. No new cryptographic loss. -/
theorem family_visible_reference_transport (eps : ℚ)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hRebuild : ReferenceReconstruction RP E ctx C) :
    ReferenceTransportFor RP E ctx law C eps := by
  intro test
  have h := hPrivacy (fun f z => test (requestedStatements RP.base f ctx z.2, z.2))
  have hr : law.mass (fun d => test
      (requestedStatements RP.base d.family ctx (visible (realLog RP E ctx C d)),
        visible (realLog RP E ctx C d))) =
      law.mass (fun d => test (referenceView (realLog RP E ctx C d))) := by
    apply mass_congr
    intro d
    rw [← (hRebuild d).1]
    rfl
  have hs : law.mass (fun d => test
      (requestedStatements RP.base d.family ctx (visible (simLog RP E ctx C d)),
        visible (simLog RP E ctx C d))) =
      law.mass (fun d => test (referenceView (simLog RP E ctx C d))) := by
    apply mass_congr
    intro d
    rw [← (hRebuild d).2]
    rfl
  change law.mass (fun d => test
      (requestedStatements RP.base d.family ctx (visible (realLog RP E ctx C d)),
        visible (realLog RP E ctx C d))) ≤
    law.mass (fun d => test
      (requestedStatements RP.base d.family ctx (visible (simLog RP E ctx C d)),
        visible (simLog RP E ctx C d))) + eps at h
  rw [hr, hs] at h
  exact h
end Interface

#check @requestedStatements
#check @ReferenceReconstruction
#check @pointwise_reference_postprocess
#check @pointwise_reference_average
#check @family_visible_reference_transport
#print axioms pointwise_reference_postprocess
#print axioms pointwise_reference_average
#print axioms family_visible_reference_transport
end AspisRR.BlitzEvent
