import PublicRenderPublished
import PublicAttemptSampler
import V1PublicProtocol

/-! Recover the successful sampler and all control gates from publication.
These are pointwise implications; no law equality or support assumption is used. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open ManySpend.PublicSampler V1Close
open PTOP PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.T1AssemblyPivot PTOP.ComposeArithmetic22P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] publicJoint fieldDraw publicPublication publicTCReader
attribute [local irreducible] publicIssued PTOP.TypedSpecPivot.supportT

/-- Publication forces both a successful sample and an open control path. -/
theorem render_sample {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) (p : Pi)
    (h : render32 e g publish pc c r sampled = .inr (some p)) :
    e.prelude pc = none ∧ lateControl32 (Pi := Pi) e g pc c = none ∧
      ∃ y, sampled = some (some y) ∧ publish y r = p := by
  cases he : e.prelude pc with
  | some tag => simp [render32,he] at h
  | none =>
    refine ⟨rfl,?_⟩
    cases hs : sampled with
    | none => simp [render32,he,hs] at h
    | some y =>
      cases hl : lateControl32 (Pi := Pi) e g pc c with
      | some out =>
        have eq : out = .inr (some p) := by
          simpa only [render32,he,hs,Option.elim_none,Option.elim_some,hl,Option.getD_some] using h
        exact False.elim (lateControl_not_published e g pc c p (hl.trans (congrArg some eq)))
      | none =>
        refine ⟨rfl,?_⟩
        cases y with
        | none => simp [render32,he,hs,hl] at h
        | some y =>
          exact ⟨y,rfl,by simpa only [render32,he,hs,hl,Option.elim_none,Option.elim_some,
            Option.getD_none,Sum.inr.injEq,Option.some.injEq] using h⟩

/-- The successful control path records every public gate and allocation bit. -/
theorem lateControl_clear {PC C Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (pc : PC) (c : C) (h : lateControl32 (Pi := Pi) e g pc c = none) :
    g.extraMask9 c = true ∧ g.distinctCircles c = true ∧ e.weights pc = true ∧
    e.evaluation pc = true ∧ g.queryAccepted c = true ∧ g.traceGuard c = true ∧ g.guard4 c = true := by
  unfold lateControl32 at h
  split_ifs at h <;> simp_all

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} (P : PublicProtocol pivot F E)

/-- Extract the actual public sample used by a published attempt. -/
theorem published_sample {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : PVSim.Causal.Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint) (out : Pi × List (Bytes × State))
    (h : attemptDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv publish0 k seed = .inr (some out)) :
    publicJoint pivot P.g P.base P.words (protocolLayout P) P.tower seed.joint ≠ none ∧
    ∃ fields,
      fieldDraw pivot P.base (ConcreteSources.aSource P.base 10)
        (ConcreteSources2Pivot.bSource2 pivot P.g P.base (TraceModelP.elig pivot P.g) (TraceModelP.depR pivot P.g))
        P.terminal (ConcreteSources2Pivot.bTyped pivot P.g P.base (TraceModelP.elig pivot P.g) (TraceModelP.depR pivot P.g))
        (publicIssued P.g (canonicalRep22 P.base P.words P.tower) P.ext P.queryPoint P.foldPoint
          (publicTCReader seed.tc)) seed.fields = some fields ∧
      publicPublication P.g (canonicalRep22 P.base P.words P.tower) P.ext v publish0 pv
        (publicCoins pc k).1 (publicTCReader seed.tc) fields seed.tr = out := by
  unfold attemptDraw at h
  obtain ⟨_,_,fields,hs,hp⟩ := render_sample _ _ _ _ _ _ _ _ h
  unfold attemptSample at hs
  split at hs
  · cases hs
  · rename_i success
    simp only [Option.some.injEq] at hs
    refine ⟨success,fields,?_,?_⟩
    · exact hs
    · exact hp

end ManySpend.Cover
end
#print axioms ManySpend.Cover.render_sample
#print axioms ManySpend.Cover.lateControl_clear
#print axioms ManySpend.Cover.published_sample
