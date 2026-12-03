import AspisProgBadBound

/-! Item 1 (prefixFootprint), Aspis part.
(a) Every replay patch list of the public draw has at most 1437 entries
(`replayLogX_length`: 115 transcript + 3*22 leaves + 22*57 path entries + 2 head frames),
for EVERY tape; the shape facts (22 openings, 18 siblings per path) are structural in
`openingsOf50`.
(b) The Aspis provider's `pcheckedCall` programs at most 1437 points per call in both worlds.
(c) The footprint of the final oracle state of the seek is at most
bnd + calls * 1437 for a CBounded campaign. -/
noncomputable section
open Classical

namespace ManySpend.PublicSampler
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
open PTOP.AspisPrivacyCertificate62

section Gen
variable {F E Pi : Type} [Field F] [Field E] [Fintype F]

/-- The replay list of any public publication has exactly 1437 entries. -/
theorem publicPublication_replay_length
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (v : PublicView) (publish0 : PVSim.Causal.Publication → Pi) (pv nonce : State)
    (tc : Reader40) (fields : URecord F 22 × V F E 10 64 22)
    (t : PublicTR (decodePublic40 tc).queries → State) :
    (publicPublication g rep ext v publish0 pv nonce tc fields t).2.length = 1437 := by
  unfold publicPublication publicPublish
  refine replayLogX_length _ _ _ _ _ _ _ ?_ ?_
  · simp [pubOf50, openingsOf50]
  · intro q hq
    simp only [pubOf50, openingsOf50, List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    simp [pathShapeX, treeHeightX]

theorem late_no_pub {PC C Pi' : Type} (e : Environment32 PC) (g : Gates32 C) (pc : PC) (c : C)
    (o : Outcome31 Pi') (h : lateControl32 e g pc c = some o) (z : Pi') : o ≠ Sum.inr (some z) := by
  intro hz
  subst hz
  unfold lateControl32 at h
  split_ifs at h <;> simp at h

/-- Every publication produced by `render32` is some `publish v r`. -/
theorem render32_prop {PC C Y R Pi' : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi') (pc : PC) (c : C) (r : R) (sampled : Option (Option Y))
    (P : Pi' → Prop) (h : ∀ y r, P (publish y r)) (z : Pi')
    (hz : render32 e g publish pc c r sampled = Sum.inr (some z)) : P z := by
  unfold render32 at hz
  cases hp : e.prelude pc with
  | some t => simp [hp] at hz
  | none =>
    cases hs : sampled with
    | none => simp [hp, hs] at hz
    | some y =>
      cases hl : (lateControl32 e g pc c : Option (Outcome31 Pi')) with
      | some o =>
        simp [hp, hs, hl] at hz
        exact (late_no_pub e g pc c o hl z hz).elim
      | none =>
        cases y with
        | none => simp [hp, hs, hl] at hz
        | some v =>
          simp [hp, hs, hl] at hz
          exact hz ▸ h v r

theorem call31_prop {X O : Type} (f : Nat → X → O) (retry : O → Prop) (P : O → Prop)
    (hf : ∀ j x, P (f j x)) :
    ∀ (n k : Nat) (t : Fin n → X) (i : Fin n) (z : O), call31 f retry n k t = some (i, z) → P z := by
  intro n
  induction n with
  | zero => intro k t i z h; simp [call31] at h
  | succ n ih =>
    intro k t i z h
    rw [call31] at h
    split_ifs at h with hr
    · cases hm : call31 f retry n (k + 1) (Fin.tail t) with
      | none => simp [hm] at h
      | some w =>
        obtain ⟨i', z'⟩ := w
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ih _ _ i' z' hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hf _ _

theorem outputReads_length_le {Pi' : Type}
    (w : PTOP.CallLawPivot.Publication (Outcome31 (Pi' × List (Bytes × State))) PTOP.CallLawPivot.K)
    (hw : ∀ i z, w = some (i, z) → ∀ y, z = Sum.inr (some y) → y.2.length = 1437) :
    (outputReads62 (modelOutput31 w)).length ≤ 1437 := by
  cases w with
  | none => simp [modelOutput31, outputReads62]
  | some iz =>
    obtain ⟨i, z⟩ := iz
    cases z with
    | inl tag => simp [modelOutput31, outputReads62]
    | inr o =>
      cases o with
      | none => simp [modelOutput31, outputReads62]
      | some y =>
        have := hw i _ rfl y rfl
        simp only [modelOutput31, outputReads62]
        omega

end Gen

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)


theorem attemptDraw_replay_length {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : PVSim.Causal.Publication → Pi) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (z : Pi × List (Bytes × State))
    (hz : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k seed = Sum.inr (some z)) :
    z.2.length = 1437 := by
  unfold attemptDraw at hz
  refine render32_prop _ _ _ _ _ _ _ (fun z => z.2.length = 1437) ?_ z hz
  intro y r
  exact publicPublication_replay_length _ _ _ _ _ _ _ _ _ _

/-- Every replay patch list of the public draw has at most 1437 entries. -/
theorem callDraw_patch_length {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : PVSim.Causal.Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 tape)).length ≤ 1437 := by
  unfold callDraw callOutcome
  apply outputReads_length_le
  intro i z hz y hy
  refine call31_prop _ retry31 (fun o => ∀ y, o = Sum.inr (some y) → y.2.length = 1437) ?_ _ _ _ _ _ hz y hy
  intro j x y hy'
  exact attemptDraw_replay_length pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc pv publish0 j x y hy'

end Simulator
end ManySpend.PublicSampler

namespace ManySpend.PublicCampaign
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
open ManySpend.PublicSampler
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open ManySpend.PublicProvider ManySpend.FiniteLaw ManySpend.CampaignSplice
open PTOP.AspisPrivacyCertificate62
local notation "Wire" => ManySpend2.AspisPublication.Publication

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- The public simulator patch list has at most 1437 entries. -/
theorem drawPatches_length (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (drawPatches pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape).length ≤ 1437 :=
  callDraw_patch_length pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape

end Simulator
end ManySpend.PublicCampaign
end
