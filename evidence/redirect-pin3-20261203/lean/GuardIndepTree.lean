import SimFreshCover

/-! GuardIndepPath (lead, 1 December, for the soundness lane): an attempt's
publish-or-retry tag, and which of the eight attempts publishes, do not depend on
the attempt seeds' tree coordinates `seed.tr`.

`tagOf` forgets the published value and keeps the outcome's shape (terminal tag,
retry, or "published"). `seed.tr` enters `attemptDraw` only through the publisher
`emit` of `render32`; the prelude, the sampler (`attemptSample`: joint, tc,
fields) and the five gates (applied to `publicTCReader seed.tc`) never read it. -/
noncomputable section
open Classical
namespace ManySpend.GuardIndep
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

/-- The outcome's shape: terminal tag, retry (`.inr none`), or published. -/
def tagOf {Pi : Type} (o : Outcome31 Pi) : Outcome31 Unit := Sum.map id (Option.map (fun _ => ())) o

/-- The shape of `render32` does not depend on the publisher. -/
theorem render_tag {PC C Y R Pi Pi' : Type} (e : Environment32 PC) (gs : Gates32 C)
    (p : Y → R → Pi) (p' : Y → R → Pi') (pc : PC) (c : C) (r : R) (s : Option (Option Y)) :
    tagOf (render32 e gs p pc c r s) = tagOf (render32 e gs p' pc c r s) := by
  unfold render32
  cases e.prelude pc with
  | some t => rfl
  | none =>
    cases s with
    | none => rfl
    | some y =>
      simp only [Option.elim, lateControl32]
      split_ifs <;> first | rfl | (cases y <;> rfl)

/-- The retry predicate reads only the shape. -/
theorem retry_tag {Pi Pi' : Type} (o : Outcome31 Pi) (o' : Outcome31 Pi')
    (h : tagOf o = tagOf o') : (retry31 o ↔ retry31 o') := by
  rcases o with t | _ | x <;> rcases o' with t' | _ | x' <;>
    simp_all [tagOf, retry31, Sum.map]

/-- The retry loop: the selected index and its shape depend only on the shapes
of the attempts. -/
theorem call_tag {X Y P1 P2 : Type} (f : Nat → X → Outcome31 P1) (f' : Nat → Y → Outcome31 P2) :
    ∀ (n k : Nat) (t : Fin n → X) (t' : Fin n → Y),
      (∀ i : Fin n, tagOf (f (k + i.val) (t i)) = tagOf (f' (k + i.val) (t' i))) →
      (runRetry f retry31 n k t).map (fun z => (z.1, tagOf z.2)) =
        (runRetry f' retry31 n k t').map (fun z => (z.1, tagOf z.2)) := by
  intro n
  induction n with
  | zero => intro k t t' _; rfl
  | succ n ih =>
    intro k t t' h
    have h0 : tagOf (f k (t 0)) = tagOf (f' k (t' 0)) := by simpa using h 0
    have hr := retry_tag _ _ h0
    have htail : ∀ i : Fin n, tagOf (f (k + 1 + i.val) (Fin.tail t i)) =
        tagOf (f' (k + 1 + i.val) (Fin.tail t' i)) := by
      intro i
      have := h i.succ
      simp only [Fin.val_succ] at this
      rw [show k + 1 + i.val = k + (i.val + 1) by omega]
      exact this
    have IH := ih (k+1) (Fin.tail t) (Fin.tail t') htail
    unfold runRetry at IH ⊢
    simp only [call31]
    by_cases hret : retry31 (f k (t 0))
    · rw [if_pos hret, if_pos (hr.mp hret), Option.map_map, Option.map_map]
      have e1 : ((fun z : Fin (n+1) × Outcome31 P1 => (z.1, tagOf z.2)) ∘
          (fun z : Fin n × Outcome31 P1 => (z.1.succ, z.2))) =
          (fun w : Fin n × Outcome31 Unit => (w.1.succ, w.2)) ∘
            (fun z : Fin n × Outcome31 P1 => (z.1, tagOf z.2)) := rfl
      have e2 : ((fun z : Fin (n+1) × Outcome31 P2 => (z.1, tagOf z.2)) ∘
          (fun z : Fin n × Outcome31 P2 => (z.1.succ, z.2))) =
          (fun w : Fin n × Outcome31 Unit => (w.1.succ, w.2)) ∘
            (fun z : Fin n × Outcome31 P2 => (z.1, tagOf z.2)) := rfl
      rw [e1, e2, ← Option.map_map, ← Option.map_map, IH]
    · rw [if_neg hret, if_neg (fun h' => hret (hr.mpr h'))]
      simp only [Option.map_some, h0]

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- The same attempt seed with its tree coordinates replaced. -/
def withTree (s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (tr' : PublicTR (decodePublic40 (publicTCReader s.tc)).queries → State) :
    AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint :=
  ⟨s.tc, tr', s.joint, s.fields⟩

/-- One attempt: the publish-or-retry (or terminal) tag does not depend on `seed.tr`. -/
theorem guard_indep_tree {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi) (k : Nat)
    (s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (tr' : PublicTR (decodePublic40 (publicTCReader s.tc)).queries → State) :
    tagOf (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k s) =
    tagOf (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 k
      (withTree pivot g base words layout tower ext terminal queryPoint foldPoint s tr')) := by
  unfold attemptDraw
  exact render_tag _ _ _ _ _ _ _ _

/-- The eight-attempt draw: which attempt is selected and its tag do not depend
on any attempt's `tr`. -/
theorem attemptDraw_tag_indep_tree {Pi : Type} (v : PublicView) (pc : PC50) (pv : State)
    (publish0 : Publication → Pi)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (trs : ∀ i, PublicTR (decodePublic40 (publicTCReader (tape i).tc)).queries → State) :
    (callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 tape).map (fun z => (z.1, tagOf z.2)) =
    (callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0
      (fun i => withTree pivot g base words layout tower ext terminal queryPoint foldPoint (tape i) (trs i))).map
      (fun z => (z.1, tagOf z.2)) := by
  unfold callOutcome
  exact call_tag _ _ PTOP.CallLawPivot.K 0 _ _ (fun i =>
    guard_indep_tree pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc pv publish0 (0 + i.val) (tape i) (trs i))

end Simulator
end ManySpend.GuardIndep
end

#print axioms ManySpend.GuardIndep.render_tag
#print axioms ManySpend.GuardIndep.retry_tag
#print axioms ManySpend.GuardIndep.call_tag
#print axioms ManySpend.GuardIndep.guard_indep_tree
#print axioms ManySpend.GuardIndep.attemptDraw_tag_indep_tree
