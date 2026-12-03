import RplSwapReplayDecomp
import RplAdapterReadback
import RplAttemptPublication
import RplSelectedCoherence

/-! Whole-call `SwapClose` theorem for `RP` vs `RP_L` under `callSwap`, off the
explicit bad event `SwapBad`:
- Same reply (`wire`),
- Same next simulator store (`WalletStore`),
- Same effective oracle and `Free` equivalence (`ViewEq`). -/
noncomputable section
open Classical
namespace ManySpend.RplSwapClose
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P
open PTOP.ComposeObligations26P PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Fixed HonestCall HonestCall.Rev2 HonestCall.RevPublic
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.RplSwapStateEq ManySpend.RplSwapReplayDecomp
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader Finset.univ attemptAddressCarrier

theorem find?_append_eq {Q A : Type} [DecidableEq Q] (l1 l2 : List (Q × A)) (q : Q) :
    (l1 ++ l2).find? (fun e => decide (e.1 = q)) =
      match l1.find? (fun e => decide (e.1 = q)) with
      | some e => some e
      | none => l2.find? (fun e => decide (e.1 = q)) := by
  induction l1 with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?]
    cases decide (a.1 = q) with
    | true => rfl
    | false => exact ih

theorem find?_none_of_not_mem {Q A : Type} [DecidableEq Q] (l : List (Q × A)) (q : Q)
    (h : q ∉ l.map Prod.fst) :
    l.find? (fun e => decide (e.1 = q)) = none := by
  apply List.find?_eq_none.mpr
  intro e he hdec
  exact h (List.mem_map.mpr ⟨e, he, of_decide_eq_true hdec⟩)

theorem find?_eq_of_subset_nodup {Q A : Type} [DecidableEq Q]
    (l1 l2 : List (Q × A)) (q : Q)
    (hsub : ∀ e ∈ l1, e.1 = q → e ∈ l2)
    (hrev : ∀ e ∈ l2, e.1 = q → e ∈ l1)
    (hnodup : (l2.map Prod.fst).Nodup) :
    (l1.find? (fun e => decide (e.1 = q))).map Prod.snd =
      (l2.find? (fun e => decide (e.1 = q))).map Prod.snd := by
  cases h1 : l1.find? (fun e => decide (e.1 = q)) with
  | none =>
    cases h2 : l2.find? (fun e => decide (e.1 = q)) with
    | none => rfl
    | some e2 =>
      have he2 : e2 ∈ l2 := List.mem_of_find?_eq_some h2
      have hq2 : e2.1 = q := of_decide_eq_true (List.find?_some (p := fun e : Q × A => decide (e.1 = q)) h2)
      have he1 : e2 ∈ l1 := hrev e2 he2 hq2
      have := List.find?_eq_none.mp h1 e2 he1
      simp [hq2] at this
  | some e1 =>
    have he1 : e1 ∈ l1 := List.mem_of_find?_eq_some h1
    have hq1 : e1.1 = q := of_decide_eq_true (List.find?_some (p := fun e : Q × A => decide (e.1 = q)) h1)
    have he1_in_l2 : e1 ∈ l2 := hsub e1 he1 hq1
    cases h2 : l2.find? (fun e => decide (e.1 = q)) with
    | none =>
      have := List.find?_eq_none.mp h2 e1 he1_in_l2
      simp [hq1] at this
    | some e2 =>
      have he2 : e2 ∈ l2 := List.mem_of_find?_eq_some h2
      have hq2 : e2.1 = q := of_decide_eq_true (List.find?_some (p := fun e : Q × A => decide (e.1 = q)) h2)
      have hsame : e1 = e2 := by
        have hinj : ∀ a ∈ l2, ∀ b ∈ l2, a.1 = b.1 → a = b := by
          intro a ha b hb hab
          exact (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnodup)).mp hnodup a ha b hb hab
        exact hinj e1 he1_in_l2 e2 he2 (hq1.trans hq2.symm)
      simp [hsame]

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

variable (D : Finset Bytes)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

set_option hygiene false in
local notation "RPL" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- Explicit bad event for the whole-call swap on a call draw with anchor `dig`
and prior oracle state `s`:
1. Internal collision among the 1,188 swapped `treeTasks` addresses;
2. A swapped address hits `callBlocked D s x.pubBytes` (prior read, prior patch, or anchor);
3. A swapped address hits the 120 non-tree patches (`transcript ++ head ++ topPatches`);
4. A head-frame address hits `topPatches`;
5. Two of the 3 `topPatches` root-closing addresses collide. -/
def SwapBad (x : AspisRR.Public) (ss : WalletStore) (s : OracleState Bytes State)
    (dig : State) (seed : Seed) : Prop :=
  ∃ j pub replay,
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x ss)
      seed.simCoins dig id seed.publicTape = .inr (some (j, pub, replay)) ∧
    let tc := publicTCReader (seed.publicTape j).tc
    let qs := (decodePublic40 tc).queries
    let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
    let nonTree := transcriptLogX x pub tc ++
      headReadsX x (variant x) dig (publicCoins seed.simCoins j.val).1 old ++ topPatches old
    (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) ∨
    (∃ a ∈ treeTasks pub, a.address old ∈ (callBlocked D s x.pubBytes).image Subtype.val) ∨
    (∃ a ∈ treeTasks pub, a.address old ∈ nonTree.map Prod.fst) ∨
    (∃ e ∈ headReadsX x (variant x) dig (publicCoins seed.simCoins j.val).1 old,
      e.1 ∈ (topPatches old).map Prod.fst) ∨
    (¬ ((topPatches old).map Prod.fst).Nodup)

theorem selectedIndex_none_of_not_pub (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (h : ∀ j pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape ≠ .inr (some (j, pub, replay))) :
    selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape = none := by
  unfold selectedIndex
  cases ho : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape with
  | none => rfl
  | some p =>
    obtain ⟨j, out⟩ := p
    cases out with
    | inl tag => rfl
    | inr opt =>
      cases opt with
      | none => rfl
      | some pr =>
        exfalso
        apply h j pr.1 pr.2
        unfold callDraw
        rw [ho]
        rfl

theorem selectedIndex_some_of_pub (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape = some j := by
  unfold selectedIndex
  unfold callDraw at h
  cases ho : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some p =>
    obtain ⟨i, out⟩ := p
    rw [ho] at h
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr opt =>
      cases opt with
      | none => simp [modelOutput31] at h
      | some pr =>
        simp only [modelOutput31] at h
        have hi : i = j := congrArg Prod.fst (Option.some.inj (Sum.inr.inj h))
        subst hi
        rfl

theorem fixedAttemptSwap_callDraw_pub (v : PublicView) (pc : PC50) (dig : State)
    (blocked : Finset ↥D)
    (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    let m := fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover j H tape
    ∃ pub' replay',
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id m.2 = .inr (some (j, pub', replay')) := by
  intro m
  have hshape := fixedAttemptSwap_shape pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v pc dig id tape j H
  unfold callDraw at h ⊢
  cases ho : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some p =>
    obtain ⟨i, out⟩ := p
    rw [ho] at h
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr opt =>
      cases opt with
      | none => simp [modelOutput31] at h
      | some pr =>
        simp only [modelOutput31] at h
        have hi : i = j := congrArg Prod.fst (Option.some.inj (Sum.inr.inj h))
        subst hi
        rw [ho] at hshape
        cases ho2 : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v pc dig id m.2 with
        | none => rw [ho2] at hshape; simp at hshape
        | some p2 =>
          obtain ⟨i2, out2⟩ := p2
          rw [ho2] at hshape
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hshape
          obtain ⟨hi2, htag2⟩ := hshape
          subst hi2
          cases out2 with
          | inl tag => simp [ManySpend.GuardIndep.tagOf] at htag2
          | inr opt2 =>
            cases opt2 with
            | none => simp [ManySpend.GuardIndep.tagOf] at htag2
            | some pr2 => exact ⟨pr2.1, pr2.2, rfl⟩

theorem attemptDraw_of_callDraw (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id j.val (tape j) = .inr (some (pub, replay)) := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i, out⟩ := r
    rw [ho] at h
    have hs := SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hs
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr opt =>
      cases opt with
      | none => simp [modelOutput31] at h
      | some o =>
        simp only [modelOutput31] at h
        have hpair : (i, o) = (j, (pub, replay)) := Option.some.inj (Sum.inr.inj h)
        have hi : i = j := congrArg Prod.fst hpair
        have ho' : o = (pub, replay) := congrArg Prod.snd hpair
        subst hi ho'
        exact hs

end Simulator
end ManySpend.RplSwapClose
end
