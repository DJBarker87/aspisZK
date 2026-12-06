import RplRoot2Defs

/-! Task 1 (`ProviderCallInventory`) for `ManySpend.Rpl.provider`:
- Defines `rplInvOf` as `pullback k.val (opened pub k)`.
- Proves `pullback_card`: `(pullback kind opened).card ≤ if kind = 2 then opened.card * 4 else opened.card`
  (copied target statement from `AspisRR70CarrierTransport.lean:69-70`).
- Proves `(rplInvOf pub k).card ≤ 88 ≤ 264` from `completed_provider_five` (`opened.card ≤ 22`),
  and `ProviderCallInventory` under the `(d, owner)`-determined publication coupling `hInvMatch`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.Root2
open HonestCall HonestCall.Rev2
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
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.PublicSampler

theorem pullback_mono {kind : Nat} {s t : Finset Nat} (h : s ⊆ t) :
    pullback kind s ⊆ pullback kind t := by
  intro u hu
  simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact h hu

theorem pullback_card (kind : Nat) (opened : Finset Nat) :
    (pullback kind opened).card ≤ if kind = 2 then opened.card * 4 else opened.card := by
  have hval : (pullback kind opened).card = ((pullback kind opened).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hval]
  split_ifs with hk
  · subst hk
    let cover : Finset Nat := opened.biUnion fun x => (Finset.range 4).image fun r => 4 * x + r
    have hsub : (pullback 2 opened).image Fin.val ⊆ cover := by
      intro m hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and, checked, ite_true] at hu
      refine Finset.mem_biUnion.mpr ⟨u.val / 4, hu, Finset.mem_image.mpr ⟨u.val % 4, ?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · omega
    have hcov : cover.card ≤ opened.card * 4 := by
      calc cover.card
          ≤ ∑ x ∈ opened, ((Finset.range 4).image fun r => 4 * x + r).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ opened, 4 := Finset.sum_le_sum fun x _ =>
            (Finset.card_image_le).trans (by simp)
        _ = opened.card * 4 := by simp
    exact (Finset.card_le_card hsub).trans hcov
  · have hsub : (pullback kind opened).image Fin.val ⊆ opened := by
      intro m hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      simp only [pullback, Finset.mem_filter, Finset.mem_univ, true_and, checked, hk, ite_false] at hu
      exact hu
    exact Finset.card_le_card hsub

/-- Per-tree inventory of raw query positions `Fin (2^18)` pulled back from a call's
`≤ 22` opened positions. -/
def rplInvOf (pub : PVSim.Causal.Publication) (k : Fin 3) : Finset (Fin (2^18)) :=
  pullback k.val (opened pub k)

section RplInventory
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

theorem rplInvOf_card_le_88
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)))
    (H : Bytes → State) (k : Fin 3) :
    (rplInvOf pub k).card ≤ 88 := by
  have five := completed_provider_five pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h H k
  have hopened : (opened pub k).card ≤ 22 := five.2.1.2.2
  have hpull := pullback_card k.val (opened pub k)
  unfold rplInvOf
  split_ifs at hpull <;> omega

theorem rplInvOf_card_le_264
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)))
    (H : Bytes → State) (k : Fin 3) :
    (rplInvOf pub k).card ≤ 264 :=
  (rplInvOf_card_le_88 pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h H k).trans (by omega)

theorem rpl_pullback_subset_invOf
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (H : Bytes → State) (s : OracleState Bytes State) (k : Fin 3) :
    pullback k.val (rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
      tape j pub H s k).opened ⊆ rplInvOf pub k :=
  Finset.Subset.rfl

theorem rpl_provider_call_inventory
    {Draw : Type}
    (withOracle : Draw → (Bytes → State) → Draw)
    (support : List Draw)
    (shownBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (n : Nat)
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (pubOf : Draw → Fin n → PVSim.Causal.Publication)
    (hPub : ∀ d ∈ support, ∀ (owner : Fin n),
      ∃ v pc dig tape j replay,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pubOf d owner, replay)))
    (hOpenedSub : ∀ d ∈ support, ∀ (owner : Fin n) (k : Fin 3) (H : Bytes → State) (addr : Bytes),
      let dH := withOracle d H
      shownBy dH owner.val addr →
      rootShape addr →
      (call dH H owner.val addr).opened ⊆ opened (pubOf d owner) k) :
    ProviderCallInventory withOracle support shownBy rootShape n call
      (fun d owner k => rplInvOf (pubOf d owner) k) := by
  intro d hd owner k
  obtain ⟨v, pc, dig, tape, j, replay, hdraw⟩ := hPub d hd owner
  refine ⟨?_, ?_⟩
  · exact rplInvOf_card_le_264 pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape j (pubOf d owner) replay hdraw (fun _ => default) k
  · intro H addr dH hshown hroot
    exact pullback_mono (hOpenedSub d hd owner k H addr hshown hroot)

end RplInventory

#print axioms pullback_card
#print axioms rplInvOf_card_le_88
#print axioms rplInvOf_card_le_264
#print axioms rpl_pullback_subset_invOf
#print axioms rpl_provider_call_inventory
end ManySpend.Rpl.Root2
