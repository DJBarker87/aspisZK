-- Port of theft Lift/Soundness and inner Campaign proof at 294d7972c0c2072b83fce662ae73c8dbb4b7e8db.
import AspisRRBlitzEventTheftCore

/-! Honest secrets are sampled FIRST. The fresh oracle law starts at emptyTable
for each fixed public-data adversary; one fresh uniform extractor coin vector
is shared by every extraction, exactly as in campaign_D4_final. No honest
proof is generated or supplied in this experiment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzEvent.Theft
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14 AspisRR.RoundKSC2
attribute [local instance] Classical.propDecidable

/-- k sequential submissions with one shared memoized oracle. -/
def experiment (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) :=
  camp D (decision separatedNode) A k [] []

/-- Explicit list-output adversary. Only `public` is supplied about the honest
notes; H is accessed by the existing causal campaign program. No target test. -/
def BList {P : Type} (D : LiteralByteProtocol.Decoder) (A : P → Adv)
    (pubData : P) (k : Nat) (H : Bytes → State) (coins : Coins) : List KeySalt :=
  candidates D (eval H (experiment D (A pubData) k)).2 coins

def fixedTheft (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat)
    (ts : List Digest) : ℚ :=
  lazyMean (experiment D A k) emptyTable (fun v => indicator (Theft ts v.2))

/-- Oracle and extractor mass for a specified output success event. The
campaign is sampled before independent private extractor coins. -/
def fixedAdv (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat)
    (win : List RunView → Coins → Prop) : ℚ :=
  lazyMean (experiment D A k) emptyTable
    (fun v => mean (fun coins : Coins => indicator (win v.2 coins)))

#check experiment
#check BList
#check fixedTheft
#check fixedAdv

/-- A technical lifting lemma; its pointwise premise is proved from return
validity below, not assumed by the final theft theorem. -/
theorem fixed_transfer (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat)
    (ts : List Digest) (win : List RunView → Coins → Prop)
    (h : ∀ runs coins, Theft ts runs →
      (∃ r ∈ runs, nodeFails D r coins) ∨ win runs coins) :
    fixedTheft D A k ts ≤ nodeCampaignWin D A k + fixedAdv D A k win := by
  unfold fixedTheft nodeCampaignWin fixedAdv experiment
  rw [← lazyMean_add]
  apply lazyMean_mono
  intro v
  change indicator (Theft ts v.2) ≤
    mean (fun coins : Coins => indicator (∃ r ∈ v.2, nodeFails D r coins)) +
      mean (fun coins : Coins => indicator (win v.2 coins))
  rw [← mean_add]
  calc
    indicator (Theft ts v.2) = mean (fun _ : Coins => indicator (Theft ts v.2)) :=
      (mean_const _).symm
    _ ≤ _ := mean_mono fun coins =>
      (indicator_mono (h v.2 coins)).trans (indicator_or_le _ _)


#check fixed_transfer
#print axioms fixed_transfer
/-- The zero-submission case is empty, so no positivity restriction on k is
needed in the final games. All other cases use the existing final theorem. -/
theorem soundness_all_k (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State,
      advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 := by
  by_cases hk : 1 ≤ k
  · exact AspisRR.RoundKSC5.campaign_D4_final D A k Q hk hadv
  · have hz : k = 0 := by omega
    subst k
    have he : nodeCampaignWin D A 0 = 0 := by
      change mean (fun coins : Coins =>
        indicator (∃ r ∈ ([] : List RunView), nodeFails D r coins)) = 0
      have hf : (fun coins : Coins =>
          indicator (∃ r ∈ ([] : List RunView), nodeFails D r coins)) =
          (fun _ : Coins => (0 : ℚ)) := by
        funext coins
        have hn : ¬ (∃ r ∈ ([] : List RunView), nodeFails D r coins) := by
          rintro ⟨r, hr, _⟩
          exact List.not_mem_nil hr
        exact if_neg hn
      rw [hf, mean_const]
    rw [he]
    positivity



/-- The theft bound for one fixed public-data adversary, before averaging the
honest-family law. Same proof as campaign_list_theft's inner inequality. -/
theorem fixed_list_theft (D : LiteralByteProtocol.Decoder) (A : Adv)
    (k Q : Nat) (ts : List Digest)
    (hadv : ∀ H : Bytes → State,
      advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    fixedTheft D A k ts ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 +
      fixedAdv D A k (fun runs coins => ListOW ts (candidates D runs coins)) := by
  have hf := fixed_transfer D A k ts
    (fun runs coins => ListOW ts (candidates D runs coins)) (theft_or_listOW D ts)
  exact hf.trans (add_le_add (soundness_all_k D A k Q hadv) (le_refl _))

#check soundness_all_k
#check fixed_list_theft
#print axioms soundness_all_k
#print axioms fixed_list_theft
end AspisRR.BlitzEvent.Theft
end
