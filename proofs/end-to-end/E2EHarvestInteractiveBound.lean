import E2EHarvestInteractiveCap
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation
variable {S : Type} (next : Next S) (pad : EntryContext)


open AspisE2E.UtxoConservation

/-- The charge premise is checked only for the actual translated reply.
The modified strategy is used only to invoke the universal-budget theorem.
The event on the left still uses the unmodified strategy and extractor. -/
theorem actual_reply_bound (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (n : Nat) (s : S) (w : Nat)
    (cap : ∀ H, (play next H (rustVerdict H) (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d)
      n s []).2 ≤ w)
    (T : Finset Bytes)
    (sub : domV D d (adversary (limited next pad) (s,w)) n ⊆ T)
    (g : Bytes → State) :
    campaignMass T g (BadExtractV D d (adversary next s) n) ≤ exactSoundCost w n := by
  have equal : BadExtractV D d (adversary next s) n =
      BadExtractV D d (adversary (limited next pad) (s,w)) n := by
    funext H coins
    unfold BadExtractV
    rw [limited_campaign next pad D d n s w H (cap H)]
  rw [equal]
  exact badExtract_exact_on_superset D d contract reserve _ n w
    (fun H V => limited_reads next pad H V n s w) T sub g

theorem interactive_D4 (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (n : Nat) (s : S) (Q P B K : Nat)
    (cap : ∀ H, (play next H (rustVerdict H) (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d)
      n s []).2 ≤ Q + 11*B)
    (T : Finset Bytes)
    (sub : domV D d (adversary (limited next pad) (s,Q + 11*B)) n ⊆ T)
    (g : Bytes → State) (positive : 1 ≤ B) (count : n ≤ B) (batch : K ≤ 260*B)
    (bad collision zero : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (cover : ∀ H coins, bad H coins →
      (BadExtractV D d (adversary next s) n H coins ∨ collision H coins) ∨ zero H coins)
    (coll : campaignMass T g collision ≤ epsP2Coll (P + 8064*K))
    (pre : campaignMass T g zero ≤ epsZeroPreimage (P + 8064*K)) :
    campaignMass T g bad ≤ ((Q:ℚ) + P + B) / 2^100 := by
  have sound := actual_reply_bound next pad D d contract reserve n s _ cap T sub g
  refine exact_budget (w := Q + 11*B) (n := P + 8064*K) positive
    (campaignMass_le_one _ _ _) ?_ (le_refl _) count (by omega)
  refine (campaignMass_mono T g cover).trans ?_
  refine (campaignMass_union_le T g _ _).trans (add_le_add ?_ pre)
  exact (campaignMass_union_le T g _ _).trans (add_le_add sound coll)

#print axioms actual_reply_bound
#print axioms interactive_D4
end AspisE2E.Interactive
