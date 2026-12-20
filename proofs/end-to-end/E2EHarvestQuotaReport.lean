import E2EHarvestQuotaLive
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)



open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.HarvestCache (Evidence found)
open AspisE2E.UtxoConservation
attribute [local irreducible] R0P.poseidonPermutation

private theorem quota_pick_found (xs : List Evidence) (h : (pick xs).isSome) :
    ∃ e ∈ xs, found e := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    refine ⟨x,List.mem_cons_self,?_⟩
    rcases x with ⟨node,note,owner⟩
    cases node with
    | some z => exact .inl ⟨z,rfl⟩
    | none =>
      cases note with
      | some z => exact .inr (.inl ⟨z,rfl⟩)
      | none =>
        cases owner with
        | some z => exact .inr (.inr ⟨z,rfl⟩)
        | none => cases h

theorem quotaFinish_issued (coins : GSConcreteByteDecoderBank.RawCoins) (K : Nat)
    (ts : List ObservedTransaction13) (rows : Tape) :
    let r := present (quotaFinish D coins P K pool ids ts rows)
    (collisionIssued r ↔ r.collides) ∧ (zeroIssued r ↔ r.opens) := by
  intro r
  rcases AspisE2E.PoolCostF.result_trichotomy (quotaFinish D coins P K pool ids ts rows) with
    ⟨out,done⟩ | ⟨err,done⟩ | done
  · unfold r
    rw [done]
    unfold DriverReplay.quotaFinish at done
    obtain ⟨cache,_,eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ done
    have sound : Sound out.hits := by
      rw [← Result.ok_injective eq]
      exact check_sound _ cache (P + 64*K)
    have valid : out.collision ↔ offered out := by
      rw [← Result.ok_injective eq] at sound ⊢
      exact (quota_reports _ _ _ _ _ _ _ sound).1
    change ((pick out.evidence).isSome = true ↔ offered out) ∧
      (out.hits.zero.isSome = true ↔ openedZero out)
    constructor
    · exact ⟨fun h => valid.mp (quota_pick_found _ h),
        fun ⟨w,eq,_⟩ => by rw [eq]; rfl⟩
    · constructor
      · intro h
        obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
        exact ⟨x,hx,sound.zero _ hx⟩
      · rintro ⟨x,hx,_⟩
        rw [hx]
        rfl
  all_goals
    unfold r
    rw [done]
    simp [collisionIssued,zeroIssued,present,Report.collides,Report.opens]

end AspisE2E.Interactive
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey)


def quotaReport (coins : GSConcreteByteDecoderBank.RawCoins) : Program Bytes State Report :=
  AspisV8R19.OracleProgramOps.bind (receipt pad D d k driver ticks) fun r =>
    let ts := tx r.1
    .done (present (quotaFinish D coins P (localWidth k pool ts) pool (Reached.roster pool ts) ts r.2))

theorem quota_evaluation (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (a : CampaignSample)
    (aligned : ticks (eval a.1 driver).2 = timeline flow a.1 (rustVerdict a.1) n s)
    (cap : ticksCost (ticks (eval a.1 driver).2) ≤ w) :
    let width := localWidth k pool (tx (eval a.1 driver).2)
    eval a.1 (quotaReport pad D d k P driver ticks tx pool a.2) =
      eval a.1 (quotaLive pad D d k P width driver ticks tx pool (Reached.roster pool (tx (eval a.1 driver).2)) a.2) := by
  intro width
  have same := (receipt_exact flow pad n s D d k w contract driver ticks a.1 aligned cap).1
  simp only [quotaReport,quotaLive,eval_bind,eval,same,width]

private theorem quota_tail_support {X Y : Type} (p : Program Bytes State X) (f : X → Y) :
    support (AspisV8R19.OracleProgramOps.bind p fun x => .done (f x)) = support p := by
  induction p with
  | done => rfl
  | ask i k ih => simp only [AspisV8R19.OracleProgramOps.bind, support, ih]


theorem quota_mass (event : Report → Prop) (g : Bytes → State) :
    let p := quotaReport pad D d k P driver ticks tx pool
    campaignMassPair (liveDomain flow pad n s D d k w driver ticks) g (reports p event) =
      reportProbability p event := by
  intro p
  let T := liveDomain flow pad n s D d k w driver ticks
  unfold campaignMassPair campaignMass reportProbability reports
  rw [AspisV8R19.OracleResampling.mean_comm]
  apply mean_congr
  intro coins
  have sub : support (p coins) ⊆ T := by
    unfold p quotaReport
    rw [quota_tail_support]
    exact fun _ h => Finset.mem_union_right _ h
  rw [← AspisRefine.Extension.finite_support_extension_law (p coins) T sub g]
  simp only [extendWith_eq_ext, T]

#print axioms quota_evaluation
#print axioms quota_mass
theorem quota_issued (a : CampaignSample) :
    let p := quotaReport pad D d k P driver ticks tx pool
    (reports p collisionIssued a ↔ reports p Report.collides a) ∧
    (reports p zeroIssued a ↔ reports p Report.opens a) := by
  simp only [reports,quotaReport,eval_bind,eval]
  exact quotaFinish_issued _ _ _ _ _ _ _ _

#print axioms quota_issued
end AspisE2E.Interactive
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

variable {R S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w P : Nat)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (tx : R → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey)



open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.HarvestCache (Evidence found)
open AspisE2E.UtxoConservation
attribute [local irreducible] R0P.poseidonPermutation


/-- The adopted games can use mere issuance. All validity and
monotonicity obligations follow for this algorithm on the shared law. -/
theorem quota_trust_iff (g : Bytes → State) (N : Nat) :
    let T := liveDomain flow pad n s D d k w driver ticks
    let p := quotaReport pad D d k P driver ticks tx pool
    (Poseidon2CR3Bound (campaignMassPair T g) N epsP2Coll
        (reports p collisionIssued) ∧
      NoteCommitmentZeroPreimageBound (campaignMassPair T g) N epsZeroPreimage
        (reports p zeroIssued)) ↔
    (reportProbability p Report.collides ≤ epsP2Coll N ∧
      reportProbability p Report.opens ≤ epsZeroPreimage N) := by
  intro T p
  have valid := quota_issued pad D d k P driver ticks tx pool
  have collision : reports p collisionIssued = reports p Report.collides :=
    funext fun a => propext (valid a).1
  have zero : reports p zeroIssued = reports p Report.opens :=
    funext fun a => propext (valid a).2
  have law := quota_mass flow pad n s D d k w P driver ticks tx pool
  have mono := (campaignMassPair_subadditive T g).1
  rw [collision,zero,← law Report.collides g,← law Report.opens g]
  constructor
  · exact fun h => ⟨h.1.2.2,h.2.2.2⟩
  · rintro ⟨hc,hz⟩
    exact ⟨⟨mono,fun _ h => reports_collide h,hc⟩,
      ⟨mono,fun _ ⟨pre,_,valid⟩ => ⟨pre,valid⟩,hz⟩⟩

#print axioms quota_trust_iff
end AspisE2E.Interactive
