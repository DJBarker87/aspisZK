import E2EHarvestLocalWidth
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


open AspisE2E.DriverReplay (Tape finish)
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

def collisionIssued (r : Report) : Prop := r.collision.isSome
def zeroIssued (r : Report) : Prop := r.zero.isSome

private theorem pick_found (xs : List Evidence) (h : (pick xs).isSome) :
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

theorem check_sound (events : List LedgerEvent) (cache : RecoveryCache) (spent : Nat) :
    Sound (traceCheck events cache spent).1 := by
  let rows := (rowsFromCache events cache).1
  let notes := (eval R0P.poseidonPermutation (collectSelectedNotes rows)).2
  have cert := recoverZeroAndCollisions_correct notes (selectedKeys rows)
  simp only [traceCheck,eval_bind]
  exact ⟨fun _ hit => (cert.1 _ hit).2,
    fun _ hit => (cert.2.2.1 _ hit).2.2,fun _ hit => (cert.2.2.2.2.1 _ hit).2.2⟩

theorem finish_issued (coins : GSConcreteByteDecoderBank.RawCoins) (K : Nat)
    (ts : List ObservedTransaction13) (rows : Tape) :
    let r := present (finish D coins P K pool ids ts rows)
    (collisionIssued r ↔ r.collides) ∧ (zeroIssued r ↔ r.opens) := by
  intro r
  rcases AspisE2E.PoolCostF.result_trichotomy (finish D coins P K pool ids ts rows) with
    ⟨out,done⟩ | ⟨err,done⟩ | done
  · unfold r
    rw [done]
    unfold DriverReplay.finish at done
    obtain ⟨cache,_,eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ done
    have sound : Sound out.hits := by
      rw [← Result.ok_injective eq]
      exact check_sound _ cache (P + 64*K)
    have valid : out.collision ↔ offered out := by
      rw [← Result.ok_injective eq] at sound ⊢
      exact (trace_reports _ _ _ _ _ _ _ sound).1
    change ((pick out.evidence).isSome = true ↔ offered out) ∧
      (out.hits.zero.isSome = true ↔ openedZero out)
    constructor
    · exact ⟨fun h => valid.mp (pick_found _ h),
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

theorem local_issued (a : CampaignSample) :
    let p := localReport pad D d k P driver ticks tx pool ids
    (reports p collisionIssued a ↔ reports p Report.collides a) ∧
    (reports p zeroIssued a ↔ reports p Report.opens a) := by
  simp only [reports,localReport,eval_bind,eval]
  exact finish_issued _ _ _ _ _ _ _ _

#print axioms check_sound
#print axioms finish_issued
#print axioms local_issued
end AspisE2E.Interactive
