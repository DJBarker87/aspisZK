import AspisDepositLoadRelative13

/-! A finite assignment check, independent of the observed SDK equations.
This checks the load prefix only, not the unfinished handler observation set. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix13
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix12
attribute [local instance] Classical.propDecidable

/-- Pure finite functionality: equal arguments in the list require equal
specified results. This definition does not mention the external function. -/
def Functional13 {A B : Type} (sites : List (A × B)) : Prop :=
  ∀ x y, x ∈ sites → y ∈ sites → x.1 = y.1 → x.2 = y.2

theorem functional_pair13 {A B : Type} (x y : A) (u v : B) :
    Functional13 [(x,u),(y,v)] ↔ (x = y → u = v) := by
  simp only [Functional13,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h e
    exact h (x,u) (y,v) (Or.inl rfl) (Or.inr rfl) e
  · intro h p q hp hq equal
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact h equal
    · exact (h equal.symm).symm
    · rfl

/-- Master and lane CREATE argument tuples cannot coincide: their seed
lists have lengths three and four, whatever the key bytes or bumps. -/
theorem load_create_arguments_distinct13
    (pool : solana_pubkey.Pubkey) (mint masterBytes : Array U8 32#usize)
    (masterBump laneId laneBump : U8) :
    (MasterSeeds12 mint masterBump,pool) ≠
      (LaneSeeds13 masterBytes laneId laneBump,pool) := by
  intro h
  have lengths := congrArg (fun p : Slice (Slice U8) × solana_pubkey.Pubkey => p.1.val.length) h
  simp [MasterSeeds12,LaneSeeds13,Array.to_slice,Array.make] at lengths

/-- Independent complete functionality check for ObsLoad13's seven
observations. Each list contains argument tuples and their specified results;
repeated lane reads are represented twice with the identical assignment. -/
def LoadAssignmentsConsistent13
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (gM gL : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  Functional13 [(a 0,Result.ok ((core.result.Result.Ok gM : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError),rM)),
    (a 1,Result.ok (core.result.Result.Ok gL,rL)),
    (a 1,Result.ok (core.result.Result.Ok gL,rL))] ∧
  Functional13 [(gM,Result.ok (Array.to_slice masterImage)),
    (gL,Result.ok (Array.to_slice laneImage)),(gL,Result.ok (Array.to_slice laneImage))] ∧
  Functional13 [((a 0).key,Result.ok master.identity.pool)] ∧
  Functional13 [((MasterSeeds12 master.identity.asset_mint master.bump,pool),Result.ok (.Ok (a 0).key : core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError)),
    ((LaneSeeds13 lane.master lane.lane_id lane.bump,pool),Result.ok (.Ok (a 1).key))]

/-- The exact guard-compatibility criterion for the prefix. This theorem
assumes neither ObsLoad13 nor any external success equation. In particular it
cannot discharge the final ObsConsistent13 obligation by circular reasoning. -/
theorem load_assignments_iff13
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (gM gL : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    LoadAssignmentsConsistent13 pool a master lane masterImage laneImage gM gL rM rL ↔ gM ≠ gL := by
  have infoDifferent : a 0 ≠ a 1 := by
    intro e
    have wrong := congrArg Fin.val (unique (congrArg solana_account_info.AccountInfo.key e))
    norm_num at wrong
  have imageDifferent : (Result.ok (Array.to_slice masterImage) : Result (Slice U8)) ≠ .ok (Array.to_slice laneImage) := by
    intro e
    have lengths := congrArg (fun s : Slice U8 => s.val.length) (Result.ok_injective e)
    have impossible : (384 : Nat) = 768 := by simpa only [Array.length_to_slice,UScalar.ofNatCore_val_eq] using lengths
    omega
  have pdaDifferent := load_create_arguments_distinct13 pool master.identity.asset_mint lane.master
    master.bump lane.lane_id lane.bump
  unfold LoadAssignmentsConsistent13
  constructor
  · intro h e
    exact imageDifferent (h.2.1 (gM,Result.ok (Array.to_slice masterImage))
      (gL,Result.ok (Array.to_slice laneImage)) (by simp) (by simp) e)
  · intro different
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hx hy eq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | rfl | exact False.elim (infoDifferent eq) | exact False.elim (infoDifferent eq.symm)
    · intro x y hx hy eq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | rfl | exact False.elim (different eq) | exact False.elim (different eq.symm)
    · intro x y hx hy _
      simp only [List.mem_singleton] at hx hy
      subst x; subst y; rfl
    · rw [functional_pair13]
      exact fun equal => False.elim (pdaDifferent equal)

/-- The unrestricted supplied-guard shape includes an inconsistent alias
instance. This refutes universal guard compatibility, not handler success. -/
theorem aliased_load_assignments_fail13
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (lane : Lane12) (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (guard : core.cell.Ref (Slice U8))
    (rM rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    ¬ LoadAssignmentsConsistent13 pool a master lane masterImage laneImage guard guard rM rL := by
  rw [load_assignments_iff13 pool a unique master lane masterImage laneImage guard guard rM rL]
  simp

/-- Compatibility with the adopted own-carried-cell row, checked without
assuming that row or the SDK observations. Distinct keys alone do not imply
this separation for arbitrary supplied opaque data handles. -/
theorem load_cell_assignments_iff13
    (a : Fin 8 → solana_account_info.AccountInfo)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize) :
    Functional13 [( (a 0).data,Array.to_slice masterImage),
      ((a 1).data,Array.to_slice laneImage)] ↔ (a 0).data ≠ (a 1).data := by
  rw [functional_pair13]
  have imagesDifferent : Array.to_slice masterImage ≠ Array.to_slice laneImage := by
    intro e
    have lengths := congrArg (fun s : Slice U8 => s.val.length) e
    have impossible : (384 : Nat) = 768 := by
      simpa only [Array.length_to_slice,UScalar.ofNatCore_val_eq] using lengths
    omega
  exact ⟨fun h e => imagesDifferent (h e),fun h e => False.elim (h e)⟩

/-- Same-info repeated borrows in the load table use equal complete results,
including their backwards functions, before any guard dereference is made. -/
theorem repeated_lane_assignment13
    (info : solana_account_info.AccountInfo) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) :
    Functional13 [(info,Result.ok ((core.result.Result.Ok guard : core.result.Result (core.cell.Ref (Slice U8))
      solana_program_error.ProgramError),release)),
      (info,Result.ok (core.result.Result.Ok guard,release))] := by
  rw [functional_pair13]
  exact fun _ => rfl

#print axioms functional_pair13
#print axioms load_create_arguments_distinct13
#print axioms load_assignments_iff13
#print axioms aliased_load_assignments_fail13
#print axioms load_cell_assignments_iff13
#print axioms repeated_lane_assignment13
end AspisRefine.BorrowFix13
end
