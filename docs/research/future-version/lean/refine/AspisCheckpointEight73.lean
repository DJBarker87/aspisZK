import AspisCheckpointExpanded72

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix73
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.BorrowFix67 AspisRefine.BorrowFix68
open AspisRefine.BorrowFix70 AspisRefine.BorrowFix72
open aspis_statement.pool_v1.pair_forest_accounts

unseal Result

theorem spec_returns73 {T : Type} (m : Result T) (p : T → Prop) (h : m ⦃ p ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  apply Aeneas.Data.Coinductive.DWP.induction
    (P := fun m _ => ∃ x, m = Result.ok x ∧ p x) ?_ ?_ h
  · intro x s hx
    exact ⟨x, rfl, hx⟩
  · intro e k s he
    cases e <;> cases he

theorem checkpoint_eight73 (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterBytes : Array U8 32#usize) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (info0 : solana_account_info.AccountInfo) (bump0 : U8) (tree0 : Tree12)
    (positive0 : 0 < tree0.next_leaf_index.val) (range0 : tree0.next_leaf_index.val ≤ 1048576)
    (canonical0 : CanonicalWords11 tree0.root) (nodes0 : CanonicalNodes12 tree0.frontier)
    (shape0 : FrontierShape12 tree0.next_leaf_index tree0.frontier empty)
    (owner0 : info0.owner = pool) (writable0 : info0.is_writable = false)
    (signer0 : info0.is_signer = false) (executable0 : info0.executable = false)
    (guard0 : Guard14) (release0 : Release14)
    (borrow0 : solana_account_info.AccountInfo.try_borrow_data info0 = .ok (.Ok guard0,release0))
    (read0 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard0 =
      .ok (Array.to_slice (laneBytes3 masterBytes 0#u8 bump0 tree0)))
    (pda0 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 0#u8 bump0) pool = .ok (.Ok info0.key))
    (get0 : Slice.index_usize accounts 0#usize = .ok info0)
    (info1 : solana_account_info.AccountInfo) (bump1 : U8) (tree1 : Tree12)
    (positive1 : 0 < tree1.next_leaf_index.val) (range1 : tree1.next_leaf_index.val ≤ 1048576)
    (canonical1 : CanonicalWords11 tree1.root) (nodes1 : CanonicalNodes12 tree1.frontier)
    (shape1 : FrontierShape12 tree1.next_leaf_index tree1.frontier empty)
    (owner1 : info1.owner = pool) (writable1 : info1.is_writable = false)
    (signer1 : info1.is_signer = false) (executable1 : info1.executable = false)
    (guard1 : Guard14) (release1 : Release14)
    (borrow1 : solana_account_info.AccountInfo.try_borrow_data info1 = .ok (.Ok guard1,release1))
    (read1 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard1 =
      .ok (Array.to_slice (laneBytes3 masterBytes 1#u8 bump1 tree1)))
    (pda1 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 1#u8 bump1) pool = .ok (.Ok info1.key))
    (get1 : Slice.index_usize accounts 1#usize = .ok info1)
    (info2 : solana_account_info.AccountInfo) (bump2 : U8) (tree2 : Tree12)
    (positive2 : 0 < tree2.next_leaf_index.val) (range2 : tree2.next_leaf_index.val ≤ 1048576)
    (canonical2 : CanonicalWords11 tree2.root) (nodes2 : CanonicalNodes12 tree2.frontier)
    (shape2 : FrontierShape12 tree2.next_leaf_index tree2.frontier empty)
    (owner2 : info2.owner = pool) (writable2 : info2.is_writable = false)
    (signer2 : info2.is_signer = false) (executable2 : info2.executable = false)
    (guard2 : Guard14) (release2 : Release14)
    (borrow2 : solana_account_info.AccountInfo.try_borrow_data info2 = .ok (.Ok guard2,release2))
    (read2 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard2 =
      .ok (Array.to_slice (laneBytes3 masterBytes 2#u8 bump2 tree2)))
    (pda2 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 2#u8 bump2) pool = .ok (.Ok info2.key))
    (get2 : Slice.index_usize accounts 2#usize = .ok info2)
    (info3 : solana_account_info.AccountInfo) (bump3 : U8) (tree3 : Tree12)
    (positive3 : 0 < tree3.next_leaf_index.val) (range3 : tree3.next_leaf_index.val ≤ 1048576)
    (canonical3 : CanonicalWords11 tree3.root) (nodes3 : CanonicalNodes12 tree3.frontier)
    (shape3 : FrontierShape12 tree3.next_leaf_index tree3.frontier empty)
    (owner3 : info3.owner = pool) (writable3 : info3.is_writable = false)
    (signer3 : info3.is_signer = false) (executable3 : info3.executable = false)
    (guard3 : Guard14) (release3 : Release14)
    (borrow3 : solana_account_info.AccountInfo.try_borrow_data info3 = .ok (.Ok guard3,release3))
    (read3 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard3 =
      .ok (Array.to_slice (laneBytes3 masterBytes 3#u8 bump3 tree3)))
    (pda3 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 3#u8 bump3) pool = .ok (.Ok info3.key))
    (get3 : Slice.index_usize accounts 3#usize = .ok info3)
    (info4 : solana_account_info.AccountInfo) (bump4 : U8) (tree4 : Tree12)
    (positive4 : 0 < tree4.next_leaf_index.val) (range4 : tree4.next_leaf_index.val ≤ 1048576)
    (canonical4 : CanonicalWords11 tree4.root) (nodes4 : CanonicalNodes12 tree4.frontier)
    (shape4 : FrontierShape12 tree4.next_leaf_index tree4.frontier empty)
    (owner4 : info4.owner = pool) (writable4 : info4.is_writable = false)
    (signer4 : info4.is_signer = false) (executable4 : info4.executable = false)
    (guard4 : Guard14) (release4 : Release14)
    (borrow4 : solana_account_info.AccountInfo.try_borrow_data info4 = .ok (.Ok guard4,release4))
    (read4 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard4 =
      .ok (Array.to_slice (laneBytes3 masterBytes 4#u8 bump4 tree4)))
    (pda4 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 4#u8 bump4) pool = .ok (.Ok info4.key))
    (get4 : Slice.index_usize accounts 4#usize = .ok info4)
    (info5 : solana_account_info.AccountInfo) (bump5 : U8) (tree5 : Tree12)
    (positive5 : 0 < tree5.next_leaf_index.val) (range5 : tree5.next_leaf_index.val ≤ 1048576)
    (canonical5 : CanonicalWords11 tree5.root) (nodes5 : CanonicalNodes12 tree5.frontier)
    (shape5 : FrontierShape12 tree5.next_leaf_index tree5.frontier empty)
    (owner5 : info5.owner = pool) (writable5 : info5.is_writable = false)
    (signer5 : info5.is_signer = false) (executable5 : info5.executable = false)
    (guard5 : Guard14) (release5 : Release14)
    (borrow5 : solana_account_info.AccountInfo.try_borrow_data info5 = .ok (.Ok guard5,release5))
    (read5 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard5 =
      .ok (Array.to_slice (laneBytes3 masterBytes 5#u8 bump5 tree5)))
    (pda5 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 5#u8 bump5) pool = .ok (.Ok info5.key))
    (get5 : Slice.index_usize accounts 5#usize = .ok info5)
    (info6 : solana_account_info.AccountInfo) (bump6 : U8) (tree6 : Tree12)
    (positive6 : 0 < tree6.next_leaf_index.val) (range6 : tree6.next_leaf_index.val ≤ 1048576)
    (canonical6 : CanonicalWords11 tree6.root) (nodes6 : CanonicalNodes12 tree6.frontier)
    (shape6 : FrontierShape12 tree6.next_leaf_index tree6.frontier empty)
    (owner6 : info6.owner = pool) (writable6 : info6.is_writable = false)
    (signer6 : info6.is_signer = false) (executable6 : info6.executable = false)
    (guard6 : Guard14) (release6 : Release14)
    (borrow6 : solana_account_info.AccountInfo.try_borrow_data info6 = .ok (.Ok guard6,release6))
    (read6 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard6 =
      .ok (Array.to_slice (laneBytes3 masterBytes 6#u8 bump6 tree6)))
    (pda6 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 6#u8 bump6) pool = .ok (.Ok info6.key))
    (get6 : Slice.index_usize accounts 6#usize = .ok info6)
    (info7 : solana_account_info.AccountInfo) (bump7 : U8) (tree7 : Tree12)
    (positive7 : 0 < tree7.next_leaf_index.val) (range7 : tree7.next_leaf_index.val ≤ 1048576)
    (canonical7 : CanonicalWords11 tree7.root) (nodes7 : CanonicalNodes12 tree7.frontier)
    (shape7 : FrontierShape12 tree7.next_leaf_index tree7.frontier empty)
    (owner7 : info7.owner = pool) (writable7 : info7.is_writable = false)
    (signer7 : info7.is_signer = false) (executable7 : info7.executable = false)
    (guard7 : Guard14) (release7 : Release14)
    (borrow7 : solana_account_info.AccountInfo.try_borrow_data info7 = .ok (.Ok guard7,release7))
    (read7 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard7 =
      .ok (Array.to_slice (laneBytes3 masterBytes 7#u8 bump7 tree7)))
    (pda7 : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes 7#u8 bump7) pool = .ok (.Ok info7.key))
    (get7 : Slice.index_usize accounts 7#usize = .ok info7)
    : ∃ v : alloc.vec.Vec PoolV1PairForestLaneStateV1,
      v.val = [⟨bump0,masterBytes,0#u8,tree0⟩,⟨bump1,masterBytes,1#u8,tree1⟩,⟨bump2,masterBytes,2#u8,tree2⟩,⟨bump3,masterBytes,3#u8,tree3⟩,⟨bump4,masterBytes,4#u8,tree4⟩,⟨bump5,masterBytes,5#u8,tree5⟩,⟨bump6,masterBytes,6#u8,tree6⟩,⟨bump7,masterBytes,7#u8,tree7⟩] ∧
      checkpoint_chain72 pool master accounts = (do
        let s ← alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v
        let r ← BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s
        core.result.Result.map_err
          pair_forest.decode_checkpoint_lanes_box_v1.closure.Insts.CoreOpsFunctionFnOnceTupleBoxSlicePoolV1PairForestLaneStateV1ProgramError r ()) := by
  let v0 := alloc.vec.Vec.with_capacity PoolV1PairForestLaneStateV1 POOL_V1_PAIR_FOREST_LANE_COUNT
  have initial : v0.val.length = 0 := by rfl
  have bound0 : v0.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h0 := checkpoint_branch70 fixed pool master accounts 0#usize info0 v0 masterBytes 0#u8 bump0 tree0 empty
    nonzero (by decide) positive0 range0 canonical0 nodes0 shape0 emptyOk owner0 writable0 signer0 executable0
    guard0 release0 borrow0 read0 keyBytes pda0 get0 bound0
  obtain ⟨r0, hr0, post0⟩ := spec_returns73 _ _ h0
  obtain ⟨v1, er0, vals0, len0⟩ := post0
  subst r0
  have bound1 : v1.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h1 := checkpoint_branch70 fixed pool master accounts 1#usize info1 v1 masterBytes 1#u8 bump1 tree1 empty
    nonzero (by decide) positive1 range1 canonical1 nodes1 shape1 emptyOk owner1 writable1 signer1 executable1
    guard1 release1 borrow1 read1 keyBytes pda1 get1 bound1
  obtain ⟨r1, hr1, post1⟩ := spec_returns73 _ _ h1
  obtain ⟨v2, er1, vals1, len1⟩ := post1
  subst r1
  have bound2 : v2.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h2 := checkpoint_branch70 fixed pool master accounts 2#usize info2 v2 masterBytes 2#u8 bump2 tree2 empty
    nonzero (by decide) positive2 range2 canonical2 nodes2 shape2 emptyOk owner2 writable2 signer2 executable2
    guard2 release2 borrow2 read2 keyBytes pda2 get2 bound2
  obtain ⟨r2, hr2, post2⟩ := spec_returns73 _ _ h2
  obtain ⟨v3, er2, vals2, len2⟩ := post2
  subst r2
  have bound3 : v3.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h3 := checkpoint_branch70 fixed pool master accounts 3#usize info3 v3 masterBytes 3#u8 bump3 tree3 empty
    nonzero (by decide) positive3 range3 canonical3 nodes3 shape3 emptyOk owner3 writable3 signer3 executable3
    guard3 release3 borrow3 read3 keyBytes pda3 get3 bound3
  obtain ⟨r3, hr3, post3⟩ := spec_returns73 _ _ h3
  obtain ⟨v4, er3, vals3, len3⟩ := post3
  subst r3
  have bound4 : v4.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h4 := checkpoint_branch70 fixed pool master accounts 4#usize info4 v4 masterBytes 4#u8 bump4 tree4 empty
    nonzero (by decide) positive4 range4 canonical4 nodes4 shape4 emptyOk owner4 writable4 signer4 executable4
    guard4 release4 borrow4 read4 keyBytes pda4 get4 bound4
  obtain ⟨r4, hr4, post4⟩ := spec_returns73 _ _ h4
  obtain ⟨v5, er4, vals4, len4⟩ := post4
  subst r4
  have bound5 : v5.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h5 := checkpoint_branch70 fixed pool master accounts 5#usize info5 v5 masterBytes 5#u8 bump5 tree5 empty
    nonzero (by decide) positive5 range5 canonical5 nodes5 shape5 emptyOk owner5 writable5 signer5 executable5
    guard5 release5 borrow5 read5 keyBytes pda5 get5 bound5
  obtain ⟨r5, hr5, post5⟩ := spec_returns73 _ _ h5
  obtain ⟨v6, er5, vals5, len5⟩ := post5
  subst r5
  have bound6 : v6.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h6 := checkpoint_branch70 fixed pool master accounts 6#usize info6 v6 masterBytes 6#u8 bump6 tree6 empty
    nonzero (by decide) positive6 range6 canonical6 nodes6 shape6 emptyOk owner6 writable6 signer6 executable6
    guard6 release6 borrow6 read6 keyBytes pda6 get6 bound6
  obtain ⟨r6, hr6, post6⟩ := spec_returns73 _ _ h6
  obtain ⟨v7, er6, vals6, len6⟩ := post6
  subst r6
  have bound7 : v7.val.length < Usize.max := by
    have hm : 8 ≤ Usize.max := by scalar_tac
    omega
  have h7 := checkpoint_branch70 fixed pool master accounts 7#usize info7 v7 masterBytes 7#u8 bump7 tree7 empty
    nonzero (by decide) positive7 range7 canonical7 nodes7 shape7 emptyOk owner7 writable7 signer7 executable7
    guard7 release7 borrow7 read7 keyBytes pda7 get7 bound7
  obtain ⟨r7, hr7, post7⟩ := spec_returns73 _ _ h7
  obtain ⟨v8, er7, vals7, len7⟩ := post7
  subst r7
  refine ⟨v8, ?_, ?_⟩
  · simp_all [v0, alloc.vec.Vec.with_capacity, List.append_assoc]
  · unfold checkpoint_chain72
    dsimp only
    rw [hr0, bind_ok]
    dsimp only
    rw [hr1, bind_ok]
    dsimp only
    rw [hr2, bind_ok]
    dsimp only
    rw [hr3, bind_ok]
    dsimp only
    rw [hr4, bind_ok]
    dsimp only
    rw [hr5, bind_ok]
    dsimp only
    rw [hr6, bind_ok]
    dsimp only
    rw [hr7, bind_ok]
    rfl

#print axioms spec_returns73
#print axioms checkpoint_eight73
end AspisRefine.BorrowFix73
end
