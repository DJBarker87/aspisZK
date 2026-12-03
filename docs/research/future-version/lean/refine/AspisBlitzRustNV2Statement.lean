import AspisBlitzRustNV1Public
import AspisBlitzRustCleanAccept
import AspisSemBEmptyRoot
import AspisSemanticFeePartial

/-! Steps 3 & 4 (JOB nonvac): Concrete emitted Rust withdrawal statement `nvStatement d`,
`nv_semantic_public`, `nv_transition_consistent` (proving `TransitionConsistent` for all
20 frontier levels via symbolic induction using `SemBFact_empty_root`), and `nv_input_image`
(proving `InputImage` via `BindPublicEmission.public_withdrawal_model_bytes` +
`nv_parseSummed` + `nv_proof_erase_eq_baseMsgs`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Semantic
open AspisRefine.Semantic.BindPublicEmission
open AspisR1 OraclePortCompactDraft OraclePortStoredExperimentC4
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
open aspis_statement.pool_v1.payment_relation
open AspisBlitzRustConvW14
attribute [local instance] Classical.propDecidable

def m31Of (x : HonestSpend.M31) : aspis_core.field.M31 :=
  U32.ofNatCore x.val (by
    have h := x.val_lt
    change x.val < 2147483647 at h
    change x.val < 2 ^ 32
    omega)

theorem m31Of_canon (x : HonestSpend.M31) : CanonM31 (m31Of x) := by
  change (m31Of x).val < 2147483647
  have h := x.val_lt
  change x.val < 2147483647 at h
  simpa [m31Of] using h

theorem absM31_m31Of (x : HonestSpend.M31) : absM31 (m31Of x) = x := by
  unfold absM31 m31Of
  simp [ZMod.natCast_zmod_val]

def digestOf (dg : R0P.Digest HonestSpend.M31) : Array aspis_core.field.M31 8#usize :=
  Aeneas.Std.Array.from (List.ofFn (fun j : Fin 8 => m31Of (dg j))) (by simp)

theorem digestOf_mem_canon (dg : R0P.Digest HonestSpend.M31)
    (x : aspis_core.field.M31) (hx : x ∈ (digestOf dg).val) : CanonM31 x := by
  simp only [digestOf, Array.from_val, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact m31Of_canon (dg j)

theorem absDigest_digestOf (dg : R0P.Digest HonestSpend.M31) :
    absDigest (digestOf dg) = dg := by
  funext j
  unfold absDigest
  have hget : (Semantic.arrayAt (digestOf dg) j) = m31Of (dg j) := by
    simp only [Semantic.arrayAt, digestOf, Array.from_val, List.getElem_ofFn]
  rw [hget]
  exact absM31_m31Of (dg j)

def bytes32Of (b : SemanticPublicWire.Bytes32) : Array U8 32#usize :=
  Aeneas.Std.Array.from (b.val.map u8Of) (by simp [b.property])

theorem byteAbs_u8Of (b : AspisV8R19.DuplexFrames.Byte) : byteAbs (u8Of b) = b := by
  apply Fin.ext
  simp [byteAbs, u8Of]

theorem bytes32Of_map_byteAbs (b : SemanticPublicWire.Bytes32) :
    (bytes32Of b).val.map byteAbs = b.val := by
  simp only [bytes32Of, Array.from_val, List.map_map]
  have hfun : (byteAbs ∘ u8Of) = id := by
    funext x
    exact byteAbs_u8Of x
  rw [hfun, List.map_id]

def emptyRootsRust : Array (Array aspis_core.field.M31 8#usize) 20#usize :=
  Aeneas.Std.Array.from
    (List.ofFn (fun level : Fin 20 =>
      Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨level.val, by scalar_tac⟩))
    (by simp)

def emptyRoot20Rust : Array aspis_core.field.M31 8#usize :=
  Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨20, by scalar_tac⟩

theorem emptyRootsRust_at (i : Fin 20) :
    Semantic.arrayAt emptyRootsRust ⟨i.val, by have := i.isLt; scalar_tac⟩ =
      Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by have := i.isLt; scalar_tac⟩ := by
  simp only [Semantic.arrayAt, emptyRootsRust, Array.from_val, List.getElem_ofFn]

theorem emptyRootsRust_canon (i : Fin (20#usize).val) :
    ∀ x ∈ (Semantic.arrayAt emptyRootsRust i).val, CanonM31 x := by
  intro x hx
  have hi : i.val < 20 := by have := i.isLt; scalar_tac
  have heq : Semantic.arrayAt emptyRootsRust i =
      Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩ :=
    emptyRootsRust_at ⟨i.val, hi⟩
  rw [heq] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj8 : j < 8 := by
    have hp := (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by scalar_tac⟩).property
    have h8 : (8#usize).val = 8 := by scalar_tac
    omega
  exact (semB_empty_table ⟨i.val, by omega⟩ ⟨j, hj8⟩).1

theorem absFrontier_emptyRootsRust : absFrontier emptyRootsRust = emptyRootsModel := by
  funext level j
  unfold absFrontier absDigest emptyRootsModel
  have heq : Semantic.arrayAt emptyRootsRust ⟨level.val, by have := level.isLt; scalar_tac⟩ =
      Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨level.val, by have := level.isLt; scalar_tac⟩ :=
    emptyRootsRust_at level
  change absM31 (Semantic.arrayAt (Semantic.arrayAt emptyRootsRust ⟨level.val, by have := level.isLt; scalar_tac⟩)
      ⟨j.val, by have := j.isLt; scalar_tac⟩) = _
  rw [heq]
  unfold absM31
  have h := (semB_empty_table level.castSucc j).2
  simp only [Fin.val_castSucc] at h
  rw [h]

def nvNextFrontierRust (d : HonestSpend.Data) :
    Array (Array aspis_core.field.M31 8#usize) 20#usize :=
  Aeneas.Std.Array.from
    (List.ofFn (fun level : Fin 20 =>
      if level.val = 0 then digestOf (HonestSpend.outputPair d)
      else Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨level.val, by scalar_tac⟩))
    (by simp)

theorem nvNextFrontierRust_at (d : HonestSpend.Data) (i : Fin 20) :
    Semantic.arrayAt (nvNextFrontierRust d) ⟨i.val, by have := i.isLt; scalar_tac⟩ =
      if i.val = 0 then digestOf (HonestSpend.outputPair d)
      else Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨i.val, by have := i.isLt; scalar_tac⟩ := by
  simp only [Semantic.arrayAt, nvNextFrontierRust, Array.from_val, List.getElem_ofFn]

theorem nvNextFrontierRust_canon (d : HonestSpend.Data) (i : Fin (20#usize).val) :
    ∀ x ∈ (Semantic.arrayAt (nvNextFrontierRust d) i).val, CanonM31 x := by
  intro x hx
  have hi : i.val < 20 := by have := i.isLt; scalar_tac
  have heq := nvNextFrontierRust_at d ⟨i.val, hi⟩
  change x ∈ (Semantic.arrayAt (nvNextFrontierRust d) ⟨i.val, by scalar_tac⟩).val at hx
  rw [heq] at hx
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0] at hx
    exact digestOf_mem_canon (HonestSpend.outputPair d) x hx
  · rw [ite_eq_right h0] at hx
    exact emptyRootsRust_canon i x (by
      change x ∈ (Semantic.arrayAt emptyRootsRust ⟨i.val, by scalar_tac⟩).val
      rw [emptyRootsRust_at ⟨i.val, hi⟩]
      exact hx)

theorem absFrontier_nvNextFrontierRust (d : HonestSpend.Data) :
    absFrontier (nvNextFrontierRust d) =
      fun level => if level.val = 0 then HonestSpend.outputPair d else emptyRootsModel level := by
  funext level j
  unfold absFrontier absDigest
  change absM31 (Semantic.arrayAt (Semantic.arrayAt (nvNextFrontierRust d)
      ⟨level.val, by have := level.isLt; scalar_tac⟩) ⟨j.val, by have := j.isLt; scalar_tac⟩) = _
  rw [nvNextFrontierRust_at d level]
  by_cases h0 : level.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    have := congrFun (absDigest_digestOf (HonestSpend.outputPair d)) j
    simpa [absDigest] using this
  · rw [ite_eq_right h0, ite_eq_right h0]
    unfold absM31 emptyRootsModel
    have h := (semB_empty_table level.castSucc j).2
    simp only [Fin.val_castSucc] at h
    rw [h]

def nvCheckpointAcct : Array U8 32#usize :=
  bytes32Of ⟨(4 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvLaneAcct : Array U8 32#usize :=
  bytes32Of ⟨(5 : Fin 256) :: List.replicate 31 0, by simp⟩

def nvOutputLane (d : HonestSpend.Data) : U8 :=
  U8.ofNatCore (((HonestSpend.statement d).nullifier 0).val % 8) (by change _ < 2 ^ 8; omega)

def nvLiveSnapshot (d : HonestSpend.Data) : PoolV1PairLiveSnapshotV1 where
  pool := bytes32Of d.pool
  deployment_domain := bytes32Of d.domain
  sequence := 0#u64
  next_pair_index := 0#u64
  current_root := emptyRoot20Rust
  frontier := emptyRootsRust

def nvAfterstate (d : HonestSpend.Data) : PoolV1PairVerifiedAfterstateV1 where
  next_pair_index := 1#u64
  next_root := digestOf (HonestSpend.statement d).nextRoot
  next_frontier := nvNextFrontierRust d

def nvLaneTransition (d : HonestSpend.Data) : PoolV1PairLatePublicStatementV1 where
  live_snapshot := nvLiveSnapshot d
  candidate_afterstate := nvAfterstate d

def nvWithdrawalPub (d : HonestSpend.Data) : PoolV1WithdrawalPublicV1 where
  pool := bytes32Of d.pool
  deployment_domain := bytes32Of d.domain
  anchor_sequence := 0#u64
  anchor_root := digestOf (HonestSpend.statement d).anchor
  nullifier := digestOf (HonestSpend.statement d).nullifier
  asset_id := m31Of d.asset
  amount := 1#u32
  destination_token_account := bytes32Of d.destination
  change_commitment := digestOf (HonestSpend.change d)
  fee_amount := 0#u32
  fee_payout_token_account := Array.repeat 32#usize 0#u8
  delivery_digest := Array.repeat 32#usize 0#u8

def nvCommonRust (d : HonestSpend.Data) : PoolV1PairForestTerminalCommonV1 where
  master_account := bytes32Of d.pool
  checkpoint_account := nvCheckpointAcct
  selected_lane_account := nvLaneAcct
  output_lane := nvOutputLane d
  checkpoint_sequence := 0#u64
  historical_global_anchor := digestOf (HonestSpend.statement d).anchor
  lane_transition := nvLaneTransition d

def nvStatement (d : HonestSpend.Data) : PoolV1PairForestTerminalStatementV1 :=
  .Withdrawal (nvCommonRust d) (nvWithdrawalPub d)

def nvEmittedPub (d : HonestSpend.Data) : Join.Public :=
  .Withdrawal (nvWithdrawalPub d) (nvLaneTransition d)

theorem nv_semantic_public (d : HonestSpend.Data) :
    PoolV1PairForestTerminalStatementV1.semantic_public (nvStatement d) = .ok (nvEmittedPub d) := rfl

theorem nv_r0_semantic (d : HonestSpend.Data) :
    r0.Public.semantic (nvEmittedPub d) =
      withdrawal_public (nvWithdrawalPub d) (nvLaneTransition d) := rfl

def nvProofSlice (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) : Slice U8 :=
  Slice.from ((nvStored d n0 n1 n2).wire.map u8Of) (by
    rw [List.length_map, nv_wire_length d n0 n1 n2]
    scalar_tac)

theorem nv_proofSlice_len (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    (nvProofSlice d n0 n1 n2).val.length = 55815 := by
  simp only [nvProofSlice, Slice.from_val, List.length_map, nv_wire_length]

theorem nv_codecModelBytes (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    codecModelBytes (nvProofSlice d n0 n1 n2) = (nvStored d n0 n1 n2).wire := by
  simp only [codecModelBytes, nvProofSlice, Slice.from_val, List.map_map]
  have hfun : (fun x : AspisV8R19.DuplexFrames.Byte =>
      (⟨(u8Of x).val, by have hb := U8.le_max (u8Of x); change (u8Of x).val ≤ 255 at hb; omega⟩ :
        AspisR1.RetainedFieldByteCodec.Byte)) = id := by
    funext x
    apply Fin.ext
    simp [u8Of]
  simpa [Function.comp_def] using congrArg (fun f => (nvStored d n0 n1 n2).wire.map f) hfun |>
    fun h => by simpa [List.map_id] using h

/-! ### Step 4: `TransitionConsistent` for `nvEmittedPub d` -/

private theorem usize_size_gt_96_s2 : 96 < UScalar.size UScalarTy.Usize := by
  rw [UScalar.size_def]
  change 96 < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem range20_next_s2 (i : Usize) (hi : i.val < 20) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) =
      .ok (some i, { start := Usize.wrapping_add i 1#usize, «end» := 20#usize }) := by
  have hw := usize_size_gt_96_s2
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) ({ start := i, «end» := 20#usize }) (by
      change i.val < (20#usize).val; scalar_tac)
  have res : ∀ {α : Type} (m : Result α) (p : α → Prop), WP.spec m p → ∃ a, m = .ok a ∧ p a := by
    intro α m p hm
    cases h : m with
    | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
    | vis e k => simp [h] at hm
    | div => simp [h] at hm
  obtain ⟨⟨o, r⟩, he, ho, hstart, hend⟩ := res _ _ hs
  subst o
  have hr : r = ({ start := Usize.wrapping_add i 1#usize, «end» := 20#usize } :
      core.ops.range.Range Usize) := by
    cases r with
    | mk rs re =>
      simp only at hstart hend
      have h1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        simp only [show (1#usize).val = 1 from by scalar_tac]
        exact Nat.mod_eq_of_lt (by omega)
      have e1 : rs = Usize.wrapping_add i 1#usize := UScalar.eq_of_val_eq (by rw [h1]; exact hstart)
      subst e1; subst hend; rfl
  simpa only [hr] using he

private theorem range20_none_s2 (i : Usize) (hi : 20 ≤ i.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) =
      .ok (none, { start := i, «end» := 20#usize }) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) ({ start := i, «end» := 20#usize }) (by
      change (20#usize).val ≤ i.val; scalar_tac)
  cases h : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ({ start := i, «end» := 20#usize } : core.ops.range.Range Usize) with
  | ret p =>
    simp only [h, WP.spec_ok] at hs
    rcases p with ⟨o, r⟩
    rcases hs with ⟨rfl, rfl⟩
    rfl
  | vis e k => simp [h] at hs
  | div => simp [h] at hs

private theorem spec_result_s2 {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

private theorem m31_slice_eq_s2 (a b : Slice aspis_core.field.M31) :
    core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b (by
      intro x y
      simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, bind_tc_eq])
  obtain ⟨out, he, hp⟩ := spec_result_s2 hs
  rw [he]
  cases out <;> simp_all

private theorem m31_array_eq_s2 {n : Usize} (a b : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      .ok (decide (a.val = b.val)) := by
  have hs := m31_slice_eq_s2 (Array.to_slice a) (Array.to_slice b)
  simpa only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice, Slice.eq_iff, Slice.length, Array.length, Slice.from, Slice.val,
    Data.ListN.ListN.from_to_inverse] using hs

private theorem m31_array_ne_refl {n : Usize} (a : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.ne
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne, m31_array_eq_s2, bind_tc_eq]

private theorem u64_zero_wrapping_shr_u32 (c : U32) (hc : c.val < 20) :
    U64.wrapping_shr 0#u64 c = 0#u64 := by
  have hk : ∀ n : Fin 20, c.val = n.val → U64.wrapping_shr 0#u64 c = 0#u64 := by
    intro n hn
    have ec : c = U32.ofNatCore n.val (by change n.val < 2 ^ 32; have := n.isLt; omega) :=
      UScalar.eq_of_val_eq (by simpa using hn)
    rw [ec]
    fin_cases n <;> rfl
  exact hk ⟨c.val, hc⟩ rfl

private theorem validate_transition_loop_tail
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (d : HonestSpend.Data) (k : Usize) (hk1 : 1 ≤ k.val) (hk20 : k.val ≤ 20) :
    validate_transition_loop { start := k, «end» := 20#usize }
      emptyRootsRust (nvNextFrontierRust d) 0#u64 0#usize = .ok (.Ok ()) := by
  by_cases hlt : k.val < 20
  · have hnext := range20_next_s2 k hlt
    have hknext_val : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      have hw := usize_size_gt_96_s2
      rw [Usize.wrapping_add_val_eq]
      simp only [show (1#usize).val = 1 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    have hkne0 : ¬ (k = 0#usize) := by scalar_tac
    have hknlt0 : ¬ (k < 0#usize) := by scalar_tac
    have hcast_val : (UScalar.cast UScalarTy.U32 k).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change k.val < 2 ^ 32; omega)
    have hshr : U64.wrapping_shr 0#u64 (UScalar.cast UScalarTy.U32 k) = 0#u64 :=
      u64_zero_wrapping_shr_u32 (UScalar.cast UScalarTy.U32 k) (by omega)
    have hand0 : (0#u64 &&& 1#u64) = 0#u64 := by decide
    have her := SemBFact_empty_root ContractMap k
    rw [dite_eq_left (by omega)] at her
    obtain ⟨out, hout, _, hval⟩ := her
    have hout_eq : out = Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨k.val, by scalar_tac⟩ := by
      have hlookup : Array.index_usize constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 k =
          .ok (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨k.val, by scalar_tac⟩) :=
        array_index_at constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 k (by scalar_tac)
      have hdirect : aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root k =
          .ok (Semantic.arrayAt constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 ⟨k.val, by scalar_tac⟩) := by
        simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root, hlookup, bind_ok]
        exact semB_m31_map ContractMap _
      exact Result.ok_injective (hout.symm.trans hdirect)
    have hidx : Array.index_usize (nvNextFrontierRust d) k = .ok out := by
      rw [array_index_at (nvNextFrontierRust d) k (by scalar_tac)]
      congr 1
      rw [hout_eq]
      have hat := nvNextFrontierRust_at d ⟨k.val, hlt⟩
      rw [ite_eq_right (by omega : k.val ≠ 0)] at hat
      exact hat
    have hbody : validate_transition_loop.body emptyRootsRust (nvNextFrontierRust d) 0#u64 0#usize
        { start := k, «end» := 20#usize } =
        .ok (.cont { start := Usize.wrapping_add k 1#usize, «end» := 20#usize }) := by
      unfold validate_transition_loop.body
      rw [hnext]
      simp! only [hkne0, false_and, ↓reduceIte, hknlt0, hshr, hand0, lift, bind_tc_eq,
        Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry, hout, hidx, m31_array_ne_refl,
        Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true]
    unfold validate_transition_loop
    rw [loop.eq_1, hbody]
    simp only [bind_ok]
    exact validate_transition_loop_tail ContractMap d (Usize.wrapping_add k 1#usize)
      (by omega) (by omega)
  · have hge : 20 ≤ k.val := by omega
    have hbody : validate_transition_loop.body emptyRootsRust (nvNextFrontierRust d) 0#u64 0#usize
        { start := k, «end» := 20#usize } = .ok (.done (.Ok ())) := by
      unfold validate_transition_loop.body
      rw [range20_none_s2 k hge]
      simp! only [bind_tc_eq, bind_ok]
    unfold validate_transition_loop
    rw [loop.eq_1, hbody]
    simp only [bind_ok]
termination_by 20 - k.val
decreasing_by omega

/-- Step 4: `TransitionConsistent` holds for our concrete withdrawal statement `nvEmittedPub d`. -/
theorem nv_transition_consistent
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (d : HonestSpend.Data) :
    ∀ sp, r0.Public.semantic (nvEmittedPub d) = .ok sp → TransitionConsistent sp := by
  intro sp hsp
  simp only [nvEmittedPub, r0.Public.semantic, withdrawal_public] at hsp
  have esp := Result.ok_injective hsp
  subst esp
  refine ⟨rfl, by change (0#u64).val < 1048576; scalar_tac, ?_⟩
  intro carry hcarry
  have hcarry0 : bounded_append_carry 0#u64 = .ok 0#usize := by
    obtain ⟨out, hout, _, heq⟩ := SemBFact_bounded_append_carry 0#u64
    have hz : R0P.digestCarry (0#u64).val = 0 := by
      change R0P.digestCarry 0 = 0
      unfold R0P.digestCarry
      rw [R0P.digestTrailingOnes, ite_eq_left (by decide)]
    rw [hz] at heq
    have h0 : out = 0#usize := UScalar.eq_of_val_eq (by simpa using heq)
    simpa [h0] using hout
  have ec : carry = 0#usize := Result.ok_injective (hcarry.symm.trans hcarry0)
  subst ec
  have hw0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    have hw := usize_size_gt_96_s2
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    simp only [show (0#usize).val = 0 from by scalar_tac, show (1#usize).val = 1 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  have hbody0 : validate_transition_loop.body emptyRootsRust (nvNextFrontierRust d) 0#u64 0#usize
      { start := 0#usize, «end» := 20#usize } =
      .ok (.cont { start := 1#usize, «end» := 20#usize }) := by
    unfold validate_transition_loop.body
    rw [range20_next_s2 0#usize (by scalar_tac), hw0]
    have h0lt20 : 0#usize < 20#usize := by scalar_tac
    simp! only [h0lt20, ↓reduceIte, and_self, bind_tc_eq, bind_ok]
  change validate_transition_loop { start := 0#usize, «end» := 20#usize }
    emptyRootsRust (nvNextFrontierRust d) 0#u64 0#usize = .ok (.Ok ())
  unfold validate_transition_loop
  rw [loop.eq_1, hbody0]
  simp only [bind_ok]
  exact validate_transition_loop_tail ContractMap d 1#usize (by scalar_tac) (by scalar_tac)

/-! ### Step 3 (InputImage): `absPublic` and `InputImage` for `nvEmittedPub d` and `nvProofSlice` -/

private theorem nv_withdrawalWire_eq (d : HonestSpend.Data) :
    withdrawalWire (nvWithdrawalPub d) (nvLaneTransition d) = nvWire d := by
  have hbytes32 : ∀ b : SemanticPublicWire.Bytes32,
      (⟨(bytes32Of b).val.map byteAbs, by simp [(bytes32Of b).property]⟩ :
        SemanticPublicWire.Bytes32) = b :=
    fun b => Subtype.ext (bytes32Of_map_byteAbs b)
  have hidx0 : absIndex 0#u64 = 0 := by
    apply Fin.ext; simp [absIndex]
  have hfee0 : absWord 0#u32 = 0 := by
    apply Fin.ext; simp [absWord, codecRawWord]
  have hz32 : absBytes32 (Array.repeat 32#usize 0#u8) = fun _ => 0 := by
    funext i; exact (payout_zero_iff (Array.repeat 32#usize 0#u8)).mp rfl i
  have hamt : absM31 1#u32 = 1 := by simp [absM31]
  simp only [withdrawalWire, nvWire, nvCommon, nvWithdrawalPub, nvLaneTransition,
    nvLiveSnapshot, nvAfterstate, absDigest_digestOf, absM31_m31Of,
    absFrontier_emptyRootsRust, absFrontier_nvNextFrontierRust,
    hbytes32, hidx0, hfee0, hz32, hamt]
  rfl

theorem nv_absPublic (d : HonestSpend.Data) :
    Semantic.absPublic (nvEmittedPub d) = .ok (some (nvPublic d)) := by
  have hc : ∀ x ∈ (nvWithdrawalPub d).anchor_root.val ++ (nvWithdrawalPub d).nullifier.val ++
      [(nvWithdrawalPub d).asset_id] ++ (nvWithdrawalPub d).change_commitment.val ++
      [(nvWithdrawalPub d).amount], CanonM31 x := by
    intro x hx
    simp only [nvWithdrawalPub, List.mem_append, List.mem_singleton] at hx
    rcases hx with (((hx | hx) | rfl) | hx) | rfl
    · exact digestOf_mem_canon _ x hx
    · exact digestOf_mem_canon _ x hx
    · exact m31Of_canon d.asset
    · exact digestOf_mem_canon _ x hx
    · change (1#u32).val < 2147483647; decide
  have ht : CanonTransitionBytes (nvLaneTransition d) := by
    refine ⟨emptyRootsRust_canon, digestOf_mem_canon _, nvNextFrontierRust_canon d⟩
  have hfee : CanonicalFee (nvWithdrawalPub d).fee_amount (nvWithdrawalPub d).fee_payout_token_account := by
    simp [CanonicalFee, nvWithdrawalPub]
  have hlt : (nvWithdrawalPub d).fee_amount.val < 2 ^ 30 := by
    change (0#u32).val < 2 ^ 30; decide
  obtain ⟨out, hout, hbytes⟩ :=
    public_withdrawal_model_bytes (nvWithdrawalPub d) (nvLaneTransition d) hc ht hfee hlt
  rw [nv_withdrawalWire_eq d] at hbytes
  unfold Semantic.absPublic nvEmittedPub
  rw [hout]
  simp only [bind_ok]
  congr 1
  have hmap : (out.val.map fun (b : U8) =>
      (⟨b.val, by have := U8.le_max b; change b.val ≤ 255 at this; omega⟩ :
        AspisV8R19.DuplexFrames.Byte)) = nvPubBytes d := by
    exact hbytes
  rw [hmap]
  unfold publicOfBytes
  have hfit : 79 + (nvPubBytes d).length ≤ SelectedTranscriptParams.L := by
    rw [nvPubBytes_length d]
    change 79 + 1600 ≤ 131072
    omega
  rw [dite_eq_left hfit]
  congr 1

/-- Step 3 (InputImage): `nvEmittedPub d` and `nvProofSlice d n0 n1 n2` match `nvInput d n0 n1 n2`. -/
theorem nv_input_image (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    InputImage (nvEmittedPub d) (nvProofSlice d n0 n1 n2) (nvInput d n0 n1 n2) := by
  refine ⟨nvPublic d, nvStored d n0 n1 n2, nv_absPublic d, ?_, ?_, rfl, ?_⟩
  · rw [nv_codecModelBytes]
    exact nv_parseSummed d n0 n1 n2
  · exact (nv_codecModelBytes d n0 n1 n2).symm
  · intro j hj
    rw [nv_codecModelBytes]
    exact nv_proof_erase_eq_baseMsgs d n0 n1 n2 j hj

#check @nv_semantic_public
#check @nv_transition_consistent
#check @nv_input_image
#print axioms nv_transition_consistent
#print axioms nv_input_image
end AspisBlitzRustNV
end
