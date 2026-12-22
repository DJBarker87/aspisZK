import compose5.Identity
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open V2.Sound V2.Sound.IOP
open scoped V2.Sound.Concrete

-- Specialise the REFINE10 canonicality lemma to the Pool translation.
private theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hlt : ∀ i : Fin 10, ∃ m, d.val[i.val]? = some m ∧ m.val < p) :
    aspis_statement.poseidon24.digest24_canonical d = Result.ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
    aspis_statement.poseidon24.digest24_canonical_loop
  have hgo : ∀ (k : ℕ) (i : Usize), i.val + k = 10 →
      aspis_statement.poseidon24.digest24_canonical_loop d i = Result.ok true := by
    intro k; induction k with
    | zero =>
      intro i hi
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hge : ¬(i.val < 10) := by omega
      simp [hge]
    | succ k ih =>
      intro i hi
      obtain ⟨m, hm, hmlt⟩ := hlt ⟨i.val, by omega⟩
      have hge_false : ¬(m ≥ aspis_core.field.P) := by
        show ¬(aspis_core.field.P.val ≤ m.val); unfold aspis_core.field.P; change ¬(p ≤ m.val); omega
      have hadd : (Std.Usize.wrapping_add i 1#usize).val + k = 10 := by
        rw [Usize.wrapping_add_val_eq]
        have h10 : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
        change (i.val + 1) % UScalar.size .Usize + k = 10
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hlt10 : i < 10#usize := by show i.val < 10; omega
      have hidx : Array.index_usize d i = Result.ok m := by
        unfold Array.index_usize; rw [show d[i]? = some m from hm]
      rw [ite_eq_left hlt10, hidx, bind_ok, ite_eq_right hge_false]
      simp only [Aeneas.Std.lift, bind_ok]
      have hstep := ih (Std.Usize.wrapping_add i 1#usize) hadd
      unfold aspis_statement.poseidon24.digest24_canonical_loop
        aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS at hstep
      simp only [Aeneas.Std.lift, bind_ok] at hstep
      exact hstep
  exact hgo 10 0#usize rfl


theorem poolChoice : pair_forest_output_lane_24 nf = .ok (.Ok 3#u8) := by
  have c := digest24_canonical_of_lt nf (by
    intro i
    fin_cases i <;> exact ⟨_,rfl,by decide⟩)
  have zero : Array.index_usize nf 0#usize = .ok 2109873211#u32 := by rfl
  unfold pair_forest_output_lane_24
  rw [c,bind_ok,ite_eq_left rfl,zero,bind_ok]
  simp only [lift,bind_ok]
  apply congrArg Result.ok
  apply congrArg core.result.Result.Ok
  apply UScalar.val_eq_imp
  simp


variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h

theorem readBytes {rb} (borrow : PoolBorrowCarried24 cb rb)
    (i : Slot) (live : readable (a i)) :
    ∃ r back, AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data (a i) = .ok (.Ok r,back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok (contents i) := by
  obtain ⟨r,back,b,hr,hb⟩ := live
  refine ⟨r,back,hr,hb.trans (congrArg Result.ok ?_)⟩
  exact (borrow.2.1 _ _ hb).trans ((borrow.1 _ _ _ hr).trans (h.bytesAt i))

theorem programAccount (eq : PoolPubkeyEqRow) (i : Slot) (own : (a i).owner = pk s program)
    (off : (a i).executable = false) :
    history.require_program_account (a i) (pk s program) (a i).is_writable = .ok (.Ok ()) := by
  unfold history.require_program_account
  have shared (x : PK) : core.cmp.impls.PartialEqShared.ne
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x x = .ok false := same eq x
  simp only [own,shared,bind_ok,Bool.false_eq_true,↓reduceIte,off,bne_self_eq_false]

def bump (b : U8) := (Array.make 1#usize [b]).to_slice
def seeds0 := (Array.make 3#usize [pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED,
  pk_mint.to_slice,bump 254#u8]).to_slice
def seeds1 := (Array.make 4#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
  pk_master.to_slice,(core.num.U64.to_le_bytes 1#u64).to_slice,bump 254#u8]).to_slice
def seeds2 := (Array.make 4#usize [pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED,
  pk_master.to_slice,bump 3#u8,bump 255#u8]).to_slice

def derived (i : Slot) (seeds : Slice (Slice U8)) :=
  AspisV2Pool.solana_pubkey.Pubkey.create_program_address seeds (pk s program) = .ok (.Ok (a i).key)

theorem derivedKey (eq : PoolPubkeyEqRow) (i : Slot) (seeds : Slice (Slice U8))
    (p : derived s h i seeds) :
    AspisV2Pool.registry.stored_bump_address_matches seeds (pk s program) (a i).key = .ok true := by
  unfold derived at p
  unfold AspisV2Pool.registry.stored_bump_address_matches
  rw [p,bind_ok]
  obtain ⟨b,r,f⟩ := eq (a i).key (a i).key
  rw [f.mpr rfl] at r
  exact r

structure Decodes : Prop where
  zero : decode_pool_v1_pair_forest_master_v1 (contents 0) = .ok (.Ok master)
  one : PairForestCheckpoint24.decode (contents 1) = .ok (.Ok checkpoint)
  two : PairForestLaneState24.decode (contents 2) = .ok (.Ok lane)
  requestOk : PairForestTerminalRequest24.decode request.to_slice = .ok (.Ok terminal)
  returned : PairForestTerminalResult24.decode response.to_slice = .ok (.Ok answer)
  pay : PaymentPublic24.encode terminal.payment = .ok (.Ok payBytes)
  next : PairForestLaneState24.encode updated = .ok laneImage

structure Lookup : Prop where
  read0 : readable (a 0)
  read1 : readable (a 1)
  masterPda : derived s h 0 seeds0
  checkpointPda : derived s h 1 seeds1
  lanePda : derived s h 2 seeds2

theorem inputSize : (inputs s h).len = 19#usize := by
  apply UScalar.val_eq_imp
  rw [Slice.len_val,Slice.length,list_eq,List.length_ofFn]; rfl

theorem accounts {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (d : Decodes) (p : Lookup s h) (o : Operations s h) :
    decode_and_validate_inputs_w24 (pk s program) (inputs s h) terminal = .ok (.Ok (master,lane)) := by
  obtain ⟨_,_,b0,d0⟩ := readBytes s h sdk.borrowCarried 0 p.read0
  obtain ⟨_,_,b1,d1⟩ := readBytes s h sdk.borrowCarried 1 p.read1
  obtain ⟨_,_,b2,d2⟩ := readBytes s h sdk.borrowCarried 2 o.lane
  have g0 := derivedKey s h sdk.pubkeyEq 0 _ p.masterPda
  have g1 := derivedKey s h sdk.pubkeyEq 1 _ p.checkpointPda
  have g2 := derivedKey s h sdk.pubkeyEq 2 _ p.lanePda
  unfold seeds0 bump at g0
  unfold seeds1 bump at g1
  unfold seeds2 bump at g2
  have t (i : Slot) (b : Bool) (f : (a i).is_writable = b) (own : (a i).owner = pk s program)
      (off : (a i).executable = false) : history.require_program_account (a i) (pk s program) b =
        .ok (.Ok ()) := f ▸ programAccount s h sdk.pubkeyEq i own off
  have m : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (a 0).key = .ok pk_master := view s _
  have ident : check_inputs_identity_w24 (a 0).key (a 1).key master checkpoint lane terminal 3#u8 =
      .ok (.Ok ()) := identity s
  unfold decode_and_validate_inputs_w24
  simp only [inputSize, show ¬ (19#usize < 4#usize) by decide,↓reduceIte,view s,bind_ok,
    show terminal.pool = program from rfl,equal32,Bool.false_eq_true,
    show PaymentPublic24.nullifier terminal.payment = .ok nf from rfl,poolChoice,
    core.result.Result.map_err,try_branch_ok,show terminal.output_lane = 3#u8 from rfl,bne_self_eq_false,
    position s h 0 0#usize rfl,position s h 1 1#usize rfl,position s h 2 2#usize rfl,
    t 0 false rfl rfl rfl,t 1 false rfl rfl rfl,t 2 true rfl rfl rfl,
    show (a 0).is_signer = false from rfl,show (a 1).is_signer = false from rfl,
    show (a 2).is_signer = false from rfl,b0,b1,b2,d0,d1,d2,d.zero,d.one,d.two,Aeneas.Std.uncurry,
    lift,show master.identity.asset_mint = pk_mint from rfl,show master.bump = 254#u8 from rfl,g0,m,
    show master.identity.pool = pk_master from rfl,o.spl.asRef,show checkpoint.sequence = 1#u64 from rfl,
    show checkpoint.bump = 254#u8 from rfl,g1,show lane.bump = 255#u8 from rfl,g2,ident]
#print axioms accounts
end V2.Compose.Step3.Capture
