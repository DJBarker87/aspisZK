import funds5.Lanes
import funds5.Forest
import funds4.NativePoolHandlers24
import funds5.Salt
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds.UtxoConservation24 V2.Funds.MerkleForest24
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds2.VaultCustody24 V2.Funds2.MarkerUniqueness24
open V2.Funds.DoubleSpend V2.Funds2.TheoremA5V2Pin2
variable {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}

open aspis_statement.pool_v1.pair_forest_accounts

-- The proof overlay keeps every account and lane-image index equation.
def InitWrites (s t : State) (accounts : Slice AI) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 928#usize)) : Prop :=
  ∀ (m l0 l1 l2 l3 l4 l5 l6 l7 : AI) (b0 b1 b2 b3 b4 b5 b6 b7 : Array U8 928#usize),
    Slice.index_usize accounts 0#usize = .ok m →
    Slice.index_usize accounts 1#usize = .ok l0 → Slice.index_usize lanes 0#usize = .ok b0 →
    Slice.index_usize accounts 2#usize = .ok l1 → Slice.index_usize lanes 1#usize = .ok b1 →
    Slice.index_usize accounts 3#usize = .ok l2 → Slice.index_usize lanes 2#usize = .ok b2 →
    Slice.index_usize accounts 4#usize = .ok l3 → Slice.index_usize lanes 3#usize = .ok b3 →
    Slice.index_usize accounts 5#usize = .ok l4 → Slice.index_usize lanes 4#usize = .ok b4 →
    Slice.index_usize accounts 6#usize = .ok l5 → Slice.index_usize lanes 5#usize = .ok b5 →
    Slice.index_usize accounts 7#usize = .ok l6 → Slice.index_usize lanes 6#usize = .ok b6 →
    Slice.index_usize accounts 8#usize = .ok l7 → Slice.index_usize lanes 7#usize = .ok b7 →
    account_write.write_account_data_v1 m 0#usize 384#usize (Array.to_slice master) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l0 0#usize 928#usize (Array.to_slice b0) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l1 0#usize 928#usize (Array.to_slice b1) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l2 0#usize 928#usize (Array.to_slice b2) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l3 0#usize 928#usize (Array.to_slice b3) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l4 0#usize 928#usize (Array.to_slice b4) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l5 0#usize 928#usize (Array.to_slice b5) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l6 0#usize 928#usize (Array.to_slice b6) = .ok (.Ok ()) →
    account_write.write_account_data_v1 l7 0#usize 928#usize (Array.to_slice b7) = .ok (.Ok ()) →
    ∃ s0 s1 s2 s3 s4 s5 s6 s7, WriteAt s s0 m 0#usize 384#usize (Array.to_slice master) ∧
      WriteAt s0 s1 l0 0#usize 928#usize (Array.to_slice b0) ∧
      WriteAt s1 s2 l1 0#usize 928#usize (Array.to_slice b1) ∧
      WriteAt s2 s3 l2 0#usize 928#usize (Array.to_slice b2) ∧
      WriteAt s3 s4 l3 0#usize 928#usize (Array.to_slice b3) ∧
      WriteAt s4 s5 l4 0#usize 928#usize (Array.to_slice b4) ∧
      WriteAt s5 s6 l5 0#usize 928#usize (Array.to_slice b5) ∧
      WriteAt s6 s7 l6 0#usize 928#usize (Array.to_slice b6) ∧
      WriteAt s7 t l7 0#usize 928#usize (Array.to_slice b7)

theorem init_root {key : PK} (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2i) :
    ∃ rent c m lanes, write_initialize_accounts_24 a c m lanes = .ok (.Ok ()) ∧
      ∀ created, AtomPoolOwnerWriteRow24 p pre created → InitWrites created post a m lanes →
        Nonempty (RefinedRootWitness24 p key vs nv enc cb rb cl rent pre post .neutral) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent,⟨⟩,_,h⟩ := dispatch
  obtain ⟨c,m,lanes,write⟩ := initialize_calls h
  refine ⟨rent,c,m,lanes,write,?_⟩
  intro created cpi steps
  refine ⟨.as2i a ix proc magic created cpi c m lanes write ?_⟩
  intro master l0 l1 l2 l3 l4 l5 l6 l7 b0 b1 b2 b3 b4 b5 b6 b7
    pm pl0 pb0 pl1 pb1 pl2 pb2 pl3 pb3 pl4 pb4 pl5 pb5 pl6 pb6 pl7 pb7 hm h0 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7,f,g0,g1,g2,g3,g4,g5,g6,g7⟩ :=
    steps master l0 l1 l2 l3 l4 l5 l6 l7 b0 b1 b2 b3 b4 b5 b6 b7
    pm pl0 pb0 pl1 pb1 pl2 pb2 pl3 pb3 pl4 pb4 pl5 pb5 pl6 pb6 pl7 pb7 hm h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,f hm,g0 h0,g1 h1,g2 h2,g3 h3,g4 h4,g5 h5,g6 h6,g7 h7⟩

theorem checkpoint_root (st : ForestSnapshot24)
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .as2c)
    (ma : AccountsMatchState24 cb cl pre a) (row : PoolBorrowCarried24 cb rb) :
    ∃ rent m c master lanes ck len bytes image,
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      decode_pool_v1_pair_forest_master_v1 (bytesAt pre m.key) = .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      encode_checkpoint_24 ck = .ok bytes ∧ ck.sequence = master.next_checkpoint_sequence ∧
      write_checkpoint_accounts_24 c m len bytes image = .ok (.Ok ()) ∧
      (TracksLanes lanes pre st → PairForestCheckpoint24.decode (Array.to_slice bytes) = .ok (.Ok ck) →
        Publication st master.next_checkpoint_sequence (Array.to_slice bytes)) ∧
      ∀ created mid, AtomPoolOwnerWriteRow24 p pre created →
        WriteAt created mid c 0#usize 200#usize (Array.to_slice bytes) →
        WriteAt mid post m 0#usize 384#usize (Array.to_slice image) →
        Nonempty (RefinedRootWitness24 p m.key vs nv enc cb rb cl rent pre post
          (.as2c master.next_checkpoint_sequence)) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨rent,⟨⟩,_,h⟩ := dispatch
  obtain ⟨m,c,len,bytes,img,ref,back,s,master,lanes,ck,hm,hc,borrow,deref,decode,range,read,
    seq,encode,write⟩ := checkpoint_calls h
  rw [borrowed_bytes ma row hm borrow deref] at decode
  refine ⟨rent,m,c,master,lanes,ck,len,bytes,img,hm,hc,decode,range,encode,seq,write,?_,?_⟩
  · intro inv round
    have sub : AccountsMatchState24 cb cl pre lanes := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at range
      split at range
      · rw [← Result.ok_injective range]
        intro i hi
        simp only [Slice.from_val,List.slice,List.getElem_take,List.getElem_drop]
        apply ma
      · simp at range
    obtain ⟨roots,eq,links⟩ := all_lanes sub row inv read
    exact ⟨roots,ck,round,seq,eq,links⟩
  · intro created mid cpi first second
    obtain ⟨f,g,_⟩ := write_checkpoint_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ write
    exact ⟨.as2c _ a ix proc magic created cpi c m len bytes img write ⟨mid,first f,second g⟩⟩

#print axioms init_root
#print axioms checkpoint_root
end V2.Funds5
