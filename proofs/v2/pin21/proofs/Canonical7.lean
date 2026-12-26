import Writes7

noncomputable section
namespace V2.Pin7
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open Writes
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Image := Array U8 384#usize

/-- A master update changes the checkpoint flag, sequence and lane counters.
The input is the byte slice borrowed from the master account. -/
def Update (s : Slice U8) (image : Image) : Prop :=
  ∃ master next seqs, decode_pool_v1_pair_forest_master_v1 s = .ok (.Ok master) ∧
    encode_pool_v1_pair_forest_master_v1
      { master with
        has_checkpoint := true
        next_checkpoint_sequence := next
        last_checkpoint_lane_sequences := seqs } = .ok (.Ok image)

theorem checkpoint_update {p a ix rent}
    (h : process_pair_forest_checkpoint_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    ∃ m c len bytes image ref back s,
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
      Update s image ∧ write_checkpoint_accounts_24 c m len bytes image = .ok (.Ok ()) := by
  obtain ⟨m,c,len,bytes,image,ref,back,s,master,hm,hc,hd,hs,hdec,⟨next,seqs,henc⟩,hw⟩ :=
    checkpoint_master h
  exact ⟨m,c,len,bytes,image,ref,back,s,hm,hc,hd,hs,⟨master,next,seqs,hdec,henc⟩,hw⟩

def AtBump (s : Slice U8) (b : U8) : Prop := Slice.index_usize s 50#usize = .ok b

theorem image_bump {image : Image} {b : U8} (hb : image.val[50]? = some b) :
    AtBump image.to_slice b := by
  unfold AtBump Slice.index_usize
  have hi : image.to_slice[50#usize]? = some b := by
    change image.to_slice.val[50]? = _
    simpa only [Array.to_slice, Slice.from_val] using hb
  rw [hi]

theorem update_bump {s image b} (u : Update s image) (hb : AtBump s b) :
    AtBump image.to_slice b := by
  obtain ⟨m, _, _, hd, he⟩ := u
  have h := Result.ok_injective ((Master.decode_bump hd).symm.trans hb)
  rw [← h]
  have hx := Master.encode_bump he
  exact image_bump hx

/-- A sequence of checkpoint images for a single master. The account-write
contract identifies each written image with the next read of that account. -/
inductive Images (first : Slice U8) : Slice U8 → Prop where
  | start : Images first first
  | checkpoint {s image} : Images first s → Update s image → Images first image.to_slice

theorem images_bump {first s b} (h : Images first s) (hb : AtBump first b) : AtBump s b := by
  induction h with
  | start => exact hb
  | checkpoint _ u ih => exact update_bump u ih

theorem initial_spl {p a init mint vaultIdx payer sys rent}
    (h : finalize_initialize_w24 rt p a init mint false vaultIdx payer sys rent () =
      .ok (.Ok (), ())) :
    ∃ plan created image lanes,
      pair_forest.pool_v1_pair_forest_master_address p mint =
        .ok (plan.expected_master, plan.master_bump) ∧
      vault.pool_v1_vault_authority_address p plan.expected_master =
        .ok (plan.vault_authority, plan.vault_authority_bump) ∧
      create_initialize_accounts_24 rt p a plan mint false vaultIdx payer sys rent () =
        .ok (.Ok created, ()) ∧
      write_initialize_accounts_24 a created image lanes = .ok (.Ok ()) ∧
      ∀ s, Images image.to_slice s → AtBump s plan.vault_authority_bump := by
  obtain ⟨plan,c,image,lanes,hpl,hc,hb,hw⟩ := initial_master h
  obtain ⟨hm,ha,_⟩ := init_authority hpl
  exact ⟨plan,c,image,lanes,hm,ha,hc,hw,fun _ hist => images_bump hist (image_bump hb)⟩

/-- SDK agreement on the two seed lists for the same program and master. -/
def SearchCreates (p : PK) : Prop :=
  ∀ (seed : Slice U8) (key : PK) (b : U8),
    solana_pubkey.Pubkey.find_program_address
      (Array.make 2#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED, seed]).to_slice p =
        .ok (key, b) →
    AspisV2Pool.solana_pubkey.Pubkey.create_program_address
      (Array.make 3#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED, seed,
        (Array.make 1#usize [b]).to_slice]).to_slice p = .ok (.Ok key)

theorem stored_canonical {p master key b} (sdk : SearchCreates p)
    (ha : vault.pool_v1_vault_authority_address p master = .ok (key,b)) :
    vault.stored_vault_authority p master b = .ok (.Ok key) := by
  unfold vault.pool_v1_vault_authority_address at ha
  unfold vault.stored_vault_authority
  simp only [lift, bind_ok] at ha ⊢
  obtain ⟨seed,hs,hf⟩ := Writes.std_bind_eq_ok_iff _ _ _ |>.mp ha
  simp only [hs, bind_ok, sdk seed key b hf]

theorem payout_canonical {p master key owner exe signer writable empty hints addr used
    canonical b s m} (sdk : SearchCreates p)
    (ha : vault.pool_v1_vault_authority_address p master = .ok (canonical,b))
    (hb : AtBump s b) (hd : decode_pool_v1_pair_forest_master_v1 s = .ok (.Ok m))
    (h : vault.withdrawal_vault_authority_v1 p master key owner exe signer writable empty
      (some hints) m.vault_authority_bump = .ok (.Ok (addr,used))) :
    hints.vault_authority = b ∧ used = b ∧ addr = canonical := by
  have he := Result.ok_injective ((Master.decode_bump hd).symm.trans hb)
  rw [he] at h
  obtain ⟨hh,hu,hs,_⟩ := withdrawal_authority h
  exact ⟨hh,hu,core.result.Result.Ok.inj (Result.ok_injective
    (hs.symm.trans (stored_canonical sdk ha)))⟩

#print axioms checkpoint_update
#print axioms image_bump
#print axioms update_bump
#print axioms images_bump
#print axioms initial_spl
#print axioms stored_canonical
#print axioms payout_canonical
end V2.Pin7
