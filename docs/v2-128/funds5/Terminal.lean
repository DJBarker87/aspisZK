import funds5.Marker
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

theorem write_shape {s t ai lo hi b k} (w : WriteAccountDataEffect24 s t ai lo hi b)
    (shape : MarkerShape p k s) : MarkerShape p k t := by
  obtain ⟨ord,fit,len,own,_,bytes,frame⟩ := w
  by_cases e : k = ai.key
  · subst k
    exact ⟨own.trans shape.1, by rw [bytes,spliceBytes_length (by omega),shape.2]⟩
  · unfold MarkerShape
    rw [frame k e]
    exact shape

theorem page_shape {s t ai w k} (e : WriteRootPageEffectLink24 ai w s t)
    (shape : MarkerShape p k s) : MarkerShape p k t := by
  cases w with
  | AppendOne _ _ _ =>
    obtain ⟨u,f,g⟩ := e
    exact write_shape g (write_shape f shape)
  | OneRootPrefix _ | TwoRootPrefix _ => exact write_shape e shape

theorem pay_shape {s t v d n k} (e : TransferLamportsEffect24 s t v d n)
    (shape : MarkerShape p k s) : MarkerShape p k t := by
  obtain ⟨_,_,o,b,_,o',b',_,frame⟩ := e
  unfold MarkerShape
  by_cases h : k = v.key
  · subst k; rw [o,b]; exact shape
  by_cases g : k = d.key
  · subst k; rw [o',b']; exact shape
  rw [frame k h g]
  exact shape

theorem settle_shape {s t i wd w f k} (e : SettleCustodyNativeEffectLink24 a i wd w f s t)
    (shape : MarkerShape p k s) : MarkerShape p k t := by
  rcases w with _ | (_ | wp) <;> rcases f with _ | (_ | fp) <;> try exact False.elim e
  · exact (show t = s from e).symm ▸ shape
  · obtain ⟨_,_,_,_,h⟩ := e; exact pay_shape h shape
  · obtain ⟨_,_,_,_,h⟩ := e; exact pay_shape h shape
  · obtain ⟨_,_,_,_,_,_,_,h,g⟩ := e; exact pay_shape g (pay_shape h shape)

-- The page index, page operation and marker bytes are fixed by the handler.
def TerminalWrites (a : Slice AI) (i : Usize) (bytes : Array U8 928#usize)
    (nf : Array U8 40#usize) (mode : SpendPageMode24) (old next : Array aspis_core.field.M31 10#usize)
    (idx : U64) (s t : State) : Prop :=
  ∀ l page marker j w b,
    Slice.index_usize a 2#usize = .ok l →
    (∃ e, terminal_page_write_24 mode l.key old next idx = .ok (.Ok (j,w,e))) →
    Slice.index_usize a j = .ok page →
    Slice.index_usize a i = .ok marker → b.val = markerImage24Bytes nf →
    account_write.write_account_data_v1 l 0#usize 928#usize (Array.to_slice bytes) = .ok (.Ok ()) →
    write_root_page_24 page w = .ok (.Ok ()) →
    account_write.write_account_data_v1 marker 0#usize 48#usize b = .ok (.Ok ()) →
    ∃ u v, WriteAt s u l 0#usize 928#usize (Array.to_slice bytes) ∧
      PageSteps u v page w ∧ WriteAt v t marker 0#usize 48#usize b

theorem terminal_root (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .asq2) (ma : AccountsMatchState24 cb cl pre a)
    (keys : PoolPubkeyEqRow) (row : PoolBorrowCarried24 cb rb)
    (clones : PoolAccountInfoCloneRow24) (owned : (pre nv.vaultKey).copied_owner = p) :
    ∃ rent m n reqBytes req master lane native wd layout w f marker nf nfBytes bytes,
      Slice.index_usize a 0#usize = .ok m ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        ix { «end» := n } = .ok reqBytes ∧
      PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
      decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane)) ∧
      vault.is_native_sol_identity_v1 master.identity = .ok native ∧
      PaymentPublic24.nullifier req.payment = .ok nf ∧
      aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
      Slice.index_usize a (layout : SpendLayout24).marker_index = .ok marker ∧
      is_withdrawal_24 req.payment = .ok wd ∧
      (∃ hints, plan_custody_transfers_w24 p a m master req layout.token_start hints native rent =
        .ok (.Ok (w,f))) ∧
      settle_custody_w24 a m layout.token_start wd w f = .ok (.Ok ()) ∧
      ∃ root i len, write_terminal_state_w24 a lane.tree.root bytes root i layout.page nfBytes
        layout.marker_index len = .ok (.Ok ()) ∧
      ∃ (event : Preparation p pre marker) (fit : PaymentFits req.payment) (small : req.output_lane.val < 8),
      ∀ prep settled, native = true → enc (digest24OfArray nf) = nfBytes →
      AtomPoolOwnerWriteRow24 p pre prep → event.read prep →
      (prep nv.vaultKey).copied_lamports = (pre nv.vaultKey).copied_lamports →
      (∀ v, Slice.index_usize a layout.token_start = .ok v → v.key = nv.vaultKey) →
      DebitSteps a layout.token_start wd w f prep settled →
      TerminalWrites a layout.marker_index bytes nfBytes layout.page lane.tree.root root i settled post →
      Nonempty (RefinedRootWitness24 p m.key vs nv enc cb rb cl rent pre post
        (.asq2 ⟨req.output_lane.val,small⟩ (poolPayment req.payment fit)
          req.checkpoint_sequence (pay_match fit).2.2)) := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨clock,rent,⟨⟩,_,_,ht⟩ := dispatch
  obtain ⟨r,n,q,master,lane,native,wd,layout,m,marker,payer,sys,hints,w,f,nf,b,len,ret,bytes,root,i,
    slice,dec,inputs,hn,hw,hm,hk,_,_,plan,hnf,he,create,verify,settle,write⟩ := terminal_calls ht
  have fit := payment_of_return verify
  obtain ⟨event⟩ := prepared keys row clones (indexed_match ma hk) create
  refine ⟨rent,m,n,r,q,master,lane,native,wd,layout,w,f,marker,nf,b,bytes,hm,slice,dec,inputs,hn,hnf,he,hk,
    hw,⟨hints,plan⟩,settle,root,i,len,write,
    event,fit,output_lane_bound dec,?_⟩
  intro prep settled isNative encode cpi read unchanged vaultKey steps writes
  have shape := prepared_shape read
  subst native
  have null : (poolPayment q.payment fit).nullifier = digest24OfArray nf := by
    generalize q.payment = pay at fit hnf ⊢
    cases pay <;> unfold PaymentPublic24.nullifier at hnf <;> cases Result.ok_injective hnf <;> rfl
  have how : wd = (match q.payment with | .Withdrawal _ => true | .PrivateTransfer _ => false) := by
    cases e : q.payment <;> rw [e] at hw <;> exact (Result.ok_injective hw).symm
  have eff := custody_effect settle steps
  have safe := settle_shape eff shape
  rw [how] at settle eff
  refine ⟨.asq2 _ _ _ _ a ix proc magic prep settled cpi unchanged m rfl master q
    (by generalize q.payment = pay at fit ⊢; cases pay <;> exact ⟨rfl,rfl⟩) layout.token_start hints w f plan ?_ settle eff
    payer marker sys len (indexed_match ma hk) ?_ lane.tree.root bytes root i layout.page
    layout.marker_index hk ?_ ?_⟩
  · intro v hv
    have key := vaultKey _ hv
    refine ⟨key,?_⟩
    unfold AccountMatchesState24
    obtain ⟨owner,bytes,_⟩ := cpi nv.vaultKey owned
    rw [key,owner,← owned,unchanged,bytes,← key]
    exact indexed_match ma hv
  · rw [null,encode]; exact create
  · rw [null,encode]; exact write
  · rw [null,encode]
    intro l pg mk j pw img hl pick hp hx hb wl wp wm
    rw [hk] at hx
    cases Result.ok_injective hx
    obtain ⟨u,v,first,second,last⟩ := writes l pg marker j pw img hl pick hp hk hb wl wp wm
    have e1 := first wl
    have e2 := page_effect wp second
    exact ⟨u,v,e1,e2,last wm,page_shape e2 (write_shape e1 safe)⟩

#print axioms settle_shape
#print axioms terminal_root
end V2.Funds5
