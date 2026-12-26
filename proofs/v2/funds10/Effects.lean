import Custody
import Adapter
import Dispatch

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace V2.Funds10
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
open V2.Funds4.NativePoolHandlers24 V2.Funds5 V2.Funds5P
open V2.Funds5P.Pin5VerifierCpi

abbrev Bytes := Slice U8
abbrev NF := Array U8 40#usize
abbrev Digest := Array aspis_core.field.M31 10#usize

structure Query where
  data : Bytes
  master : PK
  serial : NF
  ret : Bytes
  withdrawal : Option CustodyPlan24
  fee : Option CustodyPlan24

inductive Event where
  | init (funding : Nat)
  | checkpoint
  | deposit (amount : Nat)
  | spend (q : Query)

def incoming : Event → Nat
  | .init n | .deposit n => n
  | _ => 0

def outgoing : Event → Nat
  | .spend q => paid q.withdrawal + paid q.fee
  | _ => 0

def queries : Event → List Query
  | .spend q => [q]
  | _ => []

-- The CPI projects read-only metadata from exactly these seven Pool accounts.
def Forwarded (a : Slice AI) (layout : SpendLayout24)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo) : Prop :=
  let same := fun i j => ∃ x y, Slice.index_usize a i = .ok x ∧
    Slice.index_usize accounts j = .ok y ∧ x.key = y.key ∧ x.owner = y.owner ∧
    x.data = y.data ∧ y.is_writable = false ∧ y.is_signer = false
  same layout.proof_index 0#usize ∧ same 0#usize 1#usize ∧ same 1#usize 2#usize ∧
  same 2#usize 3#usize ∧ same layout.registry_start 4#usize ∧
  same (Usize.wrapping_add layout.registry_start 1#usize) 5#usize ∧
  same layout.vcheck_index 6#usize

-- Runtime dispatch scoped directly to the ASQ2 w24 verifier adapter.
-- Avoids referencing AspisV2.process_r1_cost_probe_instruction's unreachable
-- else branch and its 4 legacy V1 adapter axioms.
def DispatchLinkW24 (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  TerminalVerifierCpiReturn24 a data layout ret →
  ∃ verifier accounts vec,
    Slice.index_usize a layout.verifier_index = .ok verifier ∧
    Forwarded a layout accounts ∧
    AspisV2.r1_pool_adapter_w24.process_w24 verifier.key accounts data = .ok (.Ok vec) ∧
    AspisV2.set_return_data_v1 (alloc.vec.Vec.deref vec) = .ok () ∧
    alloc.vec.Vec.deref vec = ret

-- Runtime dispatch through the full verifier entrypoint (includes the unreachable
-- non-ASQ2 else branch in Lean's syntactic axiom closure).
def DispatchLink (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  TerminalVerifierCpiReturn24 a data layout ret →
  ∃ verifier accounts,
    Slice.index_usize a layout.verifier_index = .ok verifier ∧
    Forwarded a layout accounts ∧
    AspisV2.pool_route.admitted data = .ok true ∧ Slice.len data ≥ 4#usize ∧
    (∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data { «end» := 4#usize } = .ok s ∧
      _root_.Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s
        (Array.make 4#usize [65#u8,83#u8,81#u8,50#u8]) = .ok true) ∧
    AspisV2.process_r1_cost_probe_instruction verifier.key accounts data = .ok (.Ok ()) ∧
    (∀ vec, AspisV2.r1_pool_adapter_w24.process_w24 verifier.key accounts data = .ok (.Ok vec) →
      AspisV2.set_return_data_v1 (alloc.vec.Vec.deref vec) = .ok () → alloc.vec.Vec.deref vec = ret)

theorem dispatchLinkW24_of_entrypoint {a layout data ret}
    (h : DispatchLink a layout data ret) : DispatchLinkW24 a layout data ret := by
  intro cpi
  obtain ⟨verifier,accounts,select,forwarded,admitRoute,size,magic,ok,back⟩ := h cpi
  obtain ⟨vec,run,set⟩ := pin5_process_r1_cost_probe_w24_sound _ _ _ admitRoute size magic ok
  exact ⟨verifier,accounts,vec,select,forwarded,run,set,back _ run set⟩

-- Acceptance directly at the ASQ2 w24 adapter boundary (free of the 4 legacy
-- r1_pool_adapter.* axioms).
def AcceptedW24 (p : PK) (q : Query) : Prop :=
  ∃ a ix n req master lane nf m layout verifier accounts vec bytes root idx withdrawal,
    processor.process_instruction p a ix = .ok (.Ok ()) ∧
    TERMINAL_REQUEST_24_BYTES = .ok n ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok q.data ∧
    PairForestTerminalRequest24.decode q.data = .ok (.Ok req) ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane)) ∧
    PaymentPublic24.nullifier req.payment = .ok nf ∧
    aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial ∧
    Slice.index_usize a 0#usize = .ok m ∧ m.key = q.master ∧
    TerminalVerifierCpiReturn24 a q.data layout q.ret ∧
    Slice.index_usize a layout.verifier_index = .ok verifier ∧
    Forwarded a layout accounts ∧
    AspisV2.r1_pool_adapter_w24.process_w24 verifier.key accounts q.data = .ok (.Ok vec) ∧
    AspisV2.set_return_data_v1 (alloc.vec.Vec.deref vec) = .ok () ∧
    Verified verifier.key accounts q.data vec ∧ alloc.vec.Vec.deref vec = q.ret ∧
    verify_return_data_w24 req q.master lane q.ret = .ok (.Ok (bytes,root,idx)) ∧
    is_withdrawal_24 req.payment = .ok withdrawal ∧
    (∃ hints native rent, plan_custody_transfers_w24 p a m master req layout.token_start
      hints native rent = .ok (.Ok (q.withdrawal,q.fee))) ∧
    settle_custody_w24 a m layout.token_start withdrawal q.withdrawal q.fee = .ok (.Ok ())

def Accepted (p : PK) (q : Query) : Prop :=
  ∃ a ix n req master lane nf m layout verifier accounts vec bytes root idx withdrawal,
    processor.process_instruction p a ix = .ok (.Ok ()) ∧
    TERMINAL_REQUEST_24_BYTES = .ok n ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok q.data ∧
    PairForestTerminalRequest24.decode q.data = .ok (.Ok req) ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane)) ∧
    PaymentPublic24.nullifier req.payment = .ok nf ∧
    aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial ∧
    Slice.index_usize a 0#usize = .ok m ∧ m.key = q.master ∧
    TerminalVerifierCpiReturn24 a q.data layout q.ret ∧
    Slice.index_usize a layout.verifier_index = .ok verifier ∧
    Forwarded a layout accounts ∧
    AspisV2.process_r1_cost_probe_instruction verifier.key accounts q.data = .ok (.Ok ()) ∧
    Verified verifier.key accounts q.data vec ∧ alloc.vec.Vec.deref vec = q.ret ∧
    verify_return_data_w24 req q.master lane q.ret = .ok (.Ok (bytes,root,idx)) ∧
    is_withdrawal_24 req.payment = .ok withdrawal ∧
    (∃ hints native rent, plan_custody_transfers_w24 p a m master req layout.token_start
      hints native rent = .ok (.Ok (q.withdrawal,q.fee))) ∧
    settle_custody_w24 a m layout.token_start withdrawal q.withdrawal q.fee = .ok (.Ok ())

-- A write outside the tracked vault cannot affect its raw balance.
theorem write_frame {v : Vault} {s t ai lo hi b} (h : WriteAccountDataEffect24 s t ai lo hi b)
    (key : v.key ≠ ai.key) : cash v t = cash v s := by
  unfold cash
  rw [h.2.2.2.2.2.2 _ key]

theorem page_frame {v : Vault} {s t page w} (h : WriteRootPageEffectLink24 page w s t)
    (key : v.key ≠ page.key) : cash v t = cash v s := by
  cases w with
  | AppendOne _ _ _ =>
    obtain ⟨u,f,g⟩ := h
    exact (write_frame g key).trans (write_frame f key)
  | OneRootPrefix _ | TwoRootPrefix _ => exact write_frame h key

-- The page selection equation restricts the link to the actual slot.
def DepositWritesAt (v : Vault) (a : Slice AI) (inp : DepositInputs24)
    (mode : DepositPageMode24) (page : Usize) (s t : State) : Prop :=
  ∀ l j w pg,
    Slice.index_usize a 1#usize = .ok l →
    (∃ err, deposit_page_write_24 mode page l.key inp.lane.tree.root inp.next_root inp.next_seq =
      .ok (.Ok (j,w,err))) →
    Slice.index_usize a j = .ok pg →
    v.key ≠ l.key ∧ v.key ≠ pg.key ∧ ∃ u,
      WriteAccountDataEffect24 s u l 0#usize 928#usize (Array.to_slice inp.next_lane_image) ∧
      WriteRootPageEffectLink24 pg w u t

def TerminalWritesAt (p : PK) (v : Vault) (a : Slice AI) (layout : SpendLayout24)
    (old next : Digest) (idx : U64) (bytes : Array U8 928#usize) (serial : NF)
    (s t : State) : Prop :=
  ∀ l j w pg mark b,
    Slice.index_usize a 2#usize = .ok l →
    (∃ err, terminal_page_write_24 layout.page l.key old next idx = .ok (.Ok (j,w,err))) →
    Slice.index_usize a j = .ok pg →
    Slice.index_usize a layout.marker_index = .ok mark →
    b.val = markerImage24Bytes serial →
    account_write.write_account_data_v1 mark 0#usize 48#usize b = .ok (.Ok ()) →
    v.key ≠ l.key ∧ v.key ≠ pg.key ∧ v.key ≠ mark.key ∧ ∃ u r,
      WriteAccountDataEffect24 s u l 0#usize 928#usize (Array.to_slice bytes) ∧
      WriteRootPageEffectLink24 pg w u r ∧
      (r mark.key).copied_owner = p ∧ (r mark.key).copied_data.val.length = 48 ∧
      WriteAccountDataEffect24 r t mark 0#usize 48#usize b

theorem marker_write {p v a old bytes root idx layout serial len mark s t}
    (which : Slice.index_usize a (layout : SpendLayout24).marker_index = .ok mark)
    (call : write_terminal_state_w24 a old bytes root idx layout.page serial
      layout.marker_index len = .ok (.Ok ()))
    (effects : TerminalWritesAt p v a layout old root idx bytes serial s t) :
    MarkerOccupied24 p t mark.key ∧ Keeps p s t ∧ cash v t = cash v s := by
  obtain ⟨l,pg,m,j,w,b,hl,hj,hpg,hm,img,_,_,write,_⟩ :=
    write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ call
  cases Result.ok_injective (which.symm.trans hm)
  obtain ⟨kl,kp,km,u,r,lw,pw,own,size,mw⟩ := effects _ _ _ _ _ _ hl hj hpg which img write
  have hit := (write_marker_image_sets_occupied own size img mw).1
  have keep := (write_root_page_24_preserves_markers_and_vaults (program_id := p) pw).1
  refine ⟨hit,?_,(write_frame mw km).trans ((page_frame pw kp).trans (write_frame lw kl))⟩
  intro k h
  by_cases eq : k = mark.key
  · exact eq.symm ▸ hit
  · exact markerOccupied_preserved_other_write mw eq (keep _ (write_gt48_preserves_markerOccupied (by decide) lw h))

#print axioms dispatchLinkW24_of_entrypoint
#print axioms marker_write
end V2.Funds10
