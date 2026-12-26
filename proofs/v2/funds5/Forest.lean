import funds5.Payment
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

abbrev Step := PinnedForestStep24 poseidon24Ops

-- Published bytes are recorded only at a checkpoint. A later read must retrieve
-- a published image. The sequence and root are recovered by decoding the image.
def Published (st : ForestSnapshot24) (images : List (Slice U8)) : Prop :=
  ∀ b ∈ images, ∀ c, PairForestCheckpoint24.decode b = .ok (.Ok c) →
    (c.sequence,digest24OfArray c.global_root) ∈ st.checkpoints

def Publication (st : ForestSnapshot24) (seq : U64) (bytes : Slice U8) : Prop :=
  ∃ roots c, PairForestCheckpoint24.decode bytes = .ok (.Ok c) ∧
    c.sequence = seq ∧ pair_forest_global_root_24_pool roots = .ok c.global_root ∧
    (fun i : Fin 8 => digest24OfArray (roots.val[i.val]'(by
      have he := roots.property; change roots.val.length = 8 at he; omega))) = st.laneRoots

theorem publish {st images seq bytes} (inv : Published st images)
    (h : Publication st seq bytes) :
    Published (stepForest24 poseidon24Ops st (.checkpoint seq)).1 (bytes :: images) := by
  obtain ⟨roots,c,dc,sq,hash,lanes⟩ := h
  intro b mem ck decoded
  change _ ∈ (seq,forestSuperRoot poseidon24Ops.nodeCompress st.laneRoots) :: st.checkpoints
  rcases List.mem_cons.mp mem with rfl | old
  · cases core.result.Result.Ok.inj (Result.ok_injective (dc.symm.trans decoded))
    rw [sq,pair_forest_global_root_24_pool_sound poolCompressMatches24_proved _ _ hash,lanes]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (inv _ old _ decoded)

def ReadPublished (images : List (Slice U8)) (seq : U64) (pub : PublicPayment24) : Prop :=
  ∃ p a req master lane s cb cl rb c,
    AccountsMatchState24 cb cl s a ∧ PoolBorrowCarried24 cb rb ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane)) ∧
    Slice.index_usize a 1#usize = .ok c ∧ bytesAt s c.key ∈ images ∧
    req.checkpoint_sequence = seq ∧ ∃ fit, pub = poolPayment req.payment fit

theorem read_checkpoint {st images seq pub} (inv : Published st images)
    (h : ReadPublished images seq pub) : (seq,pub.anchorRoot) ∈ st.checkpoints := by
  obtain ⟨p,a,req,master,lane,s,cb,cl,rb,c,ma,row,hval,hc,img,rfl,fit,rfl⟩ := h
  obtain ⟨_,c',_,ck,_,hc',_,_,decoded,_,_,sq,root,_⟩ := terminal_decoders ma row hval
  cases Result.ok_injective (hc.symm.trans hc')
  rw [pool_anchor fit root,← sq]
  exact inv _ img _ decoded

def ImageTrace (st : ForestSnapshot24) (images : List (Slice U8)) : List Step → Prop
  | [] => True
  | step :: rest =>
    let after := (stepForest24 poseidon24Ops st step).1
    match step with
    | .checkpoint seq => ∃ b, Publication st seq b ∧ ImageTrace after (b :: images) rest
    | .terminal _ pub seq _ => ReadPublished images seq pub ∧ ImageTrace after images rest
    | _ => ImageTrace after images rest

theorem image_trace_valid {steps : List Step} {st images} (inv : Published st images)
    (trace : ImageTrace st images steps) : ValidForestTrace24 poseidon24Ops st steps := by
  induction steps generalizing st images with
  | nil => trivial
  | cons step rest ih =>
    cases step with
    | checkpoint seq =>
      obtain ⟨_,pub,tail⟩ := trace
      exact ⟨trivial,ih (publish inv pub) tail⟩
    | terminal l pub seq hp =>
      exact ⟨read_checkpoint inv trace.1, ih (st := (stepForest24 poseidon24Ops st
        (.terminal l pub seq hp)).1) inv trace.2⟩
    | deposit l o amt asset salt =>
      exact ⟨trivial,ih (st := (stepForest24 poseidon24Ops st
        (.deposit l o amt asset salt)).1) inv trace⟩
    | neutral => exact ⟨trivial,ih inv trace⟩

theorem physical_forest {steps : List Step}
    (h : ImageTrace (genesisForestSnapshot24 poseidon24Ops) [] steps) :
    PhysicalForestDecodeOpenPremise steps :=
  image_trace_valid (fun _ h => False.elim (List.not_mem_nil h)) h

-- Extract an authenticated checkpoint read from a successful processor call.
theorem terminal_image {s cb cl rb images}
    (proc : processor.process_instruction p a ix = .ok (.Ok ()))
    (magic : classifyPoolMagic ix = .asq2)
    (ma : AccountsMatchState24 cb cl s a) (row : PoolBorrowCarried24 cb rb)
    (history : ∀ c, Slice.index_usize a 1#usize = .ok c → bytesAt s c.key ∈ images) :
    ∃ seq pub, ReadPublished images seq pub ∧ (terminalPairLeaf24 poseidon24Ops pub).isSome := by
  obtain ⟨_,length,run⟩ := process_instruction_complete_dispatch _ _ _ proc
  have dispatch := dispatch_pool_instruction_v1_exact _ _ _ length run
  rw [magic] at dispatch
  obtain ⟨clock,rent,⟨⟩,_,_,ht⟩ := dispatch
  obtain ⟨_,_,req,m,l,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_,_,_,_,_,_,_,_,_,_,ret,_⟩ :=
    terminal_calls ht
  have fit := payment_of_return ret
  obtain ⟨_,c,_,_,_,hc,_⟩ := terminal_decoders ma row hv
  exact ⟨req.checkpoint_sequence,poolPayment req.payment fit,
    ⟨p,a,req,m,l,s,cb,cl,rb,c,ma,row,hv,hc,history _ hc,rfl,fit,rfl⟩,(pay_match fit).2.2⟩

#print axioms physical_forest
#print axioms terminal_image
end V2.Funds5
