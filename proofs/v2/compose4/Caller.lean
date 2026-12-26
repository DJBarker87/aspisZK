import compose4.Data
noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace V2.Compose.Step3
open V2.Sound V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open Aeneas Aeneas.Std V2.Refine V2.Refine.Rev V2.Refine.OnlineProof
open V2Model.B3Replay
open AspisV2.aspis_r1_cost_probe

private def octet (x : UInt8) : U8 :=
  U8.ofNat x.toNat (by have := x.toNat_lt; change x.toNat ≤ 255; omega)

private def part (n : Usize) (bs : Bytes) (h : bs.length = n.val) :=
  (Array.from (n := n) (bs.map octet) (by rw [List.length_map,h])).to_slice

private theorem part_spec (n bs h) :
    bytes (part n bs h).val = bs ∧ (part n bs h).val.length = n.val := by
  have back : byte ∘ octet = id := by
    funext b
    apply UInt8.toNat_inj.mp
    rw [Function.comp_apply,byte_val]
    simp [octet]
  simp only [part,Array.to_slice,Slice.from_val,Array.from_val,V2.Refine.bytes,List.map_map,
    back,List.map_id,List.length_map,h,and_self]

private theorem state_len (i r f) : (state i r f).length = 848 := by
  rw [state,List.length_append,List.length_append,encodedLength,encodedLength]
  rfl

def canonical : f5w24_verify.CanonicalPublicSlices where
  pay_bytes := part 316#usize (Strict.Run.payment pay envelope) (sizes pay envelope).1
  live_tree_bytes := part 848#usize (state pay.appendIndex pay.current pay.frontier) (state_len ..)
  afterstate_bytes := part 848#usize (state pay.next pay.nextRoot pay.after) (state_len ..)

def signedCall : Call :=
  ⟨stmt, canonical, part 65372#usize withdrawalProof.data withdrawalProof.size⟩

theorem proof_bytes : bytes signedCall.proof.val = withdrawalProof.data :=
  (part_spec 65372#usize _ withdrawalProof.size).1

theorem inputs : InputBytesMatch stmt (some canonical) (publicBytes pay envelope) := by
  have h1 := part_spec 316#usize _ (sizes pay envelope).1
  have h2 := part_spec 848#usize _ (state_len pay.appendIndex pay.current pay.frontier)
  have h3 := part_spec 848#usize _ (state_len pay.next pay.nextRoot pay.after)
  constructor
  · exact ⟨h1.2,h2.2,h3.2⟩
  · have mid : bytes (laneBytes stmt) =
        [(pay.nullifier 0).val.toUInt8 &&& 7] ++ u64 envelope.anchorSequence.val ++
        u64 pay.sequenceNumber := by
      have word : V2.Refine.bytes (core.num.U64.to_le_bytes 1#u64).val = u64 1 :=
        u64_to_le_bytes_small 1#u64 (by decide)
      have app (x y : List U8) : V2.Refine.bytes (x ++ y) = V2.Refine.bytes x ++ V2.Refine.bytes y :=
        List.map_append
      change V2.Refine.bytes ([3#u8] ++ (core.num.U64.to_le_bytes 1#u64).val ++
        (core.num.U64.to_le_bytes 1#u64).val) = _
      rw [app,app,word]
      rfl
    simp only [supplied,canonical,h1.1,h2.1,h3.1,mid,publicBytes,List.append_assoc]
    rfl

private theorem digest_ok (a : Array U32 10#usize)
    (bound : ∀ i : Fin 10, (a.val[i.val]'(by rw [a.property]; exact i.isLt)).val < p) :
    DigestM31Match a (digestM a) := by
  intro i
  exact ⟨_,List.getElem?_eq_getElem (by rw [a.property]; exact i.isLt),bound i,rfl⟩

private theorem frontier_ok (a : Array (Array U32 10#usize) 20#usize)
    (bound : ∀ j : Fin 20, ∀ i : Fin 10,
      let d := a.val[j.val]'(by rw [a.property]; exact j.isLt)
      (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val < p)
    (j : Fin 20) :
    ∃ d, a.val[j.val]? = some d ∧ DigestM31Match d (roots a j.val) := by
  rw [roots,dite_eq_left j.isLt]
  exact ⟨_,List.getElem?_eq_getElem (by rw [a.property]; exact j.isLt),digest_ok _ (bound j)⟩

theorem statement_match : StatementMatch stmt pay.toStatement where
  payment_variant := by
    refine ⟨rfl,?_,rfl,?_,rfl,?_,rfl,digest_ok anchor ?_,digest_ok nullifier ?_,digest_ok change ?_⟩
    all_goals try unfold CanonM31
    all_goals unfold p; decide
  append_index := rfl
  next_root := digest_ok next_root (by unfold p; decide)
  frontier := frontier_ok before (by unfold p; decide)
  after := frontier_ok after (by unfold p; decide)

#print axioms proof_bytes
#print axioms inputs
#print axioms statement_match
end V2.Compose.Step3
