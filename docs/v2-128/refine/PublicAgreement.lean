import SuppliedRequest
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open alloc.vec aspis_statement.pool_v1.f5w24_types

theorem clone_bytes (l : List U8) :
    List.clone core.clone.CloneU8.clone l = Result.ok ⟨l,rfl⟩ := by
  unfold List.clone
  have id : core.clone.CloneU8.clone = fun x => Result.ok x := rfl
  rw [id]
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_with_length,ih,pure]

theorem extend_bytes {v u : Vec U8} {s}
    (run : Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok u) :
    u.val = v.val ++ s.val := by
  unfold Vec.extend_from_slice at run
  split at run
  · obtain ⟨a,ea,run⟩ := bind_result run
    rw [clone_bytes,Result.ok.injEq] at ea
    rw [Result.ok.injEq] at run
    subst a
    subst u
    rw [Vec.from_val]
  · simp at run

theorem push_bytes {v u : Vec U8} {a} (run : Vec.push v a = Result.ok u) :
    u.val = v.val ++ [a] := by
  simp only [Vec.push] at run
  split at run
  · rw [Result.ok.injEq] at run
    subst u
    simp [Vec.from_val]
  · simp at run

def liveTree (pub : PairForestTerminalStatement24) : IncrementalMerkleTree24 :=
  { next_leaf_index := pub.transition.live_snapshot.next_pair_index
    root := pub.transition.live_snapshot.current_root
    frontier := pub.transition.live_snapshot.frontier }

def Components (pub : PairForestTerminalStatement24) (c : CanonicalPublicSlices) :=
  ∃ pay live after,
    PaymentPublic24.encode pub.payment = Result.ok (.Ok pay) ∧
    IncrementalMerkleTree24.encode (liveTree pub) = Result.ok live ∧
    PairVerifiedAfterstate24.encode pub.transition.candidate_afterstate = Result.ok after ∧
    c.pay_bytes.val = pay.val ∧ c.live_tree_bytes.val = live.val ∧ c.afterstate_bytes.val = after.val

theorem component_sizes {pub c} (h : Components pub c) : SliceSizes c := by
  obtain ⟨_,_,_,_,_,_,a,b,d⟩ := h
  simp [SliceSizes,a,b,d]

theorem public_agreement {pub c v} (h : Components pub c)
    (run : PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v)) :
    bytes v.val = supplied pub c := by
  obtain ⟨pay,live,after,ep,el,ea,a,b,d⟩ := h
  unfold liveTree at el
  simp only [PairForestTerminalStatement24.encode_public_bytes,ep,el,ea,bind_ok,bind_lift,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,e1,run⟩ := bind_result run
  obtain ⟨_,e2,run⟩ := bind_result run
  obtain ⟨_,e3,run⟩ := bind_result run
  obtain ⟨_,e4,run⟩ := bind_result run
  obtain ⟨_,e5,run⟩ := bind_result run
  obtain ⟨_,e6,run⟩ := bind_result run
  obtain ⟨_,e7,run⟩ := bind_result run
  rw [Result.ok.injEq,core.result.Result.Ok.injEq] at run
  subst v
  rw [extend_bytes e7,extend_bytes e6,extend_bytes e5,extend_bytes e4,push_bytes e3,
    extend_bytes e2,extend_bytes e1]
  simp [Vec.with_capacity,Vec.new,supplied,a,b,d,identifier,laneBytes,bytes]

#print axioms clone_bytes
#print axioms extend_bytes
#print axioms push_bytes
#print axioms component_sizes
#print axioms public_agreement
end
end V2.Refine
