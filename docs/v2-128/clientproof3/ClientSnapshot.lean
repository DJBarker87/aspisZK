import ClientCommon
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

abbrev Snapshot := PairLiveSnapshot24
abbrev Front := Array Words 20#usize
def low (n : U64) (i : Usize) := U64.wrapping_shr n (UScalar.cast .U32 i) &&& 1#u64
def tree (s : Snapshot) : IncrementalMerkleTree24 :=
  ⟨s.next_pair_index,s.current_root,s.frontier⟩

structure Live (s : Snapshot) : Prop where
  sequence : s.sequence = s.next_pair_index
  capacity : s.next_pair_index.val < 1048576
  rootBound : DigestCanonical s.current_root
  front : members s.frontier
  initial : s.next_pair_index = 0#u64 → s.current_root = Path.empty 20
  empty : ∀ i : Usize, i.val < 20 → low s.next_pair_index i = 0#u64 →
    Path.get s.frontier.val i.val = Path.empty i.val

theorem capacityEq : PAIR_CAPACITY_24 = .ok 1048576#u64 := by with_unfolding_all rfl

theorem validateNodes (s : Snapshot) (h : Live s) (n : Nat) (i : Usize)
    (rem : i.val+n = 20) : IncrementalMerkleTree24.validate_loop s.next_pair_index
      s.current_root s.frontier i = .ok (.Ok ()) := by
  induction n generalizing i with
  | zero =>
    have e : i = 20#usize := UScalar.val_eq_imp _ _ rem
    subst i
    unfold IncrementalMerkleTree24.validate_loop
    rw [loop.eq_1]
    simp only [IncrementalMerkleTree24.validate_loop.body,TREE_DEPTH_24,lt_self_iff_false,ite_false]
    split
    · rename_i start
      simp only [Path.readEmpty 20#usize (by decide),h.initial start,UScalar.ofNatCore_val_eq,
        equal,bind_ok,Bool.false_eq_true,ite_false]
    simp only [bind_ok]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    obtain ⟨read,c⟩ := readSibling _ i h.front lt
    have yes : i < TREE_DEPTH_24 := by unfold TREE_DEPTH_24; exact lt
    have step := ih (inc i) (by rw [number i 20#usize lt]; omega)
    unfold IncrementalMerkleTree24.validate_loop
    rw [loop.eq_1]
    simp only [IncrementalMerkleTree24.validate_loop.body.eq_def _ _ _ i,yes,ite_true,
      read,checked c,lift,bind_ok,← low.eq_def]
    split
    · rename_i bit
      simp only [Path.readEmpty i (by omega),← h.empty i lt bit,equal,bind_ok,
        Bool.false_eq_true,ite_false]
      exact step
    simp only [bind_ok]
    exact step

theorem validateLive (s : Snapshot) (h : Live s) :
    (tree s).validate = .ok (.Ok ()) := by
  have room : ¬s.next_pair_index > 1048576#u64 := Nat.not_lt.mpr h.capacity.le
  simp only [tree,IncrementalMerkleTree24.validate,capacityEq,bind_ok,room,ite_false,
    checked h.rootBound,ite_true]
  exact validateNodes s h 20 _ rfl

theorem bitCast (x : U64) (i : Usize) :
    UScalar.cast .U32 (low x i) = 0#u32 ↔ low x i = 0#u64 := by
  have small : (low x i).val ≤ 1 := by simp [low]; omega
  have eq : (UScalar.cast .U32 (low x i)).val = (low x i).val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  exact ⟨fun e => UScalar.val_eq_imp _ _ (by rw [← eq,e]; rfl),
    fun e => UScalar.val_eq_imp _ _ (by rw [eq,e]; rfl)⟩

theorem updateFront (a : Front) (i : Usize) (x : Words) (lt : i.val < 20) :
    ∃ v, Array.update a i x = .ok v := by
  have l : i.val < a.val.length := by rw [a.property]; exact lt
  simp [Array.update,List.getElem?_eq_getElem l]

#print axioms validateLive
#print axioms bitCast
end V2.ClientProof.Construction
