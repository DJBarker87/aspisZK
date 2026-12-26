import ClientSnapshot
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

open IncrementalMerkleTree24 (append_one_loop)
theorem appendBoth (s : Snapshot) (h : Live s) (n : Nat) (i : Usize)
    (a : Front) (b : Bool) (t : CTrace) (x : Words)
    (rem : i.val+n = 20) (g : Good t) (cx : DigestCanonical x) :
    ∃ f d u, append_one_loop s.frontier s.next_pair_index a x b i = .ok (f,d) ∧
      build_late_append_24_loop ⟨i,20#usize⟩ t s.next_pair_index s.frontier x =
        .ok (u,d) ∧ Good u := by
  induction n generalizing i a b t x with
  | zero =>
    have e : i = 20#usize := UScalar.val_eq_imp _ _ rem
    subst i
    refine ⟨a,x,t,?_,?_,g⟩
    · unfold append_one_loop
      rw [loop.eq_1]
      simp only [append_one_loop.body,TREE_DEPTH_24,lt_self_iff_false,ite_false,bind_ok]
    unfold build_late_append_24_loop
    rw [loop.eq_1]
    simp only [build_late_append_24_loop.body,ended,bind_ok,uncurry]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    have yes : i < TREE_DEPTH_24 := by unfold TREE_DEPTH_24; exact lt
    have next : (inc i).val+n = 20 := by rw [number i 20#usize lt]; omega
    have room : (Usize.wrapping_add 34#usize i).val < 57 := by
      rw [smallAdd (by change 34+i.val ≤ 64; omega)]; change 34+i.val < 57; omega
    obtain ⟨read,cy⟩ := readSibling _ i h.front lt
    have empty := Path.readEmpty i (by omega)
    have atLevel (l r : Words) : merkle_node_compress_24 l r = .ok (Path.parent l r) :=
      (node _ _).choose_spec.1
    by_cases bit : low s.next_pair_index i = 0#u64
    · have ey := h.empty i lt bit
      rw [ey] at cy
      obtain ⟨v,write,gv,cp⟩ := compress t _ x _ g room cx cy
      obtain ⟨y,upd⟩ := updateFront a i x lt
      obtain ⟨f,d,u,app,run,gu⟩ := ih (inc i) (if b then a else y) true v _ next gv cp
      refine ⟨f,d,u,?_,?_,gu⟩
      · unfold append_one_loop
        rw [loop.eq_1]
        cases b <;> simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def s.frontier s.next_pair_index a x _ i,yes,ite_true,lift,bind_ok,
          ← low.eq_def,bit,Bool.false_eq_true,ite_false,upd,empty,atLevel,uncurry] <;> exact app
      unfold build_late_append_24_loop
      rw [loop.eq_1]
      simp only [build_late_append_24_loop.body.eq_def _ _ ⟨i,20#usize⟩ t x,more i 20#usize lt,
        lift,bind_ok,uncurry,← low.eq_def,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        aspis_core.field.M31.ZERO,decide_eq_true_eq,bitCast,bit,ite_true,empty,ordered,orient,write]
      exact run
    obtain ⟨v,write,gv,cp⟩ := compress t _ _ x g room cy cx
    obtain ⟨y,upd⟩ := updateFront a i (Path.empty i.val) lt
    obtain ⟨f,d,u,app,run,gu⟩ := ih (inc i) (if b then a else y) b v _ next gv cp
    refine ⟨f,d,u,?_,?_,gu⟩
    · unfold append_one_loop
      rw [loop.eq_1]
      cases b <;> simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def s.frontier s.next_pair_index a x _ i,yes,ite_true,lift,bind_ok,
        ← low.eq_def,bit,Bool.false_eq_true,ite_false,upd,empty,read,atLevel,uncurry] <;> exact app
    unfold build_late_append_24_loop
    rw [loop.eq_1]
    simp only [build_late_append_24_loop.body.eq_def _ _ ⟨i,20#usize⟩ t x,more i 20#usize lt,
      lift,bind_ok,uncurry,← low.eq_def,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      aspis_core.field.M31.ZERO,decide_eq_true_eq,bitCast,bit,ite_false,read,ordered,orient,write]
    exact run

theorem late (s : Snapshot) (h : Live s) (t : CTrace) (x : Words)
    (g : Good t) (cx : DigestCanonical x) :
    ∃ after u, build_late_append_24 t s x = .ok (.Ok after,u) ∧ Good u := by
  obtain ⟨f,d,u,app,run,gu⟩ := appendBoth s h 20 0#usize s.frontier false t x rfl g cx
  have room : ¬s.next_pair_index ≥ 1048576#u64 := Nat.not_le.mpr h.capacity
  have val := validateLive s h
  unfold tree at val
  simp only [build_late_append_24,h.sequence,bne_self_eq_false,Bool.false_eq_true,ite_false,
    val,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,IncrementalMerkleTree24.append_one,
    capacityEq,room,checked cx,ite_true,app,uncurry,lift,run,equal]
  exact ⟨_,u,rfl,gu⟩

#print axioms appendBoth
#print axioms late
end V2.ClientProof.Construction
