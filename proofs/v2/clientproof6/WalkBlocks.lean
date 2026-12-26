import BlockWriters
import AuxWriters
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words)
open V2.ClientProof.Construction
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 140

theorem climbOneSlot (t : CTrace) (i k : Usize) (x y : Words) (b : U32)
    (ht : Good t) (hi : i.val < 24) (hk : k.val < 57)
    (hx : DigestCanonical x) (hy : DigestCanonical y) (hb : b.val < P24) :
    let p := orient x y b
    ∃ v u, write_path_aux_24 t i b x p.1 p.2 = .ok v ∧
      write_node_24 v k p.1 p.2 = .ok (branchAt x y b,u) ∧
      Good u ∧ DigestCanonical (branchAt x y b) ∧
      PathRow u i.val b x p.1 p.2 ∧
      Slot u k.val (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
      digestOfState24 (nodeOut p.1 p.2) = digest24OfArray (branchAt x y b) ∧
      PreservedBlocks t u (· = k.val) ∧
      PathPreserved t u (· = i.val) ∧
      (ZeroTails t → ZeroTails u) := by
  dsimp only
  have both : DigestCanonical (orient x y b).1 ∧ DigestCanonical (orient x y b).2 := by
    unfold orient; split
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  obtain ⟨v,hv,gv,pr,pl,pp⟩ := pathAuxSlot t i b x (orient x y b).1 (orient x y b).2 ht hi hb
    (cleanOfCanonical _ hx) (cleanOfCanonical _ both.1) (cleanOfCanonical _ both.2)
  obtain ⟨d,u,hu,gu,cd,ed,eout,sl,aw⟩ := nodeSlot v k (orient x y b).1 (orient x y b).2 gv hk
    (cleanOfCanonical _ both.1) (cleanOfCanonical _ both.2)
  obtain ⟨_,ca,eq⟩ := (node (orient x y b).1 (orient x y b).2).choose_spec
  have eqd : d = branchAt x y b := sameWords cd ca (ed.trans eq.symm)
  subst eqd
  refine ⟨v,u,hv,hu,gu,cd,pr.away hi hk aw,sl,eout,?_,?_,fun zt => (zt.low pl).away aw⟩
  · exact ((PreservedBlocks.ofLow pl).trans (PreservedBlocks.ofAway aw)).mono (by intro _ h; rcases h with h|h; exact h.elim; exact h)
  · exact (pp.trans (PathPreserved.ofAway hk aw)).mono (by intro _ h; rcases h with h|h; exact h; exact h.elim)

theorem localWalkSlots (a : Array Words 20#usize) (s : U32) (m : members a)
    (n : Nat) (i : Usize) (t : CTrace) (x : Words) (rem : i.val + n = 20)
    (ht : Good t) (hx : DigestCanonical x) :
    ∃ u, build_common_24_loop0 ⟨i,20#usize⟩ t a s x =
      .ok (u,walk a.val (localBit s) n i x) ∧ Good u ∧
      DigestCanonical (walk a.val (localBit s) n i x) ∧
      (∀ j : Usize, i.val ≤ j.val → j.val < 20 →
        let cur := walk a.val (localBit s) (j.val - i.val) i x
        let sib := Path.get a.val j.val
        let b := localBit s j
        let p := orient cur sib b
        PathRow u (1 + j.val) b cur p.1 p.2 ∧
        Slot u (5 + j.val) (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
        digestOfState24 (nodeOut p.1 p.2) = digest24OfArray (walk a.val (localBit s) (j.val + 1 - i.val) i x)) ∧
      PreservedBlocks t u (fun blk => 5 + i.val ≤ blk ∧ blk < 25) ∧
      PathPreserved t u (fun idx => 1 + i.val ≤ idx ∧ idx < 21) ∧
      (ZeroTails t → ZeroTails u) := by
  induction n generalizing i t x with
  | zero =>
    have e : i = 20#usize := UScalar.val_eq_imp _ _ rem
    subst i
    refine ⟨t,?_,ht,hx,fun j h1 h2 => by change 20 ≤ j.val at h1; omega,
      fun _ _ _ => ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,
      fun _ _ _ _ _ => ⟨rfl,rfl⟩,id⟩
    unfold build_common_24_loop0
    rw [loop.eq_1]
    simp only [build_common_24_loop0.body,ended,uncurry,bind_ok,walk]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    obtain ⟨read,cy⟩ := readSibling a i m lt
    have i1 : (Usize.wrapping_add 1#usize i).val = 1 + i.val := smallAdd (by change 1 + i.val ≤ 64; omega)
    have k1 : (Usize.wrapping_add 5#usize i).val = 5 + i.val := smallAdd (by change 5 + i.val ≤ 64; omega)
    obtain ⟨v,u,hv,hu,gu,cu,pr,sl,eout,pb1,pp1,zt1⟩ := climbOneSlot t
      (Usize.wrapping_add 1#usize i) (Usize.wrapping_add 5#usize i) x _ (localBit s i) ht
      (by omega) (by omega) hx cy (lowBit _)
    rw [i1] at pr pp1
    rw [k1] at sl pb1
    have nextVal : (inc i).val = i.val + 1 := number i 20#usize lt
    obtain ⟨w,hw,gw,cw,steps,pb2,pp2,zt2⟩ := ih (inc i) u _ (by omega) gu cu
    refine ⟨w,?_,gw,cw,?_,?_,?_,fun zt => zt2 (zt1 zt)⟩
    · unfold build_common_24_loop0
      rw [loop.eq_1]
      simp only [build_common_24_loop0.body.eq_def a s ⟨i,20#usize⟩ t x,more i 20#usize lt,
        uncurry,bind_ok,lift,read,ordered x,← localBit.eq_def,hv,hu,walk]
      exact hw
    · intro j hlo hhi
      by_cases eq : j.val = i.val
      · have ej : j = i := UScalar.val_eq_imp _ _ eq
        subst j
        simp only [Nat.sub_self,show i.val + 1 - i.val = 1 by omega,walk]
        exact ⟨pr.preserved (by omega) pp2 (by omega),
          sl.preserved (by omega) pb2 (by omega),eout⟩
      · have gt : (inc i).val ≤ j.val := by omega
        have st := steps j gt hhi
        have e1 : j.val - i.val = (j.val - (inc i).val) + 1 := by omega
        have e2 : j.val + 1 - i.val = (j.val + 1 - (inc i).val) + 1 := by omega
        dsimp only at st ⊢
        rw [e1,e2]
        exact st
    · exact (pb1.trans pb2).mono (by intro blk h; rcases h with h|h <;> omega)
    · exact (pp1.trans pp2).mono (by intro idx h; rcases h with h|h <;> omega)

theorem upperWalkSlots (a : Array Words 3#usize) (s : U8) (m : members a)
    (n : Nat) (i : Usize) (t : CTrace) (x : Words) (rem : i.val + n = 3)
    (ht : Good t) (hx : DigestCanonical x) :
    ∃ u, build_common_24_loop1 ⟨i,3#usize⟩ t s a x =
      .ok (u,walk a.val (upperBit s) n i x) ∧ Good u ∧
      DigestCanonical (walk a.val (upperBit s) n i x) ∧
      (∀ j : Usize, i.val ≤ j.val → j.val < 3 →
        let cur := walk a.val (upperBit s) (j.val - i.val) i x
        let sib := Path.get a.val j.val
        let b := upperBit s j
        let p := orient cur sib b
        PathRow u (21 + j.val) b cur p.1 p.2 ∧
        Slot u (54 + j.val) (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
        digestOfState24 (nodeOut p.1 p.2) = digest24OfArray (walk a.val (upperBit s) (j.val + 1 - i.val) i x)) ∧
      PreservedBlocks t u (fun blk => 54 + i.val ≤ blk ∧ blk < 57) ∧
      PathPreserved t u (fun idx => 21 + i.val ≤ idx ∧ idx < 24) ∧
      (ZeroTails t → ZeroTails u) := by
  induction n generalizing i t x with
  | zero =>
    have e : i = 3#usize := UScalar.val_eq_imp _ _ rem
    subst i
    refine ⟨t,?_,ht,hx,fun j h1 h2 => by change 3 ≤ j.val at h1; omega,
      fun _ _ _ => ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,
      fun _ _ _ _ _ => ⟨rfl,rfl⟩,id⟩
    unfold build_common_24_loop1
    rw [loop.eq_1]
    simp only [build_common_24_loop1.body,ended,uncurry,bind_ok,walk]
  | succ n ih =>
    have lt : i.val < 3 := by omega
    obtain ⟨read,cy⟩ := readSibling a i m lt
    have i1 : (Usize.wrapping_add 21#usize i).val = 21 + i.val := smallAdd (by change 21 + i.val ≤ 64; omega)
    have k1 : (Usize.wrapping_add 54#usize i).val = 54 + i.val := smallAdd (by change 54 + i.val ≤ 64; omega)
    obtain ⟨v,u,hv,hu,gu,cu,pr,sl,eout,pb1,pp1,zt1⟩ := climbOneSlot t
      (Usize.wrapping_add 21#usize i) (Usize.wrapping_add 54#usize i) x _ (upperBit s i) ht
      (by omega) (by omega) hx cy (upperSmall s i)
    rw [i1] at pr pp1
    rw [k1] at sl pb1
    have nextVal : (inc i).val = i.val + 1 := number i 3#usize lt
    obtain ⟨w,hw,gw,cw,steps,pb2,pp2,zt2⟩ := ih (inc i) u _ (by omega) gu cu
    refine ⟨w,?_,gw,cw,?_,?_,?_,fun zt => zt2 (zt1 zt)⟩
    · unfold build_common_24_loop1
      rw [loop.eq_1]
      simp only [build_common_24_loop1.body.eq_def s a ⟨i,3#usize⟩ t x,more i 3#usize lt,
        uncurry,bind_ok,lift,read,ordered x,← upperBit.eq_def,hv,hu,walk]
      exact hw
    · intro j hlo hhi
      by_cases eq : j.val = i.val
      · have ej : j = i := UScalar.val_eq_imp _ _ eq
        subst j
        simp only [Nat.sub_self,show i.val + 1 - i.val = 1 by omega,walk]
        exact ⟨pr.preserved (by omega) pp2 (by omega),
          sl.preserved (by omega) pb2 (by omega),eout⟩
      · have gt : (inc i).val ≤ j.val := by omega
        have st := steps j gt hhi
        have e1 : j.val - i.val = (j.val - (inc i).val) + 1 := by omega
        have e2 : j.val + 1 - i.val = (j.val + 1 - (inc i).val) + 1 := by omega
        dsimp only at st ⊢
        rw [e1,e2]
        exact st
    · exact (pb1.trans pb2).mono (by intro blk h; rcases h with h|h <;> omega)
    · exact (pp1.trans pp2).mono (by intro idx h; rcases h with h|h <;> omega)

theorem low_eq_zero_iff (n : U64) (i : Usize) (hi : i.val < 20) :
    Construction.low n i = 0#u64 ↔ n.val.testBit i.val = false := by
  have castVal : (UScalar.cast .U32 i).val = i.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  have shrVal : (U64.wrapping_shr n (UScalar.cast .U32 i)).val = n.val >>> i.val := by
    change (n.bv >>> ((UScalar.cast .U32 i).val % 64)).toNat = n.bv.toNat >>> i.val
    rw [castVal,Nat.mod_eq_of_lt (by omega),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have andVal : (Construction.low n i).val = (n.val >>> i.val) % 2 := by
    unfold Construction.low
    change (U64.wrapping_shr n (UScalar.cast .U32 i)).val &&& 1 = (n.val >>> i.val) % 2
    rw [shrVal,Nat.and_one_is_mod]
  rw [Nat.testBit,Nat.and_comm,Nat.and_one_is_mod,bne_eq_false_iff_eq]
  constructor
  · intro h
    have z : (Construction.low n i).val = 0 := congrArg UScalar.val h
    rw [andVal] at z
    exact z
  · intro h
    apply UScalar.val_eq_imp
    rw [andVal]
    exact h

def appendVal (s : Snapshot) : Nat → Usize → Words → Words
  | 0, _, x => x
  | n+1, i, x =>
    let next := if Construction.low s.next_pair_index i = 0#u64
      then Path.parent x (Path.empty i.val)
      else Path.parent (Path.get s.frontier.val i.val) x
    appendVal s n (inc i) next

private theorem updateFront_val (a : Front) (i : Usize) (x : Words) (lt : i.val < 20) :
    ∃ v, Array.update a i x = .ok v ∧ v.val = a.val.set i.val x := by
  have l : i.val < a.val.length := by rw [a.property]; exact lt
  simp [Array.update,List.getElem?_eq_getElem l,Array.from_val]

open IncrementalMerkleTree24 (append_one_loop) in
theorem appendBothSlots (s : Snapshot) (h : Live s) (n : Nat) (i : Usize)
    (a : Front) (b : Bool) (t : CTrace) (x : Words)
    (rem : i.val + n = 20) (g : Good t) (cx : DigestCanonical x) :
    ∃ f u, append_one_loop s.frontier s.next_pair_index a x b i = .ok (f,appendVal s n i x) ∧
      build_late_append_24_loop ⟨i,20#usize⟩ t s.next_pair_index s.frontier x =
        .ok (u,appendVal s n i x) ∧ Good u ∧
      (∀ l : Nat, i.val ≤ l → l < 20 →
        let cur := appendVal s (l - i.val) i x
        let next := appendVal s (l + 1 - i.val) i x
        if s.next_pair_index.val.testBit l = true then
          Slot u (34 + l) (nodeInit cur) (leftRate (Path.get s.frontier.val l))
            (nodeOut (Path.get s.frontier.val l) cur) ∧
          digestOfState24 (nodeOut (Path.get s.frontier.val l) cur) = digest24OfArray next
        else
          Slot u (34 + l) (nodeInit (Path.empty l)) (leftRate cur)
            (nodeOut cur (Path.empty l)) ∧
          digestOfState24 (nodeOut cur (Path.empty l)) = digest24OfArray next) ∧
      (b = true → f = a) ∧
      (b = false → ∀ k : Nat, i.val ≤ k → k < 20 →
        s.next_pair_index.val.testBit k = false →
        (∀ j, i.val ≤ j → j < k → s.next_pair_index.val.testBit j = true) →
        f.val[k]? = some (appendVal s (k - i.val) i x)) ∧
      PreservedBlocks t u (fun blk => 34 + i.val ≤ blk ∧ blk < 54) ∧
      PathPreserved t u (fun _ => False) ∧
      (ZeroTails t → ZeroTails u) := by
  induction n generalizing i a b t x with
  | zero =>
    have e : i = 20#usize := UScalar.val_eq_imp _ _ rem
    subst i
    refine ⟨a,t,?_,?_,g,fun l h1 h2 => by change 20 ≤ l at h1; omega,
      fun _ => rfl,fun _ k h1 h2 _ _ => by change 20 ≤ k at h1; omega,
      fun _ _ _ => ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,
      fun _ _ _ _ _ => ⟨rfl,rfl⟩,id⟩
    · unfold append_one_loop; rw [loop.eq_1]
      simp only [append_one_loop.body,TREE_DEPTH_24,lt_self_iff_false,ite_false,bind_ok,appendVal]
    · unfold build_late_append_24_loop; rw [loop.eq_1]
      simp only [build_late_append_24_loop.body,ended,bind_ok,uncurry,appendVal]
  | succ n ih =>
    have lt : i.val < 20 := by omega
    have yes : i < TREE_DEPTH_24 := by unfold TREE_DEPTH_24; exact lt
    have nextVal : (inc i).val = i.val + 1 := number i 20#usize lt
    have room : (Usize.wrapping_add 34#usize i).val = 34 + i.val := smallAdd (by change 34 + i.val ≤ 64; omega)
    obtain ⟨read,cy⟩ := readSibling _ i h.front lt
    have empty := Path.readEmpty i (by omega)
    have atLevel (l r : Words) : merkle_node_compress_24 l r = .ok (Path.parent l r) :=
      (node _ _).choose_spec.1
    by_cases bit : Construction.low s.next_pair_index i = 0#u64
    · have bitFalse : s.next_pair_index.val.testBit i.val = false := (low_eq_zero_iff _ _ lt).mp bit
      have ey := h.empty i lt bit
      rw [ey] at cy
      obtain ⟨d,v,hv,gv,cd,ed,eout,sl,aw⟩ := nodeSlot t (Usize.wrapping_add 34#usize i) x (Path.empty i.val)
        g (by omega) (cleanOfCanonical _ cx) (cleanOfCanonical _ cy)
      obtain ⟨_,ca,eq⟩ := (node x (Path.empty i.val)).choose_spec
      have eqd : d = Path.parent x (Path.empty i.val) := sameWords cd ca (ed.trans eq.symm)
      subst eqd
      rw [room] at sl aw
      obtain ⟨y,upd,eyval⟩ := updateFront_val a i x lt
      obtain ⟨f,u,app,run,gu,slots,hbT,hbF,pb2,pp2,zt2⟩ := ih (inc i) (if b then a else y) true v _ (by omega) gv cd
      have appStep : appendVal s (n + 1) i x = appendVal s n (inc i) (Path.parent x (Path.empty i.val)) := by
        simp only [appendVal,bit,ite_true]
      refine ⟨f,u,?_,?_,gu,?_,?_,?_,?_,?_,fun zt => zt2 (zt.away aw)⟩
      · rw [appStep]
        unfold append_one_loop; rw [loop.eq_1]
        cases b <;> simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def s.frontier s.next_pair_index a x _ i,
          yes,ite_true,lift,bind_ok,← Construction.low.eq_def,bit,Bool.false_eq_true,ite_false,upd,empty,atLevel,uncurry] <;> exact app
      · rw [appStep]
        unfold build_late_append_24_loop; rw [loop.eq_1]
        simp only [build_late_append_24_loop.body.eq_def _ _ ⟨i,20#usize⟩ t x,more i 20#usize lt,
          lift,bind_ok,uncurry,← Construction.low.eq_def,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
          aspis_core.field.M31.ZERO,decide_eq_true_eq,bitCast,bit,ite_true,empty,Construction.ordered,orient,hv]
        exact run
      · intro l hlo hhi
        by_cases eq : l = i.val
        · subst eq
          simp only [bitFalse,Bool.false_eq_true,ite_false,Nat.sub_self,
            show i.val + 1 - i.val = 1 by omega,appendVal,bit,ite_true]
          exact ⟨sl.preserved (by omega) pb2 (by omega),eout⟩
        · have gt : (inc i).val ≤ l := by omega
          have st := slots l gt hhi
          have e1 : l - i.val = (l - (inc i).val) + 1 := by omega
          have e2 : l + 1 - i.val = (l + 1 - (inc i).val) + 1 := by omega
          dsimp only at st ⊢
          rw [e1,e2]
          simpa only [appendVal,bit,ite_true] using st
      · intro hbt
        have eqf := hbT rfl
        simp only [hbt,ite_true] at eqf
        exact eqf
      · intro hbf k hk1 hk2 hkf hprev
        have ek : k = i.val := by
          by_contra ne
          have tbit := hprev i.val le_rfl (by omega)
          rw [bitFalse] at tbit; cases tbit
        subst ek
        have eqf := hbT rfl
        simp only [hbf,Bool.false_eq_true,ite_false] at eqf
        rw [eqf,eyval,List.getElem?_set_self (by rw [a.property]; exact lt),Nat.sub_self]
        rfl
      · exact ((PreservedBlocks.ofAway aw).trans pb2).mono (by intro blk h; rcases h with h|h <;> omega)
      · exact ((PathPreserved.ofAway (by omega) aw).trans pp2).mono (by intro _ h; cases h <;> assumption)
    · have bitTrue : s.next_pair_index.val.testBit i.val = true := by
        cases htb : s.next_pair_index.val.testBit i.val
        · exact absurd ((low_eq_zero_iff _ _ lt).mpr htb) bit
        · rfl
      obtain ⟨d,v,hv,gv,cd,ed,eout,sl,aw⟩ := nodeSlot t (Usize.wrapping_add 34#usize i) (Path.get s.frontier.val i.val) x
        g (by omega) (cleanOfCanonical _ cy) (cleanOfCanonical _ cx)
      obtain ⟨_,ca,eq⟩ := (node (Path.get s.frontier.val i.val) x).choose_spec
      have eqd : d = Path.parent (Path.get s.frontier.val i.val) x := sameWords cd ca (ed.trans eq.symm)
      subst eqd
      rw [room] at sl aw
      obtain ⟨y,upd,eyval⟩ := updateFront_val a i (Path.empty i.val) lt
      obtain ⟨f,u,app,run,gu,slots,hbT,hbF,pb2,pp2,zt2⟩ := ih (inc i) (if b then a else y) b v _ (by omega) gv cd
      have appStep : appendVal s (n + 1) i x = appendVal s n (inc i) (Path.parent (Path.get s.frontier.val i.val) x) := by
        simp only [appendVal,bit,ite_false]
      refine ⟨f,u,?_,?_,gu,?_,?_,?_,?_,?_,fun zt => zt2 (zt.away aw)⟩
      · rw [appStep]
        unfold append_one_loop; rw [loop.eq_1]
        cases b <;> simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def s.frontier s.next_pair_index a x _ i,
          yes,ite_true,lift,bind_ok,← Construction.low.eq_def,bit,Bool.false_eq_true,ite_false,upd,empty,read,atLevel,uncurry] <;> exact app
      · rw [appStep]
        unfold build_late_append_24_loop; rw [loop.eq_1]
        simp only [build_late_append_24_loop.body.eq_def _ _ ⟨i,20#usize⟩ t x,more i 20#usize lt,
          lift,bind_ok,uncurry,← Construction.low.eq_def,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
          aspis_core.field.M31.ZERO,decide_eq_true_eq,bitCast,bit,ite_false,read,Construction.ordered,orient,hv]
        exact run
      · intro l hlo hhi
        by_cases eq : l = i.val
        · subst eq
          simp only [bitTrue,ite_true,Nat.sub_self,show i.val + 1 - i.val = 1 by omega,
            appendVal,bit,ite_false]
          exact ⟨sl.preserved (by omega) pb2 (by omega),eout⟩
        · have gt : (inc i).val ≤ l := by omega
          have st := slots l gt hhi
          have e1 : l - i.val = (l - (inc i).val) + 1 := by omega
          have e2 : l + 1 - i.val = (l + 1 - (inc i).val) + 1 := by omega
          dsimp only at st ⊢
          rw [e1,e2]
          simpa only [appendVal,bit,ite_false] using st
      · intro hbt
        have eqf := hbT hbt
        simp only [hbt,ite_true] at eqf
        exact eqf
      · intro hbf k hk1 hk2 hkf hprev
        have ne : k ≠ i.val := by intro e; subst e; rw [bitTrue] at hkf; cases hkf
        have gt : (inc i).val ≤ k := by omega
        have eqf := hbF hbf k gt hk2 hkf (fun j hj1 hj2 => hprev j (by omega) hj2)
        have e1 : k - i.val = (k - (inc i).val) + 1 := by omega
        rw [e1,appendVal,ite_eq_right bit]
        exact eqf
      · exact ((PreservedBlocks.ofAway aw).trans pb2).mono (by intro blk h; rcases h with h|h <;> omega)
      · exact ((PathPreserved.ofAway (by omega) aw).trans pp2).mono (by intro _ h; cases h <;> assumption)

#print axioms climbOneSlot
#print axioms localWalkSlots
#print axioms upperWalkSlots
#print axioms appendBothSlots
end V2.ClientProof.Round
