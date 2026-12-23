import BlockAir
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words packed squeeze)
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option pp.maxSteps 140

private theorem core_cmp_min_usize (a b : Usize) :
    core.cmp.min core.cmp.OrdUsize a b = Result.ok (if a.val ≤ b.val then a else b) := by
  simp only [core.cmp.min, core.cmp.impls.OrdUsize.min, liftFun2]
  by_cases h : b < a
  · have hv : ¬ (a.val ≤ b.val) := by change b.val < a.val at h; omega
    simp [h, hv]
  · have hv : a.val ≤ b.val := by change ¬ (b.val < a.val) at h; omega
    simp [h, hv]

theorem blockSlot (t : CTrace) (k : Usize) (s : State) (rate : Rate)
    (ht : Good t) (room : k.val < 57) (cs : StateCanonical s) (cr : Clean rate.val) :
    ∃ v u, write_permutation_24 t k s rate = .ok (v,u) ∧ Good u ∧ StateCanonical v ∧
      state24OfArray v = Perm.permute24 (absorb (state24OfArray s) rate.val 0 14) ∧
      Slot u k.val (state24OfArray s) (fun j => wordAt rate.val j) (state24OfArray v) ∧
      Away t u (16*k.val) := by
  obtain ⟨v,u,h,gu,cv,st,aw⟩ := physical t k s rate ht room cs cr
  obtain ⟨v',u',h',_,_,ev⟩ := block t k s rate ht room cs cr
  have eq := Result.ok_injective (h.symm.trans h')
  cases congrArg Prod.fst eq
  cases congrArg Prod.snd eq
  exact ⟨v,u,h,gu,cv,ev,⟨rate,fun _ _ => rfl,st⟩,aw⟩

theorem paddingSlot (t : CTrace) (k : Usize) (ht : Good t) (room : k.val < 57) :
    ∃ v u, write_permutation_24 t k Construction.zeroState Construction.zeroRate = .ok (v,u) ∧
      Good u ∧ Slot u k.val (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0)) ∧
      Away t u (16*k.val) := by
  have cs : StateCanonical Construction.zeroState := by
    intro i
    simp only [Construction.zeroState,Array.repeat,Array.from_val,List.getElem_replicate,
      aspis_core.field.M31.ZERO]
    decide
  have cr : Clean Construction.zeroRate.val := by
    simp [Construction.zeroRate,Clean,Array.repeat,Array.from_val,aspis_core.field.M31.ZERO,P24]
  obtain ⟨v,u,h,gu,_,ev,sl,aw⟩ := blockSlot t k Construction.zeroState Construction.zeroRate ht room cs cr
  have sz : state24OfArray Construction.zeroState = fun _ => 0 := by
    funext i
    simp only [state24OfArray,Construction.zeroState,Array.repeat,Array.from_val,
      List.getElem_replicate,aspis_core.field.M31.ZERO,UScalar.ofNatCore_val_eq,Nat.cast_zero]
  have rz : ∀ j < 14, wordAt Construction.zeroRate.val j = 0 := by
    intro j hj
    simp only [wordAt,Construction.zeroRate,Array.repeat,Array.from_val,List.getElem?_replicate,
      hj,ite_true,Option.getD_some,aspis_core.field.M31.ZERO,UScalar.ofNatCore_val_eq,Nat.cast_zero]
  have az : absorb (state24OfArray Construction.zeroState) Construction.zeroRate.val 0 14 = fun _ => 0 := by
    funext i
    simp only [absorb,sz,Nat.zero_add]
    split
    · next h => rw [rz i.val h,zero_add]
    · rfl
  obtain ⟨rate,er,st⟩ := sl
  rw [sz,ev,az] at st
  exact ⟨v,u,h,gu,⟨rate,fun j hj => (er j hj).trans (rz j hj),st⟩,aw⟩

theorem saltSlot (t : CTrace) (k : Usize) (s : State) (dom : U32)
    (ht : Good t) (room : k.val < 57) (cs : StateCanonical s) (cd : dom.val < P24) :
    ∃ rate v u d, Array.update Construction.zeroRate 0#usize dom = .ok rate ∧
      write_permutation_24 t k s rate = .ok (v,u) ∧ extract_packed_salt_24 v = .ok d ∧
      Good u ∧ DigestCanonical d ∧
      digest24OfArray d = ClientProof.packed (state24OfArray v) ∧
      digest24OfArray d = squeeze (state24OfArray s) dom.val ∧
      Slot u k.val (state24OfArray s) (fun j => if j = 0 then (dom.val : M24) else 0) (state24OfArray v) ∧
      Away t u (16*k.val) := by
  have set : ∃ a : Rate, Array.update Construction.zeroRate 0#usize dom = .ok a ∧
      a.val = dom :: List.replicate 13 (0#u32) := by
    simp [Array.update,Construction.zeroRate,Array.repeat,Array.from_val,List.replicate,
      aspis_core.field.M31.ZERO]
  obtain ⟨a,ha,ea⟩ := set
  have clean : Clean a.val := by rw [ea]; simp [Clean,cd]
  obtain ⟨v,u,hw,gu,cv,ev,sl,aw⟩ := blockSlot t k s a ht room cs clean
  obtain ⟨d,hd,ed,cc⟩ := extract v
  have rwRate : ∀ j < 14, wordAt a.val j = if j = 0 then (dom.val : M24) else 0 := by
    intro j hj
    simp only [wordAt,ea]
    cases j with
    | zero => simp only [List.getElem?_cons_zero,Option.getD_some,ite_true]
    | succ n =>
      have hn : n < 13 := by omega
      simp only [List.getElem?_cons_succ,List.getElem?_replicate,hn,ite_true,Option.getD_some,
        UScalar.ofNatCore_val_eq,Nat.cast_zero,Nat.succ_ne_zero,ite_false]
  have eq : absorb (state24OfArray s) a.val 0 14 = bump (state24OfArray s) 0 dom.val := by
    funext i
    simp only [absorb,bump,Nat.zero_add]
    by_cases h : i.val < 14
    · rw [ite_eq_left h,rwRate i.val h]
      by_cases z : i.val = 0
      · simp only [z,ite_true]
      · simp only [z,ite_false,add_zero]
    · simp only [h,ite_false,show i.val ≠ 0 by omega]
  obtain ⟨rate,er,st⟩ := sl
  refine ⟨a,v,u,d,ha,hw,hd,gu,cc cv,ed,by rw [ed,ev,eq,squeeze],
    ⟨rate,fun j hj => (er j hj).trans (rwRate j hj),st⟩,aw⟩

theorem feedSlot (s : Slice U32) (t : CTrace) (k count : Usize) (st : State) (off stop : Usize)
    (ht : Good t) (room : k.val + count.val < 57)
    (can : StateCanonical st) (clean : Clean s.val) (len : s.val.length ≤ 24)
    (lt : off.val < s.val.length) (eq : stop.val = min (off.val+14) s.val.length) :
    ∃ u v, write_sponge_state_24_loop0 t k s st count off =
      write_sponge_state_24_loop0 u k s v (Usize.wrapping_add count 1#usize) stop ∧
      Good u ∧ StateCanonical v ∧
      state24OfArray v = Perm.permute24 (absorb (state24OfArray st) s.val off.val (stop.val-off.val)) ∧
      Slot u (k.val + count.val) (state24OfArray st)
        (fun j => if j < stop.val - off.val then wordAt s.val (off.val + j) else 0) (state24OfArray v) ∧
      Away t u (16*(k.val + count.val)) := by
  obtain ⟨a,ha,ca,ea⟩ := fill s off stop clean (by omega) (by omega) (by omega) (by omega)
  have idx : (Usize.wrapping_add k count).val = k.val + count.val := smallAdd (by omega)
  obtain ⟨v,u,hv,gu,cv,ev,sl,aw⟩ := blockSlot t (Usize.wrapping_add k count) st a ht
    (by rw [idx]; exact room) can ca
  rw [idx] at sl aw
  have yes : off < s.len := lt
  have sz : s.len.val = s.val.length := rfl
  have plus14 : (Usize.wrapping_add off POSEIDON24_RATE).val = off.val+14 := by
    unfold POSEIDON24_RATE; exact smallAdd (b := 14#usize) (by change off.val+14 ≤ 64; omega)
  have stopEq : core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add off POSEIDON24_RATE) s.len = .ok stop := by
    rw [core_cmp_min_usize]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    split <;> omega
  obtain ⟨rate,er,st'⟩ := sl
  refine ⟨u,v,?_,gu,cv,?_,⟨rate,fun j hj => (er j hj).trans (ea j hj),st'⟩,aw⟩
  · unfold write_sponge_state_24_loop0
    rw [loop.eq_1]
    simp only [write_sponge_state_24_loop0.body,yes,ite_true,lift,bind_ok,stopEq,ha,hv,uncurry]
  · rw [ev]; congr 1; funext i; unfold absorb
    by_cases h : i.val < 14
    · simp only [h,ite_true,Nat.zero_add,ea i.val h]; split <;> simp only [add_zero]
    · rw [ite_eq_right h,ite_eq_right (by omega)]

theorem sponge1Slot (t : CTrace) (k : Usize) (dom : U32) (s : Slice U32)
    (ht : Good t) (room : k.val < 57) (hd : dom.val < P24) (clean : Clean s.val)
    (lo : 0 < s.val.length) (hi : s.val.length ≤ 14) :
    ∃ d u, write_sponge_24 t k dom s = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = digestOfState24 (sponge dom.val s.val) ∧
      Slot u k.val (ClientProof.initial dom.val s.val.length)
        (fun j => if j < s.val.length then wordAt s.val j else 0) (sponge dom.val s.val) ∧
      Away t u (16*k.val) := by
  have sz : s.len.val = s.val.length := rfl
  obtain ⟨z,hz,cz,ez⟩ := beginWrite s dom hd t k (by omega)
  obtain ⟨u,v,e,gu,cv,ev,sl,aw⟩ := feedSlot s t k 0#usize z 0#usize s.len ht
    (by change k.val + 0 < 57; omega) cz clean (by omega) lo (by rw [sz]; change s.val.length = min (0+14) s.val.length; omega)
  have hst : write_sponge_state_24 t k dom s = .ok (v,u) := hz.trans (e.trans (stopAt _ _ _ _ _))
  have eqv : state24OfArray v = sponge dom.val s.val := by
    rw [ev,ez,sz]; change Perm.permute24 (absorb (ClientProof.initial dom.val s.val.length) s.val 0 (s.val.length - 0)) = _
    simp only [Nat.sub_zero,sponge,ite_eq_left hi,min_eq_right hi]
  obtain ⟨d,hd',ed,cd⟩ := firstTen_spec v
  have hwr : write_sponge_24 t k dom s = .ok (d,u) := by
    have eq : write_sponge_24 t k dom s = (do
      let (state,trace) ← write_sponge_state_24 t k dom s
      let x ← firstTen state
      Result.ok (x,trace)) := by simp only [write_sponge_24,firstTen,Aeneas.Std.bind_assoc,bind_ok]
    rw [eq,hst,bind_ok]; simp only [uncurry,hd',bind_ok]
  change Slot u (k.val + 0) _ _ _ at sl
  change Away t u (16*(k.val + 0)) at aw
  rw [Nat.add_zero] at sl aw
  obtain ⟨rate,er,st'⟩ := sl
  rw [ez,eqv] at st'
  refine ⟨d,u,hwr,gu,cd cv,by rw [ed,eqv],⟨rate,?_,st'⟩,aw⟩
  intro j hj
  have h := er j hj
  rw [sz] at h
  change wordAt rate.val j = if j < s.val.length - 0 then wordAt s.val (0 + j) else 0 at h
  rw [Nat.sub_zero,Nat.zero_add] at h
  exact h

theorem sponge2StateSlot (t : CTrace) (k : Usize) (dom : U32) (s : Slice U32)
    (ht : Good t) (room : k.val + 1 < 57) (hd : dom.val < P24) (clean : Clean s.val)
    (lo : 14 < s.val.length) (hi : s.val.length ≤ 24) :
    let mid := Perm.permute24 (absorb (ClientProof.initial dom.val s.val.length) s.val 0 14)
    ∃ v u, write_sponge_state_24 t k dom s = .ok (v,u) ∧ Good u ∧ StateCanonical v ∧
      state24OfArray v = sponge dom.val s.val ∧
      Slot u k.val (ClientProof.initial dom.val s.val.length) (fun j => wordAt s.val j) mid ∧
      Slot u (k.val + 1) mid (fun j => if j < s.val.length - 14 then wordAt s.val (14 + j) else 0)
        (sponge dom.val s.val) ∧
      PreservedBlocks t u (fun b => b = k.val ∨ b = k.val + 1) ∧
      PathPreserved t u (fun _ => False) ∧ (ZeroTails t → ZeroTails u) := by
  dsimp only
  have sz : s.len.val = s.val.length := rfl
  obtain ⟨z,hz,cz,ez⟩ := beginWrite s dom hd t k hi
  obtain ⟨a,b,e1,ga,cb,eb,sl1,aw1⟩ := feedSlot s t k 0#usize z 0#usize 14#usize ht
    (by change k.val + 0 < 57; omega) cz clean hi (by change 0 < s.val.length; omega)
    (by change 14 = min (0+14) s.val.length; omega)
  have c1 : (Usize.wrapping_add 0#usize 1#usize).val = 1 := smallAdd (by decide)
  obtain ⟨u,v,e2,gu,cv,ev,sl2,aw2⟩ := feedSlot s a k (Usize.wrapping_add 0#usize 1#usize) b 14#usize s.len ga
    (by rw [c1]; exact room) cb clean hi (by change 14 < s.val.length; exact lo)
    (by rw [sz]; change s.val.length = min (14+14) s.val.length; omega)
  have hst : write_sponge_state_24 t k dom s = .ok (v,u) := hz.trans (e1.trans (e2.trans (stopAt _ _ _ _ _)))
  have midEq : state24OfArray b = Perm.permute24 (absorb (ClientProof.initial dom.val s.val.length) s.val 0 14) := by
    rw [eb,ez]; rfl
  have eqv : state24OfArray v = sponge dom.val s.val := by
    rw [ev,midEq,sz]
    change Perm.permute24 (absorb _ s.val 14 (s.val.length - 14)) = _
    simp only [sponge,ite_eq_right (show ¬s.val.length ≤ 14 by omega),min_eq_left (by omega : 14 ≤ s.val.length)]
  change Slot a (k.val + 0) _ _ _ at sl1
  change Away t a (16*(k.val + 0)) at aw1
  rw [Nat.add_zero] at sl1 aw1
  rw [c1] at sl2 aw2
  have sl1u : Slot u k.val (ClientProof.initial dom.val s.val.length) (fun j => wordAt s.val j)
      (Perm.permute24 (absorb (ClientProof.initial dom.val s.val.length) s.val 0 14)) := by
    obtain ⟨rate,er,st1⟩ := sl1.away (by omega) aw2 (by omega)
    rw [ez,midEq] at st1
    refine ⟨rate,?_,st1⟩
    intro j hj
    have h := er j hj
    change wordAt rate.val j = if j < 14 - 0 then wordAt s.val (0 + j) else 0 at h
    rw [Nat.sub_zero,Nat.zero_add,ite_eq_left hj] at h
    exact h
  have sl2u : Slot u (k.val + 1) (Perm.permute24 (absorb (ClientProof.initial dom.val s.val.length) s.val 0 14))
      (fun j => if j < s.val.length - 14 then wordAt s.val (14 + j) else 0) (sponge dom.val s.val) := by
    obtain ⟨rate,er,st2⟩ := sl2
    rw [midEq,eqv] at st2
    refine ⟨rate,?_,st2⟩
    intro j hj
    have h := er j hj
    rw [sz] at h
    exact h
  refine ⟨v,u,hst,gu,cv,eqv,sl1u,sl2u,?_,?_,fun zt => (zt.away aw1).away aw2⟩
  · exact (PreservedBlocks.ofAway aw1).trans (PreservedBlocks.ofAway aw2)
  · exact ((PathPreserved.ofAway (by omega) aw1).trans (PathPreserved.ofAway room aw2)).mono (by intro _ h; cases h <;> assumption)

theorem sponge2DigestSlot (t : CTrace) (k : Usize) (dom : U32) (s : Slice U32)
    (ht : Good t) (room : k.val + 1 < 57) (hd : dom.val < P24) (clean : Clean s.val)
    (lo : 14 < s.val.length) (hi : s.val.length ≤ 24) :
    let mid := Perm.permute24 (absorb (ClientProof.initial dom.val s.val.length) s.val 0 14)
    ∃ d u, write_sponge_24 t k dom s = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = digestOfState24 (sponge dom.val s.val) ∧
      Slot u k.val (ClientProof.initial dom.val s.val.length) (fun j => wordAt s.val j) mid ∧
      Slot u (k.val + 1) mid (fun j => if j < s.val.length - 14 then wordAt s.val (14 + j) else 0)
        (sponge dom.val s.val) ∧
      PreservedBlocks t u (fun b => b = k.val ∨ b = k.val + 1) ∧
      PathPreserved t u (fun _ => False) ∧ (ZeroTails t → ZeroTails u) := by
  dsimp only
  obtain ⟨v,u,hst,gu,cv,eqv,sl1,sl2,pb,pp,zt⟩ := sponge2StateSlot t k dom s ht room hd clean lo hi
  obtain ⟨d,hd',ed,cd⟩ := firstTen_spec v
  have hwr : write_sponge_24 t k dom s = .ok (d,u) := by
    have eq : write_sponge_24 t k dom s = (do
      let (state,trace) ← write_sponge_state_24 t k dom s
      let x ← firstTen state
      Result.ok (x,trace)) := by simp only [write_sponge_24,firstTen,Aeneas.Std.bind_assoc,bind_ok]
    rw [eq,hst,bind_ok]; simp only [uncurry,hd',bind_ok]
  exact ⟨d,u,hwr,gu,cd cv,by rw [ed,eqv],sl1,sl2,pb,pp,zt⟩

def pairInit (r : Words) (b : Bool) : State24 :=
  fun i => wordAt (zeros ++ r.val ++ [0#u32,0#u32,if b then 1#u32 else 0#u32,1095962630#u32]) i.val

def pairOut (l r : Words) (b : Bool) : State24 :=
  Perm.permute24 (fun i => wordAt (l.val ++ r.val ++ [0#u32,0#u32,if b then 1#u32 else 0#u32,1095962630#u32]) i.val)

def nodeInit (r : Words) : State24 :=
  fun i => wordAt (zeros ++ r.val ++ [0#u32,0#u32,0#u32,1095962629#u32]) i.val

def nodeOut (l r : Words) : State24 :=
  Perm.permute24 (fun i => wordAt (l.val ++ r.val ++ [0#u32,0#u32,0#u32,1095962629#u32]) i.val)

def leftRate (l : Words) : Nat → M24 :=
  fun j => if j < 10 then wordAt l.val j else 0

private theorem leftRate_eq (a : Rate) (l : Words) (ea : a.val = l.val ++ List.replicate 4 0#u32) :
    ∀ j < 14, wordAt a.val j = leftRate l j := by
  intro j hj
  have nl : l.val.length = 10 := l.property
  unfold wordAt leftRate
  rw [ea]
  by_cases lt : j < 10
  · rw [ite_eq_left lt,List.getElem?_append_left (by omega)]
    rfl
  · rw [ite_eq_right lt,List.getElem?_append_right (by omega),nl,List.getElem?_replicate,
      ite_eq_left (by omega : j - 10 < 4)]
    rfl

theorem finishHashSlot (t : CTrace) (k : Usize) (s : State) (a : Rate) (l : Words) (tail : List U32)
    (ht : Good t) (hk : k.val < 57) (hl : Clean l.val) (hc : Clean tail)
    (hs : s.val = zeros ++ tail) (ha : a.val = l.val ++ List.replicate 4 0#u32) :
    ∃ d u, finishBlock t k s a = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = digestOfState24 (Perm.permute24 (fun i => wordAt (l.val ++ tail) i.val)) ∧
      Slot u k.val (fun i => wordAt (zeros ++ tail) i.val) (leftRate l)
        (Perm.permute24 (fun i => wordAt (l.val ++ tail) i.val)) ∧
      Away t u (16*k.val) := by
  have cs : Clean s.val := by rw [hs]; exact appendClean (by simp [Clean,zeros,P24]) hc
  have ca : Clean a.val := by rw [ha]; exact appendClean hl (by simp [Clean,P24])
  obtain ⟨v,u,e,g,c,f,sl,aw⟩ := blockSlot t k s a ht hk (fun _ => cs _ (List.getElem_mem _)) ca
  obtain ⟨d,hd,ed,cd⟩ := firstTen_spec v
  have initEq : state24OfArray s = fun i => wordAt (zeros ++ tail) i.val := by
    funext i
    have hi : i.val < s.val.length := by rw [s.property]; exact i.isLt
    simp only [state24OfArray,wordAt,← hs,List.getElem?_eq_getElem hi,Option.getD_some]
  have outEq : state24OfArray v = Perm.permute24 (fun i => wordAt (l.val ++ tail) i.val) :=
    f.trans (congrArg Perm.permute24 (merge s a l tail hs ha))
  obtain ⟨rate,er,st'⟩ := sl
  rw [initEq,outEq] at st'
  exact ⟨d,u,by simp only [finishBlock,e,bind_ok,uncurry,hd],g,cd c,by rw [ed,outEq],
    ⟨rate,fun j hj => (er j hj).trans (leftRate_eq a l ha j hj),st'⟩,aw⟩

theorem pairLeafSlot (t : CTrace) (k : Usize) (l r : Words) (b : Bool)
    (ht : Good t) (hk : k.val < 57) (hl : Clean l.val) (hr : Clean r.val) :
    ∃ d u, write_pair_leaf_24 t k l r b = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = Path.pairModel l r b ∧
      digestOfState24 (pairOut l r b) = Path.pairModel l r b ∧
      Slot u k.val (pairInit r b) (leftRate l) (pairOut l r b) ∧
      Away t u (16*k.val) := by
  obtain ⟨s,a,es,ea,_,e⟩ := splitInput l r t k
  let pre := zeros ++ r.val ++ [0#u32,0#u32]
  have n : pre.length = 22 := by simp [pre,zeros,r.property]
  have data : s.val = pre ++ [0#u32,0#u32] := by
    rw [es]; simp [pre,List.append_assoc,List.replicate]
  obtain ⟨_,w,h1,h2,ew⟩ := lastTwo s pre 22#usize 23#usize
    (if b then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO)
    PAIR_LEAF_COMPRESSION_TWEAK data (by rw [n]; rfl) (by rw [n]; rfl)
  let tail := r.val ++ [0#u32,0#u32,if b then 1#u32 else 0#u32,1095962630#u32]
  have c : Clean tail := appendClean hr (by cases b <;> simp [Clean,P24])
  have enc : w.val = zeros ++ tail := by
    rw [ew]; simp [pre,tail,PAIR_LEAF_COMPRESSION_TWEAK,aspis_core.field.M31.ONE,aspis_core.field.M31.ZERO]
  obtain ⟨d,u,hf,gu,cd,ed,sl,aw⟩ := finishHashSlot t k w a l tail ht hk hl c enc ea
  have hp : write_pair_leaf_24 t k l r b = .ok (d,u) := by simp only [e,h1,h2,bind_ok,hf]
  have initEq : (fun i : Fin 24 => wordAt (zeros ++ tail) i.val) = pairInit r b := by
    funext i; simp only [pairInit,tail,List.append_assoc]
  have outEq : Perm.permute24 (fun i : Fin 24 => wordAt (l.val ++ tail) i.val) = pairOut l r b := by
    congr 1; funext i; simp only [tail,List.append_assoc]
  have modEq : digestOfState24 (pairOut l r b) = Path.pairModel l r b := by
    unfold Path.pairModel Path.pairInput pairOut
    simp only [List.append_assoc]
  rw [initEq,outEq] at sl
  rw [outEq,modEq] at ed
  exact ⟨d,u,hp,gu,cd,ed,modEq,sl,aw⟩

theorem nodeSlot (t : CTrace) (k : Usize) (l r : Words)
    (ht : Good t) (hk : k.val < 57) (hl : Clean l.val) (hr : Clean r.val) :
    ∃ d u, write_node_24 t k l r = .ok (d,u) ∧ Good u ∧ DigestCanonical d ∧
      digest24OfArray d = Perm.nodeCompress (digest24OfArray l) (digest24OfArray r) ∧
      digestOfState24 (nodeOut l r) = digest24OfArray d ∧
      Slot u k.val (nodeInit r) (leftRate l) (nodeOut l r) ∧
      Away t u (16*k.val) := by
  obtain ⟨s,a,es,ea,e,_⟩ := splitInput l r t k
  let pre := zeros ++ r.val ++ [0#u32,0#u32,0#u32]
  have n : pre.length = 23 := by simp [pre,zeros,r.property]
  have data : s.val = pre ++ [0#u32] := by rw [es]; simp [pre,List.replicate]
  have upd : ∃ w, Array.update s 23#usize aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK =
      .ok w ∧ w.val = s.val.set 23 (1095962629#u32) := by
    simp [Array.update,s.property,Array.from_val,aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]
  obtain ⟨w,hw,ew⟩ := upd
  let tail := r.val ++ [0#u32,0#u32,0#u32,1095962629#u32]
  have c : Clean tail := appendClean hr (by simp [Clean,P24])
  have enc : w.val = zeros ++ tail := by
    rw [ew,data,← n,List.set_append_right _ _ (le_refl pre.length)]
    simp [pre,tail]
  obtain ⟨d,u,hf,gu,cd,ed,sl,aw⟩ := finishHashSlot t k w a l tail ht hk hl c enc ea
  have hn : write_node_24 t k l r = .ok (d,u) := by rw [e,hw,bind_ok,hf]
  have initEq : (fun i : Fin 24 => wordAt (zeros ++ tail) i.val) = nodeInit r := by
    funext i; simp only [nodeInit,tail,List.append_assoc]
  have outEq : Perm.permute24 (fun i : Fin 24 => wordAt (l.val ++ tail) i.val) = nodeOut l r := by
    congr 1; funext i; simp only [tail,List.append_assoc]
  rw [initEq,outEq] at sl
  have modEq : digestOfState24 (nodeOut l r) = Perm.nodeCompress (digest24OfArray l) (digest24OfArray r) := by
    rw [← outEq]; exact nodeState l r
  rw [outEq,modEq] at ed
  exact ⟨d,u,hn,gu,cd,ed,modEq.trans ed.symm,sl,aw⟩

#print axioms blockSlot
#print axioms paddingSlot
#print axioms saltSlot
#print axioms sponge1Slot
#print axioms sponge2StateSlot
#print axioms pairLeafSlot
#print axioms nodeSlot
end V2.ClientProof.Round
