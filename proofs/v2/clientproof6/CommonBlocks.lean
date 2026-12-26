import WalkBlocks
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

private theorem copy2 : build_common_24_loop2 = build_common_24_loop0 := by with_unfolding_all rfl
private theorem copy3 : build_common_24_loop3 = build_common_24_loop1 := by with_unfolding_all rfl
private theorem copy4 : build_common_24_loop4 = build_common_24_loop0 := by with_unfolding_all rfl
private theorem copy5 : build_common_24_loop5 = build_common_24_loop1 := by with_unfolding_all rfl
private theorem copy6 : build_common_24_loop6 = build_common_24_loop0 := by with_unfolding_all rfl
private theorem copy7 : build_common_24_loop7 = build_common_24_loop1 := by with_unfolding_all rfl

structure CommonRecord (owner : Words) (x : Input) (a : U32) (anchor nullifier : Words) (u : CTrace) : Prop where
  zt : ZeroTails u
  ownerEq : digest24OfArray owner = digestOfState24 (sponge 0x41530001 x.nullifier_key.val)
  b0 : Slot u 0 (ClientProof.initial 0x41530001 10)
    (fun j => if j < 10 then wordAt x.nullifier_key.val j else 0)
    (sponge 0x41530001 x.nullifier_key.val)
  b1 : let inN := owner.val ++ x.salt.val ++ [x.value, a]
    Slot u 1 (ClientProof.initial 0x41530003 22) (fun j => wordAt inN j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) inN 0 14))
  b2 : let inN := owner.val ++ x.salt.val ++ [x.value, a]
    Slot u 2 (Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) inN 0 14))
      (fun j => if j < 8 then wordAt inN (14 + j) else 0)
      (sponge 0x41530003 inN)
  b2Out : digestOfState24 (sponge 0x41530003 (owner.val ++ x.salt.val ++ [x.value, a])) =
    digest24OfArray (chosen x)
  b3 : Slot u 3 (fun _ => 0) (fun _ => 0) (Perm.permute24 (fun _ => 0))
  p0 : PathRow u 0 (slot x) (chosen x) x.pair_leaf.first_commitment x.pair_leaf.second_commitment
  b4 : Slot u 4 (pairInit x.pair_leaf.second_commitment (occ x))
    (leftRate x.pair_leaf.first_commitment)
    (pairOut x.pair_leaf.first_commitment x.pair_leaf.second_commitment (occ x))
  b4Out : digestOfState24 (pairOut x.pair_leaf.first_commitment x.pair_leaf.second_commitment (occ x)) =
    digest24OfArray (Path.leaf x.pair_leaf)
  localSteps : ∀ j : Usize, j.val < 20 →
    let cur := walk x.membership_siblings.val (localBit x.membership_index) j.val 0#usize (Path.leaf x.pair_leaf)
    let sib := Path.get x.membership_siblings.val j.val
    let b := localBit x.membership_index j
    let p := orient cur sib b
    PathRow u (1 + j.val) b cur p.1 p.2 ∧
    Slot u (5 + j.val) (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
    digestOfState24 (nodeOut p.1 p.2) =
      digest24OfArray (walk x.membership_siblings.val (localBit x.membership_index) (j.val + 1) 0#usize (Path.leaf x.pair_leaf))
  upperSteps : ∀ j : Usize, j.val < 3 →
    let lr := walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf)
    let cur := walk x.super_root_siblings.val (upperBit x.input_lane) j.val 0#usize lr
    let sib := Path.get x.super_root_siblings.val j.val
    let b := upperBit x.input_lane j
    let p := orient cur sib b
    PathRow u (21 + j.val) b cur p.1 p.2 ∧
    Slot u (54 + j.val) (nodeInit p.2) (leftRate p.1) (nodeOut p.1 p.2) ∧
    digestOfState24 (nodeOut p.1 p.2) =
      digest24OfArray (walk x.super_root_siblings.val (upperBit x.input_lane) (j.val + 1) 0#usize lr)
  upperRoot : walk x.super_root_siblings.val (upperBit x.input_lane) 3 0#usize
    (walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf)) = anchor
  b25 : let nfI := x.nullifier_key.val ++ x.salt.val
    Slot u 25 (ClientProof.initial 0x41530002 20) (fun j => wordAt nfI j)
      (Perm.permute24 (absorb (ClientProof.initial 0x41530002 20) nfI 0 14))
  b26 : let nfI := x.nullifier_key.val ++ x.salt.val
    Slot u 26 (Perm.permute24 (absorb (ClientProof.initial 0x41530002 20) nfI 0 14))
      (fun j => if j < 6 then wordAt nfI (14 + j) else 0)
      (nf x.nullifier_key x.salt)
  b26Out : digestOfState24 (nf x.nullifier_key x.salt) = digest24OfArray nullifier

theorem CommonRecord.preserved {owner : Words} {x : Input} {a : U32} {anchor nullifier : Words} {t u : CTrace}
    {S : Nat → Prop} (r : CommonRecord owner x a anchor nullifier t)
    (ztu : ZeroTails u) (pb : PreservedBlocks t u S)
    (out : ∀ b, (b < 27 ∨ 54 ≤ b ∧ b < 57) → ¬S b)
    (pp : PathPreserved t u (fun _ => False)) : CommonRecord owner x a anchor nullifier u where
  zt := ztu
  ownerEq := r.ownerEq
  b0 := r.b0.preserved (by decide) pb (out 0 (by omega))
  b1 := r.b1.preserved (by decide) pb (out 1 (by omega))
  b2 := r.b2.preserved (by decide) pb (out 2 (by omega))
  b2Out := r.b2Out
  b3 := r.b3.preserved (by decide) pb (out 3 (by omega))
  p0 := r.p0.preserved (by decide) pp id
  b4 := r.b4.preserved (by decide) pb (out 4 (by omega))
  b4Out := r.b4Out
  localSteps j hj :=
    let st := r.localSteps j hj
    ⟨st.1.preserved (by omega) pp id, st.2.1.preserved (by omega) pb (out (5 + j.val) (by omega)), st.2.2⟩
  upperSteps j hj :=
    let st := r.upperSteps j hj
    ⟨st.1.preserved (by omega) pp id, st.2.1.preserved (by omega) pb (out (54 + j.val) (by omega)), st.2.2⟩
  upperRoot := r.upperRoot
  b25 := r.b25.preserved (by decide) pb (out 25 (by omega))
  b26 := r.b26.preserved (by decide) pb (out 26 (by omega))
  b26Out := r.b26Out

theorem writeNoteSlots (t : CTrace) (k : Usize) (o b : Words) (v a : U32)
    (g : Good t) (room : k.val + 1 < 57) (co : DigestCanonical o) (cb : DigestCanonical b)
    (cv : v.val < P24) (ca : a.val < P24) :
    let xs := o.val ++ b.val ++ [v, a]
    let mid := Perm.permute24 (absorb (ClientProof.initial 0x41530003 22) xs 0 14)
    ∃ inp d u, note_input_24 o b v a = .ok inp ∧
      write_sponge_24 t k aspis_statement.spend.DOMAIN_NOTE inp.to_slice = .ok (d,u) ∧
      Good u ∧ DigestCanonical d ∧ digest24OfArray d = note o b v a ∧
      Slot u k.val (ClientProof.initial 0x41530003 22) (fun j => wordAt xs j) mid ∧
      Slot u (k.val + 1) mid (fun j => if j < 8 then wordAt xs (14 + j) else 0) (sponge 0x41530003 xs) ∧
      PreservedBlocks t u (fun blk => blk = k.val ∨ blk = k.val + 1) ∧
      PathPreserved t u (fun _ => False) ∧ (ZeroTails t → ZeroTails u) := by
  dsimp only
  obtain ⟨x,ex,run⟩ := input22 o b
  have n : (o.val ++ b.val).length = 20 := by rw [List.length_append,o.property,b.property]; rfl
  unfold aspis_core.field.M31.ZERO at ex
  obtain ⟨y,z,hy,hz,ez⟩ := lastTwo x (o.val ++ b.val) 20#usize 21#usize v a ex
    (by rw [n]; rfl) (by rw [n]; rfl)
  have e : z.to_slice.val = o.val ++ b.val ++ [v,a] := by simp [Array.to_slice,ez]
  have clean : Clean z.to_slice.val := by
    rw [e]
    exact appendClean (appendClean (cleanOfCanonical _ co) (cleanOfCanonical _ cb))
      (by simp [Clean,cv,ca])
  have len : z.to_slice.val.length = 22 := by rw [e,List.length_append,n]; rfl
  obtain ⟨d,u,h,gu,c,f,sl1,sl2,pb,pp,zt⟩ := sponge2DigestSlot t k aspis_statement.spend.DOMAIN_NOTE z.to_slice g
    room (by unfold aspis_statement.spend.DOMAIN_NOTE; decide) clean (by omega) (by omega)
  have domEq : aspis_statement.spend.DOMAIN_NOTE.val = 0x41530003 := by
    unfold aspis_statement.spend.DOMAIN_NOTE; rfl
  rw [domEq,len,e] at sl1 sl2
  rw [domEq,e] at f
  exact ⟨z,d,u,by rw [run,hy,bind_ok,hz],h,gu,c,f,sl1,sl2,pb,pp,zt⟩

theorem commonSlots (x : Input) (a : U32) (anchor nullifier : Words)
    (h : Opening x a anchor nullifier) (t : CTrace) (g : Good t) (zt : ZeroTails t)
    (cv : x.value.val < P24) (ca : a.val < P24) (cn : DigestCanonical nullifier) :
    ∃ s u owner, build_common_24 t x a = .ok (.Ok (anchor,nullifier,chosen x,s),u) ∧
      Good u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt ∧
      CommonRecord owner x a anchor nullifier u := by
  -- Block 0: owner key
  have ek : x.nullifier_key.to_slice.val = x.nullifier_key.val := by simp [Array.to_slice]
  have lk : x.nullifier_key.to_slice.val.length = 10 := by rw [ek,x.nullifier_key.property]; rfl
  obtain ⟨o,t1,ho,g1,co,eo,sl0,aw0⟩ := sponge1Slot t 0#usize aspis_statement.spend.DOMAIN_OWNER_KEY
    x.nullifier_key.to_slice g (by decide) (by unfold aspis_statement.spend.DOMAIN_OWNER_KEY; decide)
    (by rw [ek]; exact cleanOfCanonical _ h.key) (by omega) (by omega)
  have dom0 : aspis_statement.spend.DOMAIN_OWNER_KEY.val = 0x41530001 := by
    unfold aspis_statement.spend.DOMAIN_OWNER_KEY; rfl
  rw [dom0,lk,ek] at sl0
  rw [dom0,ek] at eo
  have zt1 := zt.away aw0
  -- Blocks 1, 2: input note commitment
  obtain ⟨inp,d1,t2,hi,hd1,g2,cd1,ed1,sl1,sl2,pb12,pp12,zt12⟩ := writeNoteSlots t1 1#usize o x.salt x.value a g1
    (by decide) co h.salt cv ca
  have cc : DigestCanonical (Construction.chosen x) := by unfold Construction.chosen; split; exact h.second; exact h.first
  have eqChosen : d1 = Construction.chosen x := sameWords cd1 cc (ed1.trans (h.commitment o co eo))
  have ed1' : digestOfState24 (sponge 0x41530003 (o.val ++ x.salt.val ++ [x.value, a])) =
      digest24OfArray (Construction.chosen x) := (h.commitment o co eo)
  rw [eqChosen] at hd1
  have zt2 := zt12 zt1
  -- Block 3: padding
  obtain ⟨_,t3,hz,g3,sl3,aw3⟩ := paddingSlot t2 3#usize g2 (by decide)
  have zt3 := zt2.away aw3
  -- Path row 0 & Block 4: pair leaf
  have smallSlot : (slot x).val < P24 := by unfold slot; cases x.selected_second <;> with_unfolding_all decide
  obtain ⟨t4,hp0,g4,pr0,pl0,pp0⟩ := pathAuxSlot t3 0#usize (slot x) (Construction.chosen x)
    x.pair_leaf.first_commitment x.pair_leaf.second_commitment g3 (by decide) smallSlot
    (cleanOfCanonical _ cc) (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  have zt4 := zt3.low pl0
  obtain ⟨d4,t5,h4,g5,cd4,ed4,eout4,sl4,aw4⟩ := pairLeafSlot t4 4#usize x.pair_leaf.first_commitment
    x.pair_leaf.second_commitment (occ x) g4 (by decide)
    (cleanOfCanonical _ h.first) (cleanOfCanonical _ h.second)
  obtain ⟨_,cl4,el4⟩ := (Path.leafHash x.pair_leaf).choose_spec
  have eqLeaf : d4 = Path.leaf x.pair_leaf := sameWords cd4 cl4 (ed4.trans el4.symm)
  rw [eqLeaf] at h4
  have eout4' : digestOfState24 (pairOut x.pair_leaf.first_commitment x.pair_leaf.second_commitment (occ x)) =
      digest24OfArray (Path.leaf x.pair_leaf) := eout4.trans el4.symm
  have zt5 := zt4.away aw4
  -- Blocks 5..24 & Path rows 1..20: localWalk
  obtain ⟨t6,hloc,g6,c6,locSteps,pbLoc,ppLoc,ztLoc⟩ := localWalkSlots x.membership_siblings x.membership_index
    h.siblings 20 0#usize t5 (Path.leaf x.pair_leaf) rfl g5 cl4
  have zt6 := ztLoc zt5
  -- Blocks 54..56 & Path rows 21..23: upperWalk
  obtain ⟨t7,hupp,g7,_,uppSteps,pbUpp,ppUpp,ztUpp⟩ := upperWalkSlots x.super_root_siblings x.input_lane
    h.upper 3 0#usize t6 _ rfl g6 c6
  have zt7 := ztUpp zt6
  -- Blocks 25, 26: nullifier sponge
  obtain ⟨w,ew,hw⟩ := input20 x.nullifier_key x.salt
  have enf : w.to_slice.val = x.nullifier_key.val ++ x.salt.val := by simp [Array.to_slice,ew]
  have lnf : w.to_slice.val.length = 20 := by rw [enf,List.length_append,x.nullifier_key.property,x.salt.property]; rfl
  obtain ⟨s,u,hs,gu,cs,es,sl25,sl26,pb25,pp25,zt25⟩ := sponge2StateSlot t7 25#usize
    aspis_statement.spend.DOMAIN_NULLIFIER w.to_slice g7 (by decide)
    (by unfold aspis_statement.spend.DOMAIN_NULLIFIER; decide)
    (by rw [enf]; exact appendClean (cleanOfCanonical _ h.key) (cleanOfCanonical _ h.salt))
    (by omega) (by omega)
  have domNf : aspis_statement.spend.DOMAIN_NULLIFIER.val = 0x41530002 := by
    unfold aspis_statement.spend.DOMAIN_NULLIFIER; rfl
  rw [domNf,lnf,enf] at sl25 sl26
  rw [domNf,enf] at es
  have ztu := zt25 zt7
  obtain ⟨n,hn,en,c⟩ := firstTen_spec s
  have esNf : state24OfArray s = nf x.nullifier_key x.salt := es
  rw [esNf] at en
  have nn := sameWords (c cs) cn (en.trans h.serial)
  have fin : finishInput t7 x anchor (Construction.chosen x) = .ok (.Ok (anchor,nullifier,Construction.chosen x,s),u) := by
    simp only [finishInput,hw,hs,hn,nn,bind_ok,uncurry]
  -- Match build_common_24 exactly as in ClientCommon.common
  have ord : ordered_24 (Construction.chosen x) (other x) (slot x) =
      .ok (x.pair_leaf.first_commitment,x.pair_leaf.second_commitment) := by
    rw [Construction.ordered]; unfold orient Construction.chosen other slot; cases x.selected_second <;> with_unfolding_all rfl
  have hupp' : build_common_24_loop1 ⟨0#usize,3#usize⟩ t6 x.input_lane x.super_root_siblings
      (walk x.membership_siblings.val (localBit x.membership_index) 20 0#usize (Path.leaf x.pair_leaf)) =
      .ok (t7,anchor) := by
    rw [← root.eq_def x,h.membership] at hupp; exact hupp
  have hCommon : build_common_24 t x a = .ok (.Ok (anchor,nullifier,Construction.chosen x,s),u) := by
    have leafEq : x.pair_leaf.leaf_digest = .ok (Path.leaf x.pair_leaf) := (Path.leafHash _).choose_spec.1
    have sel : (if x.selected_second then Result.ok x.pair_leaf.second_commitment
        else Result.ok x.pair_leaf.first_commitment) = .ok (Construction.chosen x) := by unfold Construction.chosen; split <;> rfl
    have oth : (if x.selected_second then Result.ok x.pair_leaf.first_commitment
        else Result.ok x.pair_leaf.second_commitment) = .ok (other x) := by unfold other; split <;> rfl
    unfold zeroState zeroRate at hz
    unfold slot at ord hp0
    unfold occ at h4
    simp only [finishInput,nfWords,firstTen,Std.bind_assoc,bind_ok,uncurry,lift,aspis_core.field.M31.ZERO] at fin
    simp only [build_common_24,lift,bind_ok,ho,hi,hd1,hz,uncurry,copy2,copy3,copy4,copy5,copy6,copy7,
      sel,oth,equal,ord,hp0,leafEq,unequal,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      Bool.false_eq_true,ite_false]
    have one := h.occupied
    rcases h.bit with e|e
    · have off : x.selected_second = false := by
        by_contra! bad
        have f := one (by simpa using bad)
        rw [e] at f; exact absurd f (by decide)
      simp only [e,ne_eq,not_true_eq_false,decide_false] at h4
      simp only [off,e,aspis_core.field.M31.ZERO,ne_eq,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false,h4,bind_ok,uncurry,equal,hloc,hupp']
      exact fin
    · have diff : (1#u32) ≠ 0#u32 := by decide
      simp only [e,ne_eq,diff,not_false_eq_true,decide_true] at h4
      simp only [e,aspis_core.field.M31.ZERO,aspis_core.field.M31.ONE,diff,ne_eq,not_false_eq_true,
        not_true_eq_false,decide_true,decide_false,Bool.false_eq_true,ite_false,h4,bind_ok,
        uncurry,equal,hloc,hupp',ite_self]
      exact fin
  -- Normalize concrete Usize values in preservation predicates
  change PreservedBlocks t1 t2 (fun b => b = 1 ∨ b = 2) at pb12
  change Away t2 t3 (16 * 3) at aw3
  change Away t4 t5 (16 * 4) at aw4
  change PreservedBlocks t5 t6 (fun blk => 5 + 0 ≤ blk ∧ blk < 25) at pbLoc
  change PathPreserved t5 t6 (fun idx => 1 + 0 ≤ idx ∧ idx < 21) at ppLoc
  change PreservedBlocks t6 t7 (fun blk => 54 + 0 ≤ blk ∧ blk < 57) at pbUpp
  change PathPreserved t6 t7 (fun idx => 21 + 0 ≤ idx ∧ idx < 24) at ppUpp
  change PreservedBlocks t7 u (fun b => b = 25 ∨ b = 26) at pb25
  -- Combine preservation across steps
  have pbFrom5 : PreservedBlocks t5 u (fun blk => (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    ((pbLoc.trans pbUpp).trans pb25).mono (by intro blk h; rcases h with (h|h)|h <;> omega)
  have ppFrom5 : PathPreserved t5 u (fun idx => 1 ≤ idx ∧ idx < 24) :=
    ((ppLoc.trans ppUpp).trans pp25).mono (by intro idx h; rcases h with (h|h)|h; omega; omega; exact h.elim)
  have pbFrom3 : PreservedBlocks t3 u (fun blk => blk = 4 ∨ (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    (((PreservedBlocks.ofLow pl0).trans (PreservedBlocks.ofAway aw4)).trans pbFrom5).mono
      (by intro blk h; rcases h with (h|h)|h; exact h.elim; exact .inl h; exact .inr h)
  have pbFrom2 : PreservedBlocks t2 u (fun blk => blk = 3 ∨ blk = 4 ∨ (5 ≤ blk ∧ blk < 25) ∨ (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
    ((PreservedBlocks.ofAway aw3).trans pbFrom3).mono (by intro blk h; rcases h with h|h; exact .inl h; exact .inr h)
  have pbFrom1 : PreservedBlocks t1 u (fun blk => (1 ≤ blk ∧ blk < 27) ∨ (54 ≤ blk ∧ blk < 57)) :=
    (pb12.trans pbFrom2).mono (by intro blk h; rcases h with (h|h)|h|h|h|h|h|h <;> omega)
  refine ⟨s,u,o,hCommon,gu,cs,esNf,{
    zt := ztu
    ownerEq := eo
    b0 := sl0.preserved (by decide) pbFrom1 (by omega)
    b1 := sl1.preserved (by decide) pbFrom2 (by omega)
    b2 := sl2.preserved (by decide) pbFrom2 (by omega)
    b2Out := ed1'
    b3 := sl3.preserved (by decide) pbFrom3 (by omega)
    p0 := (pr0.away (by decide) (by decide) aw4).preserved (by decide) ppFrom5 (by omega)
    b4 := sl4.preserved (by decide) pbFrom5 (by omega)
    b4Out := eout4'
    localSteps := fun j hj => by
      have st := locSteps j (Nat.zero_le _) hj
      have pbAfterLoc : PreservedBlocks t6 u (fun blk => (54 ≤ blk ∧ blk < 57) ∨ blk = 25 ∨ blk = 26) :=
        (pbUpp.trans pb25).mono (by intro blk h; rcases h with h|h <;> omega)
      have ppAfterLoc : PathPreserved t6 u (fun idx => 21 ≤ idx ∧ idx < 24) :=
        (ppUpp.trans pp25).mono (by intro idx h; rcases h with h|h; omega; exact h.elim)
      refine ⟨st.1.preserved (by omega) ppAfterLoc (by omega),
        st.2.1.preserved (by omega) pbAfterLoc (by omega),st.2.2⟩
    upperSteps := fun j hj => by
      have st := uppSteps j (Nat.zero_le _) hj
      refine ⟨st.1.preserved (by omega) pp25 id,
        st.2.1.preserved (by omega) pb25 (by omega),st.2.2⟩
    upperRoot := h.membership
    b25 := sl25
    b26 := sl26
    b26Out := h.serial
  }⟩

#print axioms writeNoteSlots
#print axioms commonSlots
end V2.ClientProof.Round
