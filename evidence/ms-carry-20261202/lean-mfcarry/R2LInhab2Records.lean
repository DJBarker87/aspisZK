import R2LInhab2Perm
import CompilerRowWalkFrontierCell28
import CompilerRowCarryCore30

noncomputable section
namespace PTOP.R2L.Inhab2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L.Inhab
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-! ### Canonicity predicate on `(RW, RP)` and full readback of `CopyRecords.new` -/

def u32Of (n : Nat) (h : n < 2 ^ 32) : U32 :=
  UScalar.ofNatCore n (by change n < 2 ^ 32; exact h)

theorem u32Of_val (n : Nat) (h : n < 2 ^ 32) : (u32Of n h).val = n := rfl

theorem u32_sub_one (x : U32) (hx : 1 ≤ x.val) :
    (Std.U32.wrapping_sub x 1#u32).val = x.val - 1 := by
  let one : U32 := 1#u32
  have h1 : one.val = 1 := rfl
  change (x.bv - one.bv).toNat = x.val - 1
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat, h1]; exact hx),
    UScalar.bv_toNat, UScalar.bv_toNat, h1]

theorem loop_cont_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x y : α)
    (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop, h, bind_ok]

theorem loop_done_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (z : β)
    (h : body x = ok (.done z)) : loop body x = ok z := by
  rw [loop, h, bind_ok]

theorem loop_cont_pair {α β γ : Type} (f : α → β → Result (ControlFlow (α × β) γ))
    (a a' : α) (b b' : β) (h : f a b = ok (.cont (a', b'))) :
    loop (fun (x, y) => f x y) (a, b) = loop (fun (x, y) => f x y) (a', b') := by
  have h' : (fun (x, y) => f x y) (a, b) = ok (.cont (a', b')) := h
  exact loop_cont_eq _ (a, b) (a', b') h'

theorem loop_done_pair {α β γ : Type} (f : α → β → Result (ControlFlow (α × β) γ))
    (a : α) (b : β) (z : γ) (h : f a b = ok (.done z)) :
    loop (fun (x, y) => f x y) (a, b) = ok z := by
  have h' : (fun (x, y) => f x y) (a, b) = ok (.done z) := h
  exact loop_done_eq _ (a, b) z h'

def usizeOf (platform : I1.PlatformWord64) (n : Nat) (h : n < 2 ^ 64) : Usize :=
  UScalar.ofNatCore n (by simp [Usize.size, Usize.numBits, platform]; exact h)

theorem usizeOf_val (platform : I1.PlatformWord64) (n : Nat) (h : n < 2 ^ 64) :
    (usizeOf platform n h).val = n := rfl

def DigCanon (d : Array U32 8#usize) : Prop :=
  ∀ j : Nat, j < 8 → (d[j]!).val < I2.pM25

theorem digCanon_of_digestTail (d : Digest) (h : Compile.DigestTail d 0) : DigCanon d := by
  intro j hj
  rw [pM25_eq_P_val]
  exact (UScalar.lt_equiv _ _).mp (h j (Nat.zero_le _) (by change j < 8; exact hj))

theorem digestTail_of_digCanon (d : Array U32 8#usize) (h : DigCanon d) :
    Compile.DigestTail d 0 :=
  digest_tail_of_lt_pM25 d h

theorem digCanon_repeat0 : DigCanon (Array.repeat 8#usize 0#u32) := by
  intro j hj
  rw [array_repeat_get 8#usize 0#u32 j (by change j < 8; exact hj)]
  decide

theorem digCanon_zero8 : DigCanon ZERO8 := by
  unfold ZERO8
  exact digCanon_repeat0

structure RWCanon (w : RW) (p : RP) : Prop where
  input_value : w.input_value.val < I2.pM25
  output_value : w.output_value.val < I2.pM25
  change_value : w.change_value.val < I2.pM25
  asset : p.asset.val < I2.pM25
  sk : DigCanon w.sk
  salt : DigCanon w.salt
  pair_first : DigCanon w.pair_first
  pair_second : DigCanon w.pair_second
  recipient_owner : DigCanon w.recipient_owner
  recipient_salt : DigCanon w.recipient_salt
  change_owner : DigCanon w.change_owner
  change_salt : DigCanon w.change_salt
  sibs : ∀ l : Nat, l < 24 → DigCanon (w.sibs[l]!)
  frontier : ∀ l : Nat, l < 20 → DigCanon (p.frontier[l]!)
  empty : ∀ l : Nat, l < 20 → DigCanon (p.empty[l]!)

structure CopyRecordsSpec
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31)
    (records : CopyRecords) (empty : Array Digest 21#usize) : Prop where
  canon : RWCanon records.w records.p
  sk_eq : records.w.sk = input.pair.nullifier_key
  salt_eq : records.w.salt = input.pair.salt
  in_val_eq : records.w.input_value = input.pair.value
  out_val_eq : records.w.output_value = out_value
  chg_val_eq : records.w.change_value = change.value
  asset_eq : records.p.asset = asset
  transfer_eq : records.p.transfer = recipient.isSome
  bit0_eq : records.w.bits[0]! = core.convert.num.FromU32Bool.from input.pair.selected_second
  sib0_eq : records.w.sibs[0]! =
    if input.pair.selected_second then input.pair.pair_leaf.first_commitment
    else input.pair.pair_leaf.second_commitment
  bits_lane : ∀ l : Nat, (hl : l < 20) →
    records.w.bits[l + 1]! =
      (Std.U32.wrapping_shr input.pair.membership.index (u32Of l (by omega)) &&& 1#u32)
  sibs_lane : ∀ l : Nat, l < 20 →
    records.w.sibs[l + 1]! = input.pair.membership.siblings[l]!
  next_idx_eq : records.p.next_pair_index = snapshot.next_pair_index
  frontier_eq : ∀ l : Nat, l < 20 → records.p.frontier[l]! = snapshot.frontier[l]!
  empty_eq : ∀ l : Nat, l < 20 → records.p.empty[l]! = empty[l]!

private theorem records_loop_spec (platform : I1.PlatformWord64)
    (a : Array Digest 3#usize) (a1 : Array Bool 3#usize) (b : Bool)
    (m : payment_relation.PoolV1MembershipWitnessV1) (other : Digest)
    (hother : DigCanon other)
    (hm_sibs : Compile.DigestsTail m.siblings 0)
    (ha_sibs : Compile.DigestsTail a 0) :
    ∃ bits1 sibs1,
      records_loop { start := 0#u32, «end» := 24#u32 } a a1 b m other
        (Array.repeat 24#usize 0#u32) (Array.repeat 24#usize (Array.repeat 8#usize 0#u32)) =
        ok (bits1, sibs1) ∧
      bits1[0]! = core.convert.num.FromU32Bool.from b ∧
      sibs1[0]! = other ∧
      (∀ l : Nat, (hl : l < 20) →
        bits1[l + 1]! = (Std.U32.wrapping_shr m.index (u32Of l (by omega)) &&& 1#u32) ∧
        sibs1[l + 1]! = m.siblings[l]!) ∧
      (∀ l : Nat, l < 24 → DigCanon (sibs1[l]!)) := by
  have h3 : (3#usize).val = 3 := rfl
  have h20 : (20#usize).val = 20 := rfl
  have h24u : (24#usize).val = 24 := rfl
  have h24 : (24#u32).val = 24 := rfl
  let Inv : (core.ops.range.Range U32) × payment_relation.PoolV1MembershipWitnessV1 ×
      (Array U32 24#usize) × (Array (Array U32 8#usize) 24#usize) → Prop :=
    fun st =>
      st.1.«end» = 24#u32 ∧ st.1.start.val ≤ 24 ∧ st.2.1 = m ∧
      (0 < st.1.start.val →
        st.2.2.1[0]! = core.convert.num.FromU32Bool.from b ∧ st.2.2.2[0]! = other) ∧
      (∀ l : Nat, (hl : l < 20) → l + 1 < st.1.start.val →
        st.2.2.1[l + 1]! = (Std.U32.wrapping_shr m.index (u32Of l (by omega)) &&& 1#u32) ∧
        st.2.2.2[l + 1]! = m.siblings[l]!) ∧
      (∀ l : Nat, l < 24 → DigCanon (st.2.2.2[l]!))
  unfold records_loop
  obtain ⟨⟨bits1, sibs1⟩, hres, hpost⟩ := I2.loop_ok_inv30
    (fun st : (core.ops.range.Range U32) × payment_relation.PoolV1MembershipWitnessV1 ×
        (Array U32 24#usize) × (Array (Array U32 8#usize) 24#usize) =>
      records_loop.body a a1 b other st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun st => 24 - st.1.start.val)
    Inv
    (fun res =>
      res.1[0]! = core.convert.num.FromU32Bool.from b ∧
      res.2[0]! = other ∧
      (∀ l : Nat, (hl : l < 20) →
        res.1[l + 1]! = (Std.U32.wrapping_shr m.index (u32Of l (by omega)) &&& 1#u32) ∧
        res.2[l + 1]! = m.siblings[l]!) ∧
      (∀ l : Nat, l < 24 → DigCanon (res.2[l]!)))
    ({ start := 0#u32, «end» := 24#u32 }, m,
      Array.repeat 24#usize 0#u32, Array.repeat 24#usize (Array.repeat 8#usize 0#u32))
    ⟨rfl, by change 0 ≤ 24; omega, rfl,
      fun h => by change 0 < 0 at h; omega,
      fun l _ h => by change l + 1 < 0 at h; omega,
      fun l hl => by
        rw [array_repeat_get 24#usize (Array.repeat 8#usize 0#u32) l (by rw [h24u]; exact hl)]
        exact digCanon_repeat0⟩
    (by
      rintro ⟨iter, m', bs, ss⟩ ⟨hend, hle, hm', h0inv, hlinv, hcan⟩
      dsimp only at hend hle hm' h0inv hlinv hcan
      subst m'
      unfold records_loop.body
      by_cases hlt_nat : iter.start.val < 24
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h24]; exact hlt_nat
        have hmax : iter.start.val < U32.max := by scalar_tac
        have hnext : ∃ iter1 : core.ops.range.Range U32,
            core.iter.range.IteratorRange.next core.iter.range.StepU32 iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 24#u32 ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdU32.lt, core.clone.impls.CloneU32.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        have hcast : (UScalar.cast .Usize iter.start).val = iter.start.val := by
          simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
          rw [Nat.mod_eq_of_lt (by omega)]
        by_cases h0 : UScalar.cast .Usize iter.start = 0#usize
        · have hst0 : iter.start.val = 0 := by
            have := congrArg UScalar.val h0; rw [hcast] at this; exact this
          obtain ⟨bs1, hbs1⟩ := I2.upd_ex29 bs (UScalar.cast .Usize iter.start)
            (core.convert.num.FromU32Bool.from b) (by rw [h24u, hcast]; exact hlt_nat)
          obtain ⟨ss1, hss1⟩ := I2.upd_ex29 ss (UScalar.cast .Usize iter.start)
            other (by rw [h24u, hcast]; exact hlt_nat)
          have hbs1_get := array_upd_get_eq bs bs1 _ _ (by rw [h24u, hcast]; exact hlt_nat) hbs1
          have hss1_get := array_upd_get_eq ss ss1 _ _ (by rw [h24u, hcast]; exact hlt_nat) hss1
          refine ⟨.cont (iter1, m, bs1, ss1), ?_,
            ⟨hend1, by dsimp only; omega, rfl,
              fun _ => ⟨by simpa [hcast, hst0] using hbs1_get 0 (by rw [h24u]; omega),
                        by simpa [hcast, hst0] using hss1_get 0 (by rw [h24u]; omega)⟩,
              fun l _ h => by dsimp only at h; omega,
              fun l hl => by
                rw [hss1_get l (by rw [h24u]; exact hl)]
                split
                · exact hother
                · exact hcan l hl⟩,
            by dsimp only; omega⟩
          rw [h0] at hbs1 hss1
          rw [hnext_eq, bind_ok]
          simp [lift, h0, hbs1, raw_ok, hss1]
        · have hl_pos : 1 ≤ iter.start.val := by
            have hne0 : iter.start.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq (by rw [hcast]; exact hz))
            omega
          by_cases hle20 : UScalar.cast .Usize iter.start ≤ 20#usize
          · have hl_le20 : iter.start.val ≤ 20 := by
              have := (UScalar.le_equiv _ _).mp hle20; rw [hcast, h20] at this; exact this
            have hsub1 : (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 1#usize).val =
                iter.start.val - 1 := by
              rw [usize_sub_lit2 _ 1#usize 1 rfl (by rw [hcast]; omega), hcast]
            have hsub1_u32 : Std.U32.wrapping_sub iter.start 1#u32 = u32Of (iter.start.val - 1) (by omega) :=
              UScalar.eq_of_val_eq (u32_sub_one iter.start hl_pos)
            let bitv : U32 := Std.U32.wrapping_shr m.index (Std.U32.wrapping_sub iter.start 1#u32) &&& 1#u32
            let sibv : Digest := m.siblings[(Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 1#usize).val]!
            obtain ⟨bs1, hbs1⟩ := I2.upd_ex29 bs (UScalar.cast .Usize iter.start) bitv
              (by rw [h24u, hcast]; exact hlt_nat)
            obtain ⟨ss1, hss1⟩ := I2.upd_ex29 ss (UScalar.cast .Usize iter.start) sibv
              (by rw [h24u, hcast]; exact hlt_nat)
            have hbs1_get := array_upd_get_eq bs bs1 _ _ (by rw [h24u, hcast]; exact hlt_nat) hbs1
            have hss1_get := array_upd_get_eq ss ss1 _ _ (by rw [h24u, hcast]; exact hlt_nat) hss1
            have hsibv_can : DigCanon sibv := by
              dsimp only [sibv]; rw [hsub1]
              exact digCanon_of_digestTail _ (hm_sibs (iter.start.val - 1) (Nat.zero_le _) (by rw [h20]; omega))
            refine ⟨.cont (iter1, m, bs1, ss1), ?_,
              ⟨hend1, by dsimp only; omega, rfl,
                fun _ => by
                  obtain ⟨hb0, hs0⟩ := h0inv (by omega)
                  exact ⟨by rw [hbs1_get 0 (by rw [h24u]; omega), if_neg (by rw [hcast]; omega)]; exact hb0,
                         by rw [hss1_get 0 (by rw [h24u]; omega), if_neg (by rw [hcast]; omega)]; exact hs0⟩,
                fun l hl hlt1 => by
                  dsimp only at hlt1
                  by_cases hleq : l + 1 = iter.start.val
                  · have hle_eq : iter.start.val - 1 = l := by omega
                    refine ⟨?_, ?_⟩
                    · rw [hbs1_get (l + 1) (by rw [h24u]; omega), if_pos (by rw [hcast]; exact hleq)]
                      dsimp only [bitv]; rw [hsub1_u32]
                      have hu : u32Of (iter.start.val - 1) (by omega) = u32Of l (by omega) :=
                        UScalar.eq_of_val_eq hle_eq
                      rw [hu]
                    · rw [hss1_get (l + 1) (by rw [h24u]; omega), if_pos (by rw [hcast]; exact hleq)]
                      dsimp only [sibv]; rw [hsub1, hle_eq]
                  · obtain ⟨hbl, hsl⟩ := hlinv l hl (by omega)
                    exact ⟨by rw [hbs1_get (l + 1) (by rw [h24u]; omega), if_neg (by rw [hcast]; exact hleq)]; exact hbl,
                           by rw [hss1_get (l + 1) (by rw [h24u]; omega), if_neg (by rw [hcast]; exact hleq)]; exact hsl⟩,
                fun l hl => by
                  rw [hss1_get l (by rw [h24u]; exact hl)]
                  split
                  · exact hsibv_can
                  · exact hcan l hl⟩,
              by dsimp only; omega⟩
            have hidx := I2.idx_ok29 m.siblings (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 1#usize)
              (by rw [h20, hsub1]; omega)
            have hsz : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, platform]
            have hcast_mod : iter.start.val % Usize.size = iter.start.val := Nat.mod_eq_of_lt (by omega)
            rw [hnext_eq, bind_ok]
            simp only [sibv, bitv, hsub1, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hbs1 hss1
            simp only [hsub1, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hidx
            simp [lift, h0, hle20, hl_le20, hidx, raw_ok, hbs1, hss1]
          · have hl_ge21 : 21 ≤ iter.start.val := by
              have : ¬ iter.start.val ≤ 20 := fun h => hle20 ((UScalar.le_equiv _ _).mpr (by rw [hcast, h20]; exact h))
              omega
            have hsub21 : (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize).val =
                iter.start.val - 21 := by
              rw [usize_sub_lit2 _ 21#usize 21 rfl (by rw [hcast]; omega), hcast]
            let bitv : U32 := core.convert.num.FromU32Bool.from
              (a1[(Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize).val]!)
            let sibv : Digest := a[(Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize).val]!
            obtain ⟨bs1, hbs1⟩ := I2.upd_ex29 bs (UScalar.cast .Usize iter.start) bitv
              (by rw [h24u, hcast]; exact hlt_nat)
            obtain ⟨ss1, hss1⟩ := I2.upd_ex29 ss (UScalar.cast .Usize iter.start) sibv
              (by rw [h24u, hcast]; exact hlt_nat)
            have hbs1_get := array_upd_get_eq bs bs1 _ _ (by rw [h24u, hcast]; exact hlt_nat) hbs1
            have hss1_get := array_upd_get_eq ss ss1 _ _ (by rw [h24u, hcast]; exact hlt_nat) hss1
            have hsibv_can : DigCanon sibv := by
              dsimp only [sibv]; rw [hsub21]
              exact digCanon_of_digestTail _ (ha_sibs (iter.start.val - 21) (Nat.zero_le _) (by rw [h3]; omega))
            refine ⟨.cont (iter1, m, bs1, ss1), ?_,
              ⟨hend1, by dsimp only; omega, rfl,
                fun _ => by
                  obtain ⟨hb0, hs0⟩ := h0inv (by omega)
                  exact ⟨by rw [hbs1_get 0 (by rw [h24u]; omega), if_neg (by rw [hcast]; omega)]; exact hb0,
                         by rw [hss1_get 0 (by rw [h24u]; omega), if_neg (by rw [hcast]; omega)]; exact hs0⟩,
                fun l hl _ => by
                  obtain ⟨hbl, hsl⟩ := hlinv l hl (by omega)
                  exact ⟨by rw [hbs1_get (l + 1) (by rw [h24u]; omega), if_neg (by rw [hcast]; omega)]; exact hbl,
                         by rw [hss1_get (l + 1) (by rw [h24u]; omega), if_neg (by rw [hcast]; omega)]; exact hsl⟩,
                fun l hl => by
                  rw [hss1_get l (by rw [h24u]; exact hl)]
                  split
                  · exact hsibv_can
                  · exact hcan l hl⟩,
              by dsimp only; omega⟩
            have hidx1 := I2.idx_ok29 a1 (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize)
              (by rw [h3, hsub21]; omega)
            have hidx2 := I2.idx_ok29 a (Std.Usize.wrapping_sub (UScalar.cast .Usize iter.start) 21#usize)
              (by rw [h3, hsub21]; omega)
            rw [hnext_eq, bind_ok]
            have hnotle20 : ¬ iter.start.val ≤ 20 := by omega
            simp only [bitv, sibv, hsub21, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hbs1 hss1
            change bs.update (UScalar.cast UScalarTy.Usize iter.start)
              (core.convert.num.FromU32Bool.from ((a1.val)[iter.start.val - 21]?.getD false)) = ok bs1 at hbs1
            simp only [hsub21, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hidx1 hidx2
            simp [lift, h0, hnotle20, hidx1, hidx2, raw_ok, hbs1, hss1]
      · have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h24]; omega
        have hst24 : iter.start.val = 24 := by omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdU32.lt, hnlt]
        obtain ⟨hb0, hs0⟩ := h0inv (by omega)
        refine ⟨.done (bs, ss), ?_, ⟨hb0, hs0, fun l hl => hlinv l hl (by omega), hcan⟩⟩
        rw [hnext, bind_ok]; simp)
  exact ⟨bits1, sibs1, hres, hpost⟩

/-- Full specification of `CopyRecords.new` under `WitnessCanonical` and value bounds. -/
theorem copy_records_new_spec (platform : I1.PlatformWord64)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31)
    (records : CopyRecords) (empty : Array Digest 21#usize)
    (hrec : CopyRecords.new input out_value recipient change snapshot asset = ok records)
    (hempty : pair_trace.pair_empty_roots = ok empty)
    (hempty_can : Compile.DigestsTail empty 0)
    (hcan : Compile.WitnessCanonical input recipient change snapshot asset)
    (hin_val : input.pair.value.val < I2.pM25)
    (hout_val : out_value.val < I2.pM25)
    (hchg_val : change.value.val < I2.pM25) :
    CopyRecordsSpec input out_value recipient change snapshot asset records empty := by
  rcases hcan with ⟨hnk, hsalt, hf1, hf2, _, _, ⟨hco, hcs⟩, _, hasset, hrec_can, hsibs, hsuper, hfront⟩
  have hwalk := I2.records_new_walk28 input out_value recipient change snapshot asset records hrec
  rcases hwalk with ⟨hnext_idx, hfront_eq, empty', hempty', hemp_eq⟩
  have hemp_same : empty' = empty := Result.ok_injective (hempty'.symm.trans hempty)
  subst hemp_same
  let other : Digest := if input.pair.selected_second
    then input.pair.pair_leaf.first_commitment
    else input.pair.pair_leaf.second_commitment
  have hother_can : DigCanon other := by
    dsimp only [other]
    cases input.pair.selected_second
    · exact digCanon_of_digestTail _ hf2
    · exact digCanon_of_digestTail _ hf1
  obtain ⟨bits1, sibs1, hloop, hbit0, hsib0, hlane, hsibs_can⟩ :=
    records_loop_spec platform input.super_root_siblings input.super_root_directions
      input.pair.selected_second input.pair.membership other hother_can hsibs hsuper
  have hrec_unfold := hrec
  unfold CopyRecords.new at hrec_unfold
  obtain ⟨⟨rw0, rp0⟩, hrec_pair, hrec_mk⟩ := I1.bind_returns _ _ _ hrec_unfold
  have hrec_mk_eq : records = { w := rw0, p := rp0 } := (Result.ok_injective hrec_mk).symm
  have hro : ∃ ro, core.option.Option.map
      pair_forest_copy_builder.records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328
      recipient () = ok ro ∧
      DigCanon (core.option.Option.unwrap_or ro ZERO8) := by
    cases recipient with
    | none =>
      refine ⟨none, rfl, ?_⟩
      simpa [core.option.Option.unwrap_or] using digCanon_zero8
    | some r =>
      refine ⟨some r.owner_key, ?_, ?_⟩
      · simp [core.option.Option.map,
          pair_forest_copy_builder.records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
          pair_forest_copy_builder.records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once,
          raw_ok]
      · simpa [core.option.Option.unwrap_or] using digCanon_of_digestTail _ hrec_can.1
  have hrs : ∃ rs, core.option.Option.map
      pair_forest_copy_builder.records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328
      recipient () = ok rs ∧
      DigCanon (core.option.Option.unwrap_or rs ZERO8) := by
    cases recipient with
    | none =>
      refine ⟨none, rfl, ?_⟩
      simpa [core.option.Option.unwrap_or] using digCanon_zero8
    | some r =>
      refine ⟨some r.salt, ?_, ?_⟩
      · simp [core.option.Option.map,
          pair_forest_copy_builder.records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
          pair_forest_copy_builder.records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once,
          raw_ok]
      · simpa [core.option.Option.unwrap_or] using digCanon_of_digestTail _ hrec_can.2
  obtain ⟨ro, hro_eq, hro_can⟩ := hro
  obtain ⟨rs, hrs_eq, hrs_can⟩ := hrs
  have hother_eq : (if input.pair.selected_second then ok input.pair.pair_leaf.first_commitment
      else ok input.pair.pair_leaf.second_commitment) = ok other := by
    dsimp only [other]; cases input.pair.selected_second <;> rfl
  unfold pair_forest_copy_builder.records at hrec_pair
  simp [hother_eq, hloop, hempty, raw_ok, hro_eq, hrs_eq, lift] at hrec_pair
  obtain ⟨a9, ha9, hrec_pair⟩ := I1.bind_returns _ _ _ hrec_pair
  obtain ⟨a10, ha10, hrec_pair⟩ := I1.bind_returns _ _ _ hrec_pair
  have hpair_eq := Result.ok_injective hrec_pair
  have hrw_eq : rw0 = {
      input_value := input.pair.value,
      output_value := out_value,
      change_value := change.value,
      sk := input.pair.nullifier_key,
      salt := input.pair.salt,
      bits := bits1,
      sibs := sibs1,
      pair_first := input.pair.pair_leaf.first_commitment,
      pair_occupied := input.pair.pair_leaf.second_occupied,
      pair_second := input.pair.pair_leaf.second_commitment,
      pair_inverse := input.pair.pair_leaf.second_occupancy_inverse,
      recipient_owner := core.option.Option.unwrap_or ro ZERO8,
      recipient_salt := core.option.Option.unwrap_or rs ZERO8,
      change_owner := change.owner_key,
      change_salt := change.salt } := (congrArg Prod.fst hpair_eq).symm
  have hrp_eq : rp0 = {
      transfer := core.option.Option.is_some recipient,
      asset := asset,
      next_pair_index := snapshot.next_pair_index,
      frontier := a9,
      empty := a10 } := (congrArg Prod.snd hpair_eq).symm
  have hrec_val : records = {
    w := {
      input_value := input.pair.value,
      output_value := out_value,
      change_value := change.value,
      sk := input.pair.nullifier_key,
      salt := input.pair.salt,
      bits := bits1,
      sibs := sibs1,
      pair_first := input.pair.pair_leaf.first_commitment,
      pair_occupied := input.pair.pair_leaf.second_occupied,
      pair_second := input.pair.pair_leaf.second_commitment,
      pair_inverse := input.pair.pair_leaf.second_occupancy_inverse,
      recipient_owner := core.option.Option.unwrap_or ro ZERO8,
      recipient_salt := core.option.Option.unwrap_or rs ZERO8,
      change_owner := change.owner_key,
      change_salt := change.salt },
    p := {
      transfer := core.option.Option.is_some recipient,
      asset := asset,
      next_pair_index := snapshot.next_pair_index,
      frontier := a9,
      empty := a10 } } := by rw [hrec_mk_eq, hrw_eq, hrp_eq]
  have hfront_can : ∀ l < 20, DigCanon (records.p.frontier[l]!) := by
    intro l hl; rw [hfront_eq l hl]
    exact digCanon_of_digestTail _ (hfront l (Nat.zero_le _) (by change l < 20; exact hl))
  have hemp_can : ∀ l < 20, DigCanon (records.p.empty[l]!) := by
    intro l hl; rw [hemp_eq l hl]
    exact digCanon_of_digestTail _ (hempty_can l (Nat.zero_le _) (by change l < 21; omega))
  have hasset_lt : asset.val < I2.pM25 := by
    rw [pM25_eq_P_val]; exact (UScalar.lt_equiv _ _).mp hasset
  refine {
    canon := {
      input_value := by rw [hrec_val]; exact hin_val,
      output_value := by rw [hrec_val]; exact hout_val,
      change_value := by rw [hrec_val]; exact hchg_val,
      asset := by rw [hrec_val]; exact hasset_lt,
      sk := by rw [hrec_val]; exact digCanon_of_digestTail _ hnk,
      salt := by rw [hrec_val]; exact digCanon_of_digestTail _ hsalt,
      pair_first := by rw [hrec_val]; exact digCanon_of_digestTail _ hf1,
      pair_second := by rw [hrec_val]; exact digCanon_of_digestTail _ hf2,
      recipient_owner := by rw [hrec_val]; exact hro_can,
      recipient_salt := by rw [hrec_val]; exact hrs_can,
      change_owner := by rw [hrec_val]; exact digCanon_of_digestTail _ hco,
      change_salt := by rw [hrec_val]; exact digCanon_of_digestTail _ hcs,
      sibs := by rw [hrec_val]; exact hsibs_can,
      frontier := hfront_can,
      empty := hemp_can },
    sk_eq := by rw [hrec_val],
    salt_eq := by rw [hrec_val],
    in_val_eq := by rw [hrec_val],
    out_val_eq := by rw [hrec_val],
    chg_val_eq := by rw [hrec_val],
    asset_eq := by rw [hrec_val],
    transfer_eq := by rw [hrec_val]; cases recipient <;> rfl,
    bit0_eq := by rw [hrec_val]; exact hbit0,
    sib0_eq := by rw [hrec_val]; exact hsib0,
    bits_lane := fun l hl => by rw [hrec_val]; exact (hlane l hl).1,
    sibs_lane := fun l hl => by rw [hrec_val]; exact (hlane l hl).2,
    next_idx_eq := hnext_idx,
    frontier_eq := hfront_eq,
    empty_eq := hemp_eq }

/-! ### Totality + canonicity of `schunk`, `sponge_pre`, `note_digest_r`, `tree_cur_r`, `app_cur_r`, and all `CopyRecords.*` digests -/

theorem sclen_ok (h : Usize) : ∃ n, sclen h = ok n := by
  unfold sclen
  by_cases h3 : h = 3#usize
  · exact ⟨_, by rw [if_pos h3]⟩
  by_cases h29 : h = 29#usize
  · exact ⟨_, by rw [if_neg h3, if_pos h29]⟩
  by_cases h32 : h = 32#usize
  · exact ⟨_, by rw [if_neg h3, if_neg h29, if_pos h32]⟩
  exact ⟨_, by rw [if_neg h3, if_neg h29, if_neg h32]⟩

theorem schunk_ok (platform : I1.PlatformWord64) (w : RW) (p : RP)
    (hcan : RWCanon w p) (h : Usize) :
    ∃ c, schunk w p h = ok c ∧ DigCanon c := by
  unfold schunk
  by_cases h0 : h = 0#usize; · exact ⟨w.sk, by rw [if_pos h0], hcan.sk⟩
  rw [if_neg h0]
  by_cases h25 : h = 25#usize; · exact ⟨w.sk, by rw [if_pos h25], hcan.sk⟩
  rw [if_neg h25]
  by_cases h1 : h = 1#usize; · rw [if_pos h1]; exact owner_d_ok platform w hcan.sk
  rw [if_neg h1]
  by_cases h2 : h = 2#usize; · rw [if_pos h2]; exact note_c2r_ok w.input_value p.asset w.salt hcan.input_value hcan.asset hcan.salt
  rw [if_neg h2]
  by_cases h3 : h = 3#usize; · rw [if_pos h3]; exact note_c3r_ok w.salt hcan.salt
  rw [if_neg h3]
  by_cases h26 : h = 26#usize; · exact ⟨w.salt, by rw [if_pos h26], hcan.salt⟩
  rw [if_neg h26]
  by_cases h27 : h = 27#usize; · exact ⟨w.recipient_owner, by rw [if_pos h27], hcan.recipient_owner⟩
  rw [if_neg h27]
  by_cases h28 : h = 28#usize; · rw [if_pos h28]; exact note_c2r_ok w.output_value p.asset w.recipient_salt hcan.output_value hcan.asset hcan.recipient_salt
  rw [if_neg h28]
  by_cases h29 : h = 29#usize; · rw [if_pos h29]; exact note_c3r_ok w.recipient_salt hcan.recipient_salt
  rw [if_neg h29]
  by_cases h30 : h = 30#usize; · exact ⟨w.change_owner, by rw [if_pos h30], hcan.change_owner⟩
  rw [if_neg h30]
  by_cases h31 : h = 31#usize; · rw [if_pos h31]; exact note_c2r_ok w.change_value p.asset w.change_salt hcan.change_value hcan.asset hcan.change_salt
  rw [if_neg h31]
  by_cases h32 : h = 32#usize; · rw [if_pos h32]; exact note_c3r_ok w.change_salt hcan.change_salt
  rw [if_neg h32]
  exact ⟨ZERO8, rfl, digCanon_zero8⟩

private theorem sponge_pre_step1 (platform : I1.PlatformWord64) (w : RW) (p : RP)
    (hcan : RWCanon w p) (init : Result (Array U32 16#usize))
    (hinit : ∃ pre, init = ok pre ∧ ∀ j < 16, (pre[j]!).val < I2.pM25)
    (h1 : Usize) :
    ∃ s, (do let a ← init; let a1 ← schunk w p h1; let i ← sclen h1; sponge_step a a1 i) = ok s ∧
      ∀ j < 16, (s[j]!).val < I2.pM25 := by
  obtain ⟨a, ha, _⟩ := hinit
  obtain ⟨a1, ha1, hcan1⟩ := schunk_ok platform w p hcan h1
  obtain ⟨i, hi⟩ := sclen_ok h1
  obtain ⟨s, hs, hcs⟩ := sponge_step_ok platform a a1 i hcan1
  exact ⟨s, by rw [ha, bind_ok, ha1, bind_ok, hi, bind_ok, hs], hcs⟩

private theorem sponge_pre_step2 (platform : I1.PlatformWord64) (w : RW) (p : RP)
    (hcan : RWCanon w p) (init : Result (Array U32 16#usize))
    (hinit : ∃ pre, init = ok pre ∧ ∀ j < 16, (pre[j]!).val < I2.pM25)
    (h1 h2 : Usize) :
    ∃ s, (do let a ← init; let a1 ← schunk w p h1; let i ← sclen h1;
             let a2 ← sponge_step a a1 i; let a3 ← schunk w p h2; let i1 ← sclen h2;
             sponge_step a2 a3 i1) = ok s ∧
      ∀ j < 16, (s[j]!).val < I2.pM25 := by
  obtain ⟨a, ha, _⟩ := hinit
  obtain ⟨a1, ha1, hcan1⟩ := schunk_ok platform w p hcan h1
  obtain ⟨i, hi⟩ := sclen_ok h1
  obtain ⟨a2, ha2, _⟩ := sponge_step_ok platform a a1 i hcan1
  obtain ⟨a3, ha3, hcan3⟩ := schunk_ok platform w p hcan h2
  obtain ⟨i1, hi1⟩ := sclen_ok h2
  obtain ⟨s, hs, hcs⟩ := sponge_step_ok platform a2 a3 i1 hcan3
  exact ⟨s, by rw [ha, bind_ok, ha1, bind_ok, hi, bind_ok, ha2, bind_ok, ha3, bind_ok, hi1, bind_ok, hs], hcs⟩

theorem sponge_pre_ok (platform : I1.PlatformWord64) (w : RW) (p : RP)
    (hcan : RWCanon w p) (h : Usize) :
    ∃ pre, sponge_pre w p h = ok pre ∧ ∀ j < 16, (pre[j]!).val < I2.pM25 := by
  unfold sponge_pre
  generalize h.val = k
  by_cases h0 : k = 0; · subst h0; exact init_owner_ok
  by_cases h1 : k = 1; · subst h1; exact init_note_ok
  by_cases h2 : k = 2; · subst h2; exact sponge_pre_step1 platform w p hcan init_note init_note_ok 1#usize
  by_cases h3 : k = 3; · subst h3; exact sponge_pre_step2 platform w p hcan init_note init_note_ok 1#usize 2#usize
  by_cases h25 : k = 25; · subst h25; exact init_nul_ok
  by_cases h26 : k = 26; · subst h26; exact sponge_pre_step1 platform w p hcan init_nul init_nul_ok 25#usize
  by_cases h27 : k = 27; · subst h27; exact init_note_ok
  by_cases h28 : k = 28; · subst h28; exact sponge_pre_step1 platform w p hcan init_note init_note_ok 27#usize
  by_cases h29 : k = 29; · subst h29; exact sponge_pre_step2 platform w p hcan init_note init_note_ok 27#usize 28#usize
  by_cases h30 : k = 30; · subst h30; exact init_note_ok
  by_cases h31 : k = 31; · subst h31; exact sponge_pre_step1 platform w p hcan init_note init_note_ok 30#usize
  by_cases h32 : k = 32; · subst h32; exact sponge_pre_step2 platform w p hcan init_note init_note_ok 30#usize 31#usize
  refine ⟨Array.repeat 16#usize 0#u32, ?_, fun j hj => by rw [array_repeat_get 16#usize 0#u32 j hj]; decide⟩
  split <;> first | rfl | omega

theorem note_digest_r_ok (platform : I1.PlatformWord64) (w : RW) (p : RP)
    (hcan : RWCanon w p) (h3 : Usize) :
    ∃ d, note_digest_r w p h3 = ok d ∧ DigCanon d := by
  unfold note_digest_r
  obtain ⟨pre, hpre, _⟩ := sponge_pre_ok platform w p hcan h3
  obtain ⟨ch, hch, hch_can⟩ := schunk_ok platform w p hcan h3
  obtain ⟨cl, hcl⟩ := sclen_ok h3
  obtain ⟨d, hd, hcd⟩ := sponge_digest_r_ok platform pre ch cl hch_can
  exact ⟨d, by rw [hpre, bind_ok, hch, bind_ok, hcl, bind_ok, hd], hcd⟩

theorem input_leaf_r_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ d, input_leaf_r w p = ok d ∧ DigCanon d :=
  note_digest_r_ok platform w p hcan 3#usize

theorem change_dr_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ d, change_dr w p = ok d ∧ DigCanon d :=
  note_digest_r_ok platform w p hcan 32#usize

theorem recip_dr_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ d, recip_dr w p = ok d ∧ DigCanon d :=
  note_digest_r_ok platform w p hcan 29#usize

theorem out_pair_r_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∃ d, out_pair_r w p = ok d ∧ DigCanon d := by
  unfold out_pair_r
  cases p.transfer
  · obtain ⟨c, hc, hcc⟩ := change_dr_ok platform w p hcan
    obtain ⟨d, hd, hcd⟩ := node_digest_r_ok platform c ZERO8 hcc digCanon_zero8
    exact ⟨d, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hc, bind_ok, hd], hcd⟩
  · obtain ⟨r, hr, hrc⟩ := recip_dr_ok platform w p hcan
    obtain ⟨c, hc, hcc⟩ := change_dr_ok platform w p hcan
    obtain ⟨d, hd, hcd⟩ := node_digest_r_ok platform r c hrc hcc
    exact ⟨d, by simp only [↓reduceIte]; rw [hr, bind_ok, hc, bind_ok, hd], hcd⟩

theorem ordered_r_ok (cur sib : Array U32 8#usize) (b : Bool)
    (hc : DigCanon cur) (hs : DigCanon sib) :
    ∃ l r, ordered_r cur sib b = ok (l, r) ∧ DigCanon l ∧ DigCanon r := by
  unfold ordered_r
  cases b
  · exact ⟨cur, sib, rfl, hc, hs⟩
  · exact ⟨sib, cur, rfl, hs, hc⟩

theorem bit_b_ok (w : RW) (l : Usize) (hl : l.val < 24) :
    bit_b w l = ok (w.bits[l.val]! != 0#u32) := by
  unfold bit_b
  rw [I2.idx_ok29 w.bits l (by change l.val < 24; exact hl), bind_ok]

theorem tree_cur_r_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∀ k : Nat, k ≤ 24 → ∀ n : Usize, n.val = k →
      ∃ d, tree_cur_r w p n = ok d ∧ DigCanon d := by
  intro k
  induction k with
  | zero =>
    intro _ n hn
    have hn0 : n = 0#usize := UScalar.eq_of_val_eq hn
    rw [hn0, tree_cur_r]
    simp only [↓reduceIte]
    exact input_leaf_r_ok platform w p hcan
  | succ k ih =>
    intro hk n hn
    have h0v : (0#usize).val = 0 := rfl
    have hne0 : n ≠ 0#usize := fun h => by have := congrArg UScalar.val h; rw [hn, h0v] at this; omega
    have hsub : (Std.Usize.wrapping_sub n 1#usize).val = k := by
      rw [usize_sub_lit2 n 1#usize 1 rfl (by omega)]; omega
    obtain ⟨c, hc, hcc⟩ := ih (by omega) (Std.Usize.wrapping_sub n 1#usize) hsub
    have hidx := I2.idx_ok29 w.sibs (Std.Usize.wrapping_sub n 1#usize) (by change _ < 24; rw [hsub]; omega)
    have hbit := bit_b_ok w (Std.Usize.wrapping_sub n 1#usize) (by rw [hsub]; omega)
    obtain ⟨l, r, hord, hlc, hrc⟩ := ordered_r_ok c (w.sibs[(Std.Usize.wrapping_sub n 1#usize).val]!)
      (w.bits[(Std.Usize.wrapping_sub n 1#usize).val]! != 0#u32) hcc (by rw [hsub]; exact hcan.sibs k (by omega))
    obtain ⟨d, hd, hdc⟩ := node_digest_r_ok platform l r hlc hrc
    refine ⟨d, ?_, hdc⟩
    rw [tree_cur_r, if_neg hne0]
    simp only [lift, bind_ok, hc, hidx, hbit, hord]
    exact hd

theorem app_sib_r_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p)
    (n : U32) (hn : n.val < 20) :
    ∃ s, app_sib_r p n = ok s ∧ DigCanon s := by
  have hcast : (UScalar.cast .Usize n).val = n.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
    rw [Nat.mod_eq_of_lt (by omega)]
  unfold app_sib_r app_bit_r
  simp only [lift, bind_ok]
  split
  · rw [I2.idx_ok29 p.frontier (UScalar.cast .Usize n) (by change _ < 20; rw [hcast]; exact hn)]
    exact ⟨_, rfl, by rw [hcast]; exact hcan.frontier n.val hn⟩
  · rw [I2.idx_ok29 p.empty (UScalar.cast .Usize n) (by change _ < 20; rw [hcast]; exact hn)]
    exact ⟨_, rfl, by rw [hcast]; exact hcan.empty n.val hn⟩

theorem app_cur_r_ok (platform : I1.PlatformWord64) (w : RW) (p : RP) (hcan : RWCanon w p) :
    ∀ k : Nat, k ≤ 20 → ∀ n : U32, n.val = k →
      ∃ d, app_cur_r w p n = ok d ∧ DigCanon d := by
  intro k
  induction k with
  | zero =>
    intro _ n hn
    have hn0 : n = 0#u32 := UScalar.eq_of_val_eq hn
    rw [hn0, app_cur_r]
    simp only [↓reduceIte]
    exact out_pair_r_ok platform w p hcan
  | succ k ih =>
    intro hk n hn
    have h0v : (0#u32).val = 0 := rfl
    have hne0 : n ≠ 0#u32 := fun h => by have := congrArg UScalar.val h; rw [hn, h0v] at this; omega
    have hsub : (Std.U32.wrapping_sub n 1#u32).val = k := by
      rw [u32_sub_one n (by omega)]; omega
    obtain ⟨c, hc, hcc⟩ := ih (by omega) (Std.U32.wrapping_sub n 1#u32) hsub
    obtain ⟨s, hs, hsc⟩ := app_sib_r_ok platform w p hcan (Std.U32.wrapping_sub n 1#u32) (by rw [hsub]; omega)
    have hbit : ∃ b, app_bit_r p (Std.U32.wrapping_sub n 1#u32) = ok b :=
      ⟨_, by unfold app_bit_r; simp only [lift, bind_ok]; rfl⟩
    obtain ⟨b, hb⟩ := hbit
    obtain ⟨l, r, hord, hlc, hrc⟩ := ordered_r_ok c s b hcc hsc
    obtain ⟨d, hd, hdc⟩ := node_digest_r_ok platform l r hlc hrc
    refine ⟨d, ?_, hdc⟩
    rw [app_cur_r, if_neg hne0]
    simp only [lift, bind_ok, hc, hs, hb, hord]
    exact hd

/-! ### Totality + canonicity of all 7 `CopyRecords.*` digest methods -/

theorem copy_records_input_leaf_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p) :
    ∃ d, CopyRecords.input_leaf records = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.input_leaf
  obtain ⟨a, ha, hac⟩ := input_leaf_r_ok platform records.w records.p hcan
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

theorem copy_records_path_digest_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p)
    (levels : Usize) (hl : levels.val ≤ 24) :
    ∃ d, CopyRecords.path_digest records levels = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.path_digest
  obtain ⟨a, ha, hac⟩ := tree_cur_r_ok platform records.w records.p hcan levels.val hl levels rfl
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

theorem copy_records_nullifier_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p) :
    ∃ d, CopyRecords.nullifier records = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.nullifier
  obtain ⟨a, ha, hac⟩ := note_digest_r_ok platform records.w records.p hcan 26#usize
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

theorem copy_records_recipient_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p) :
    ∃ d, CopyRecords.recipient records = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.recipient
  obtain ⟨a, ha, hac⟩ := recip_dr_ok platform records.w records.p hcan
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

theorem copy_records_change_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p) :
    ∃ d, CopyRecords.change records = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.change
  obtain ⟨a, ha, hac⟩ := change_dr_ok platform records.w records.p hcan
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

theorem copy_records_output_pair_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p) :
    ∃ d, CopyRecords.output_pair records = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.output_pair
  obtain ⟨a, ha, hac⟩ := out_pair_r_ok platform records.w records.p hcan
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

theorem copy_records_append_root_ok (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (records : CopyRecords) (hcan : RWCanon records.w records.p) :
    ∃ d, CopyRecords.append_root records = ok d ∧ Compile.DigestTail d 0 := by
  unfold CopyRecords.append_root
  obtain ⟨a, ha, hac⟩ := app_cur_r_ok platform records.w records.p hcan 20 (by omega) 20#u32 rfl
  exact ⟨a, by rw [ha, bind_ok, digest_eq_ok_self arrayMap], digestTail_of_digCanon a hac⟩

/-! ### Totality of `reconstruct_nonfull_root` -/

theorem reconstruct_nonfull_root_ok (platform : I1.PlatformWord64)
    (self : incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array Digest 21#usize)
    (hcap : self.next_leaf_index.val < 1048576)
    (hempty : Compile.DigestsTail empty 0)
    (hfront : Compile.DigestsTail self.frontier 0) :
    ∃ root,
      incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root self empty = ok (.Ok root) ∧
      Compile.DigestTail root 0 := by
  unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root
  exact reconstruct_nonfull_root_from_level_ok platform self empty 0#usize hcap
    (by change 0 ≤ 20; omega) hempty hfront

/-! ### Writer-statement agreement: `path1_eq`, `path21_eq`, and `append_root_eq` -/

theorem path1_eq_leaf_digest (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31)
    (records : CopyRecords) (empty : Array Digest 21#usize)
    (hspec : CopyRecordsSpec input out_value recipient change snapshot asset records empty)
    (hlwf : PairLeafWF input.pair.pair_leaf)
    (hin_eq : CopyRecords.input_leaf records =
      ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment
          else input.pair.pair_leaf.first_commitment))
    (ld : Digest)
    (hld : pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest input.pair.pair_leaf = ok (.Ok ld)) :
    CopyRecords.path_digest records 1#usize = ok ld := by
  have hin_r : input_leaf_r records.w records.p =
      ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment
          else input.pair.pair_leaf.first_commitment) := by
    unfold CopyRecords.input_leaf at hin_eq
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hin_eq
    rw [digest_eq_ok_self arrayMap] at hd
    rw [Result.ok_injective hd] at ha
    exact ha
  have hld_parent : format.pool_v1_tree_parent
      input.pair.pair_leaf.first_commitment input.pair.pair_leaf.second_commitment = ok ld := by
    unfold pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest at hld
    rw [pair_leaf_validate_ok platform input.pair.pair_leaf hlwf, bind_ok] at hld
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hld
    obtain ⟨d, hd, hok⟩ := I1.bind_returns _ _ _ hld
    have : d = ld := by
      have := Result.ok_injective hok
      injection this
    rw [← this]; exact hd
  have h1ne0 : (1#usize) ≠ 0#usize := by decide
  have hsub0 : Std.Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
    apply UScalar.eq_of_val_eq; exact usize_sub_lit2 1#usize 1#usize 1 rfl (by change 1 ≤ 1; omega)
  have htree1 : tree_cur_r records.w records.p 1#usize =
      node_digest_r input.pair.pair_leaf.first_commitment input.pair.pair_leaf.second_commitment := by
    rw [tree_cur_r, if_neg h1ne0]
    simp only [lift, bind_ok, hsub0]
    rw [tree_cur_r, if_pos rfl, hin_r, bind_ok]
    rw [I2.idx_ok29 records.w.sibs 0#usize (by decide), bind_ok]
    rw [bit_b_ok records.w 0#usize (by change 0 < 24; omega), bind_ok]
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v, hspec.bit0_eq, hspec.sib0_eq]
    unfold ordered_r
    cases input.pair.selected_second <;>
      simp [core.convert.num.FromU32Bool.from, bind_ok]
  obtain ⟨d1, hd1, _⟩ := node_digest_r_ok platform
    input.pair.pair_leaf.first_commitment input.pair.pair_leaf.second_commitment
    (digCanon_of_digestTail _ (PairLeafWF.first_canon hlwf))
    (digCanon_of_digestTail _ (PairLeafWF.second_canon hlwf))
  have heq : d1 = ld :=
    I2.writer_stmt_agree29 platform _ _ d1 ld
      (digCanon_of_digestTail _ (PairLeafWF.second_canon hlwf) 7 (by omega)) hd1 hld_parent
  unfold CopyRecords.path_digest
  rw [htree1, hd1, bind_ok, heq, digest_eq_ok_self arrayMap]

theorem path21_eq_lane_root (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31)
    (records : CopyRecords) (empty : Array Digest 21#usize)
    (hspec : CopyRecordsSpec input out_value recipient change snapshot asset records empty)
    (hlwf : PairLeafWF input.pair.pair_leaf)
    (hsibs : Compile.DigestsTail input.pair.membership.siblings 0)
    (hin_eq : CopyRecords.input_leaf records =
      ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment
          else input.pair.pair_leaf.first_commitment))
    (lane_anchor : Digest)
    (hlane : pair_forest_trace.lane_root input.pair = ok (.Ok lane_anchor)) :
    CopyRecords.path_digest records 21#usize = ok lane_anchor := by
  obtain ⟨ld, hld, hld_can⟩ := pair_leaf_digest_ok platform input.pair.pair_leaf hlwf
  have hp1 : tree_cur_r records.w records.p 1#usize = ok ld := by
    have h := path1_eq_leaf_digest platform arrayMap input out_value recipient change snapshot asset
      records empty hspec hlwf hin_eq ld hld
    unfold CopyRecords.path_digest at h
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ h
    rw [digest_eq_ok_self arrayMap] at hd
    rw [Result.ok_injective hd] at ha
    exact ha
  have hlane_loop : pair_forest_trace.lane_root_loop
      { start := 0#u32, «end» := 20#u32 } input.pair.membership ld = ok lane_anchor := by
    unfold pair_forest_trace.lane_root at hlane
    rw [hld, bind_ok] at hlane
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hlane
    obtain ⟨a, ha, hok⟩ := I1.bind_returns _ _ _ hlane
    have : a = lane_anchor := by
      have := Result.ok_injective hok
      injection this
    rw [← this]; exact ha
  have h20 : (20#usize).val = 20 := rfl
  have h20u : (20#u32).val = 20 := rfl
  have hstep : ∀ k : Nat, (hk : k ≤ 20) →
      ∀ iter : core.ops.range.Range U32, iter.start.val = 20 - k → iter.«end» = 20#u32 →
      ∀ cur : Digest, tree_cur_r records.w records.p (usizeOf platform (20 - k + 1) (by omega)) = ok cur →
        DigCanon cur →
        ∀ res : Digest,
          pair_forest_trace.lane_root_loop iter input.pair.membership cur = ok res →
          tree_cur_r records.w records.p 21#usize = ok res := by
    intro k
    induction k with
    | zero =>
      intro _ iter hst hend cur hcur _ res hres
      have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hst, hend, h20u]; omega
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32 iter =
          ok (none, iter) := by
        simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.impls.PartialOrdU32.lt, hnlt]
      have hbody : pair_forest_trace.lane_root_loop.body input.pair.membership iter cur = ok (.done cur) := by
        unfold pair_forest_trace.lane_root_loop.body
        rw [hnext, bind_ok]; rfl
      unfold pair_forest_trace.lane_root_loop at hres
      rw [loop_done_eq _ (iter, cur) cur hbody] at hres
      have hcr : cur = res := Result.ok_injective hres
      subst hcr
      have h21eq : usizeOf platform (20 - 0 + 1) (by omega) = 21#usize :=
        UScalar.eq_of_val_eq rfl
      rw [← h21eq]; exact hcur
    | succ k ih =>
      intro hk iter hst hend cur hcur hcur_can res hres
      let l : Nat := 20 - (k + 1)
      have hl20 : l < 20 := by omega
      have hlt_v : iter.start.val < iter.«end».val := by rw [hst, hend, h20u]; omega
      have hmax : iter.start.val < U32.max := by scalar_tac
      have hnext : ∃ iter1 : core.ops.range.Range U32,
          core.iter.range.IteratorRange.next core.iter.range.StepU32 iter =
            ok (some iter.start, iter1) ∧
          iter1.«end» = 20#u32 ∧ iter1.start.val = iter.start.val + 1 := by
        simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.impls.PartialOrdU32.lt, core.clone.impls.CloneU32.clone,
          hlt_v, hmax]
        exact hend
      obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
      have hcast_us : (UScalar.cast .Usize iter.start).val = l := by
        simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform]
        rw [hst]; exact Nat.mod_eq_of_lt (by omega)
      have hidx_sib := I2.idx_ok29 input.pair.membership.siblings (UScalar.cast .Usize iter.start)
        (by rw [h20, hcast_us]; exact hl20)
      have hst_eq : iter.start = u32Of l (by omega) := UScalar.eq_of_val_eq hst
      have hsib_can : DigCanon (input.pair.membership.siblings[l]!) :=
        digCanon_of_digestTail _ (hsibs l (Nat.zero_le _) (by rw [h20]; exact hl20))
      set bit : U32 := Std.U32.wrapping_shr input.pair.membership.index iter.start &&& 1#u32
      have hbit_eq : bit = (Std.U32.wrapping_shr input.pair.membership.index (u32Of l (by omega)) &&& 1#u32) := by
        dsimp only [bit]; rw [hst_eq]
      have hne0 : usizeOf platform (l + 2) (by omega) ≠ 0#usize := fun h => by
        have := congrArg UScalar.val h
        have h0v : (0#usize).val = 0 := rfl
        rw [usizeOf_val, h0v] at this; omega
      have hsub_lp1 : Std.Usize.wrapping_sub (usizeOf platform (l + 2) (by omega)) 1#usize =
          usizeOf platform (l + 1) (by omega) := by
        apply UScalar.eq_of_val_eq
        rw [usize_sub_lit2 _ 1#usize 1 rfl (by rw [usizeOf_val]; omega), usizeOf_val, usizeOf_val]; omega
      have hcur' : tree_cur_r records.w records.p (usizeOf platform (l + 1) (by omega)) = ok cur := hcur
      have hstep_tree : ∃ cur1,
          tree_cur_r records.w records.p (usizeOf platform (l + 2) (by omega)) = ok cur1 ∧
          DigCanon cur1 ∧
          (if bit = 0#u32 then format.pool_v1_tree_parent cur (input.pair.membership.siblings[l]!)
           else format.pool_v1_tree_parent (input.pair.membership.siblings[l]!) cur) = ok cur1 := by
        have htr_eq : tree_cur_r records.w records.p (usizeOf platform (l + 2) (by omega)) =
            (if bit = 0#u32 then node_digest_r cur (input.pair.membership.siblings[l]!)
             else node_digest_r (input.pair.membership.siblings[l]!) cur) := by
          rw [tree_cur_r, if_neg hne0]
          simp only [lift, bind_ok, hsub_lp1, hcur']
          rw [I2.idx_ok29 records.w.sibs (usizeOf platform (l + 1) (by omega))
            (by change _ < 24; rw [usizeOf_val]; omega), bind_ok]
          rw [bit_b_ok records.w (usizeOf platform (l + 1) (by omega))
            (by rw [usizeOf_val]; omega), bind_ok]
          rw [usizeOf_val, hspec.sibs_lane l hl20, hspec.bits_lane l hl20, ← hbit_eq]
          unfold ordered_r
          by_cases hb0 : bit = 0#u32
          · simp [hb0, bind_ok]
          · simp [hb0, bind_ok]
        by_cases hb0 : bit = 0#u32
        · obtain ⟨d1, hd1, hd1c⟩ := node_digest_r_ok platform
            cur (input.pair.membership.siblings[l]!) hcur_can hsib_can
          obtain ⟨d2, hd2, _⟩ := pool_v1_tree_parent_ok platform
            cur (input.pair.membership.siblings[l]!) (digestTail_of_digCanon _ hsib_can)
          have heq := I2.writer_stmt_agree29 platform _ _ d1 d2 (hsib_can 7 (by omega)) hd1 hd2
          rw [← heq] at hd2
          exact ⟨d1, by rw [htr_eq, if_pos hb0, hd1], hd1c, by rw [if_pos hb0]; exact hd2⟩
        · obtain ⟨d1, hd1, hd1c⟩ := node_digest_r_ok platform
            (input.pair.membership.siblings[l]!) cur hsib_can hcur_can
          obtain ⟨d2, hd2, _⟩ := pool_v1_tree_parent_ok platform
            (input.pair.membership.siblings[l]!) cur (digestTail_of_digCanon cur hcur_can)
          have heq := I2.writer_stmt_agree29 platform _ _ d1 d2 (hcur_can 7 (by omega)) hd1 hd2
          rw [← heq] at hd2
          exact ⟨d1, by rw [htr_eq, if_neg hb0, hd1], hd1c, by rw [if_neg hb0]; exact hd2⟩
      obtain ⟨cur1, hcur1_tree, hcur1_can, hcur1_par⟩ := hstep_tree
      have hcur1_tree' : tree_cur_r records.w records.p (usizeOf platform (20 - k + 1) (by omega)) = ok cur1 := by
        have hequ : usizeOf platform (20 - k + 1) (by omega) = usizeOf platform (l + 2) (by omega) :=
          UScalar.eq_of_val_eq (by rw [usizeOf_val, usizeOf_val]; omega)
        rw [hequ]; exact hcur1_tree
      have hbody : pair_forest_trace.lane_root_loop.body input.pair.membership iter cur = ok (.cont (iter1, cur1)) := by
        unfold pair_forest_trace.lane_root_loop.body
        by_cases hb0 : bit = 0#u32
        · rw [if_pos hb0] at hcur1_par
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hcur1_par
          simp [hnext_eq, lift, hidx_sib, hcast_us, bit, hb0, hcur1_par]
        · rw [if_neg hb0] at hcur1_par
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hcur1_par
          simp [hnext_eq, lift, hidx_sib, hcast_us, bit, hb0, hcur1_par]
      unfold pair_forest_trace.lane_root_loop at hres
      rw [loop_cont_eq _ (iter, cur) (iter1, cur1) hbody] at hres
      exact ih (by omega) iter1 (by rw [hstart1, hst]; omega) hend1 cur1 hcur1_tree' hcur1_can res hres
  have h21 : tree_cur_r records.w records.p 21#usize = ok lane_anchor := by
    have h1eq : usizeOf platform (20 - 20 + 1) (by omega) = 1#usize := UScalar.eq_of_val_eq rfl
    exact hstep 20 (le_refl 20) { start := 0#u32, «end» := 20#u32 }
      (by change 0 = 20 - 20; omega) rfl ld (by rw [h1eq]; exact hp1)
      (digCanon_of_digestTail _ hld_can) lane_anchor hlane_loop
  unfold CopyRecords.path_digest
  rw [h21, bind_ok, digest_eq_ok_self arrayMap]

/-- Writer-statement agreement for `CopyRecords.append_root` when `snapshot.next_pair_index = 0#u64`. -/
theorem append_root_eq_append_one_zero (platform : I1.PlatformWord64) (arrayMap : StdArrayMapPure)
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31)
    (records : CopyRecords) (empty : Array Digest 21#usize)
    (hspec : CopyRecordsSpec input out_value recipient change snapshot asset records empty)
    (hidx0 : snapshot.next_pair_index = 0#u64)
    (hempty_can : Compile.DigestsTail empty 0)
    (op : Digest) (hop : CopyRecords.output_pair records = ok op)
    (next : incremental_merkle.IncrementalMerkleTreeV1)
    (receipt : incremental_merkle.AppendOneV1)
    (happ : incremental_merkle.append_one_core_v1 snapshot.next_pair_index snapshot.frontier op empty =
      ok (.Ok (next, receipt))) :
    CopyRecords.append_root records = ok next.root := by
  have hop_r : out_pair_r records.w records.p = ok op := by
    unfold CopyRecords.output_pair at hop
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hop
    rw [digest_eq_ok_self arrayMap] at hd
    rw [Result.ok_injective hd] at ha
    exact ha
  obtain ⟨_, hop_can_r, hop_can⟩ := out_pair_r_ok platform records.w records.p hspec.canon
  have hop_eq_can : DigCanon op := by
    rw [Result.ok_injective (hop_r.symm.trans hop_can_r)]; exact hop_can
  have h20 : (20#usize).val = 20 := rfl
  have hdepth : format.POOL_V1_TREE_DEPTH = 20#usize := I2.POOL_DEPTH_val30
  rw [hidx0] at happ
  unfold incremental_merkle.append_one_core_v1 at happ
  have hcap : incremental_merkle.POOL_V1_LEAF_CAPACITY = ok 1048576#u64 := by
    unfold incremental_merkle.POOL_V1_LEAF_CAPACITY format.POOL_V1_TREE_DEPTH; rfl
  rw [hcap, bind_ok] at happ
  have h0ne : ¬ (0#u64 = 1048576#u64) := by decide
  rw [if_neg h0ne] at happ
  have hloop_stop : incremental_merkle.append_one_core_v1_loop 0#u64 empty snapshot.frontier op 0#usize =
      ok (snapshot.frontier, op, 0#usize) := by
    have hbody : incremental_merkle.append_one_core_v1_loop.body 0#u64 empty snapshot.frontier op 0#usize =
        ok (.done (snapshot.frontier, op, 0#usize)) := by
      unfold incremental_merkle.append_one_core_v1_loop.body
      rw [hdepth]
      have hlt0 : (0#usize) < 20#usize := by decide
      have hshr0 : (Std.U64.wrapping_shr 0#u64 (UScalar.cast .U32 0#usize) &&& 1#u64) = 0#u64 := by
        apply UScalar.eq_of_val_eq
        rw [I2.u64_bit_val30 0#u64 _ (by
          simp only [UScalar.cast_val_eq, U32.size, UScalarTy.U32_numBits_eq]
          change 0 % 2 ^ 32 < 64; omega)]
        unfold I2.bit30; simp
      have h0ne1 : ¬ ((0#u64) = 1#u64) := by decide
      rw [if_pos hlt0]
      simp only [lift, bind_ok, hshr0, h0ne1, ↓reduceIte]
    unfold incremental_merkle.append_one_core_v1_loop
    exact loop_done_eq _ (snapshot.frontier, op, 0#usize) (snapshot.frontier, op, 0#usize) hbody
  have h0ne20 : ¬ (0#usize = format.POOL_V1_TREE_DEPTH) := by rw [hdepth]; decide
  obtain ⟨frontier1, hupd_f1⟩ := I2.upd_ex29 snapshot.frontier 0#usize op (by decide)
  have hf1_0 : frontier1[0]! = op := by
    have := array_upd_get_eq snapshot.frontier frontier1 0#usize op (by decide) hupd_f1 0 (by decide)
    simpa using this
  have hwadd01 : Std.U64.wrapping_add 0#u64 1#u64 = 1#u64 := by decide
  simp [hloop_stop, lift, h0ne20, hupd_f1, hwadd01] at happ
  obtain ⟨r, hr, hmatch⟩ := I1.bind_returns _ _ _ happ
  have hroot_rec : incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
      { next_leaf_index := 1#u64, root := Array.repeat 8#usize aspis_core.field.M31.ZERO,
        frontier := frontier1 } empty 0#usize = ok (.Ok next.root) := by
    cases r with
    | Err e => simp at hmatch
    | Ok root1 =>
      simp only at hmatch
      obtain ⟨rhlv, _, hok⟩ := I1.bind_returns _ _ _ hmatch
      have hinj := Result.ok_injective hok
      injection hinj with hpair
      have hnext_eq : ({ next_leaf_index := 1#u64, root := root1, frontier := frontier1 } :
          incremental_merkle.IncrementalMerkleTreeV1) = next := congrArg Prod.fst hpair
      have hrt_eq : root1 = next.root := congrArg (fun x => x.root) hnext_eq
      rw [← hrt_eq]
      exact hr
  unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level at hroot_rec
  rw [hcap, bind_ok] at hroot_rec
  have h1lt : ¬ (1#u64 ≥ 1048576#u64) := by decide
  have h0le20 : ¬ (0#usize > format.POOL_V1_TREE_DEPTH) := by rw [hdepth]; decide
  rw [if_neg h1lt, if_neg h0le20] at hroot_rec
  have hidx_e0 := I2.idx_ok29 empty 0#usize (by decide)
  rw [hidx_e0, bind_ok] at hroot_rec
  obtain ⟨root1, hrec_loop, hok1⟩ := I1.bind_returns _ _ _ hroot_rec
  have hroot1_eq : root1 = next.root := by
    have := Result.ok_injective hok1; injection this
  subst hroot1_eq
  have hnext0 : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := 0#usize, «end» := 20#usize } = ok (some 0#usize, { start := 1#usize, «end» := 20#usize }) := by
    have hlt0 : (0#usize).val < (20#usize).val := by decide
    have hmax0 : 0 < UScalar.max UScalarTy.Usize := by
      simp only [UScalar.max, UScalarTy.numBits, platform]; omega
    simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
      core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
      core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone, hlt0, hmax0]
  have hbit0_1 : (Std.U64.wrapping_shr 1#u64 (UScalar.cast .U32 0#usize) &&& 1#u64) = 1#u64 := by
    apply UScalar.eq_of_val_eq
    rw [I2.u64_bit_val30 1#u64 _ (by
      simp only [UScalar.cast_val_eq, U32.size, UScalarTy.U32_numBits_eq]
      change 0 % 2 ^ 32 < 64; omega)]
    have hc0 : (UScalar.cast .U32 0#usize : U32).val = 0 := by
      simp only [UScalar.cast_val_eq, U32.size, UScalarTy.U32_numBits_eq]; decide
    rw [hc0]; unfold I2.bit30; decide
  have h1ne0_u64 : ¬ ((1#u64) = 0#u64) := by decide
  have h0v : (0#usize).val = 0 := rfl
  have hemp0_can : DigCanon (empty[0]!) :=
    digCanon_of_digestTail _ (hempty_can 0 (Nat.zero_le _) (by decide))
  obtain ⟨node1, hnode1_par, hnode1_can_t⟩ := pool_v1_tree_parent_ok platform op (empty[0]!)
    (hempty_can 0 (Nat.zero_le _) (by decide))
  have hnode1_can : DigCanon node1 := digCanon_of_digestTail node1 hnode1_can_t
  have hrec_body0 : incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
      1#u64 frontier1 empty { start := 0#usize, «end» := 20#usize } (empty[0]!) =
      ok (.cont ({ start := 1#usize, «end» := 20#usize }, node1)) := by
    unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
    have hidx_f0 := I2.idx_ok29 frontier1 0#usize (by decide)
    rw [h0v, hf1_0] at hidx_f0
    have hpar' : format.pool_v1_tree_parent op (empty.val[0]) = ok node1 := by
      simpa using hnode1_par
    simp [hnext0, lift, hbit0_1, h1ne0_u64, hidx_f0, hpar']
  rw [hdepth, h0v] at hrec_loop
  unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop at hrec_loop
  rw [loop_cont_pair (incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
    1#u64 frontier1 empty) _ _ _ _ hrec_body0] at hrec_loop
  have happ1 : app_cur_r records.w records.p 1#u32 = ok node1 := by
    rw [app_cur_r]
    simp only [show ¬ (1#u32 = 0#u32) by decide, ↓reduceIte]
    have hsub10 : Std.U32.wrapping_sub 1#u32 1#u32 = 0#u32 := by decide
    simp only [lift, bind_ok, hsub10]
    rw [app_cur_r]
    simp only [↓reduceIte, hop_r, bind_ok]
    have hbit0_0 : app_bit_r records.p 0#u32 = ok false := by
      unfold app_bit_r; rw [hspec.next_idx_eq, hidx0]; simp only [lift, bind_ok]; congr 1
    have hsib0_e : app_sib_r records.p 0#u32 = ok (empty[0]!) := by
      unfold app_sib_r; rw [hbit0_0, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      have hc0 : (UScalar.cast .Usize 0#u32) = 0#usize := by
        apply UScalar.eq_of_val_eq
        simp only [UScalar.cast_val_eq, Usize.size, Usize.numBits, platform]; decide
      rw [hc0, I2.idx_ok29 records.p.empty 0#usize (by decide), h0v, hspec.empty_eq 0 (by omega)]
    rw [hsib0_e, bind_ok, hbit0_0, bind_ok]
    unfold ordered_r
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨d1, hd1, _⟩ := node_digest_r_ok platform op (empty[0]!) hop_eq_can hemp0_can
    have heq := I2.writer_stmt_agree29 platform op (empty[0]!) d1 node1 (hemp0_can 7 (by omega)) hd1 hnode1_par
    change node_digest_r op (empty[0]!) = ok node1
    rw [hd1, heq]
  have hstep : ∀ k : Nat, (hk : k ≤ 19) →
      ∀ iter : core.ops.range.Range Usize, iter.start.val = 20 - k → iter.«end» = 20#usize →
      ∀ cur : Digest, app_cur_r records.w records.p (u32Of (20 - k) (by omega)) = ok cur →
        DigCanon cur →
        incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
          iter 1#u64 frontier1 empty cur = ok next.root →
        app_cur_r records.w records.p 20#u32 = ok next.root := by
    intro k
    induction k with
    | zero =>
      intro _ iter hst hend cur hcur _ hres
      have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hst, hend, h20]; omega
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
          ok (none, iter) := by
        simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.impls.PartialOrdUsize.lt, hnlt]
      have hbody : incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
          1#u64 frontier1 empty iter cur = ok (.done cur) := by
        unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        rw [hnext, bind_ok]; rfl
      unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop at hres
      rw [loop_done_pair (incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        1#u64 frontier1 empty) _ _ _ hbody] at hres
      have hcr : cur = next.root := Result.ok_injective hres
      rw [← hcr]; exact hcur
    | succ k ih =>
      intro hk iter hst hend cur hcur hcur_can hres
      let l : Nat := 20 - (k + 1)
      have hl1 : 1 ≤ l := by omega
      have hl20 : l < 20 := by omega
      have hlt_v : iter.start.val < iter.«end».val := by rw [hst, hend, h20]; omega
      have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
        simp only [UScalar.max, UScalarTy.numBits, platform]; omega
      have hnext : ∃ iter1 : core.ops.range.Range Usize,
          core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (some iter.start, iter1) ∧
          iter1.«end» = 20#usize ∧ iter1.start.val = iter.start.val + 1 := by
        simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
          hlt_v, hmax]
        exact hend
      obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
      have hcast_l : (UScalar.cast .U32 iter.start : U32).val = l := by
        simp only [UScalar.cast_val_eq, U32.size, UScalarTy.U32_numBits_eq]
        rw [hst]; exact Nat.mod_eq_of_lt (by omega)
      have hbit_zero : (Std.U64.wrapping_shr 1#u64 (UScalar.cast .U32 iter.start) &&& 1#u64) = 0#u64 := by
        apply UScalar.eq_of_val_eq
        rw [I2.u64_bit_val30 1#u64 _ (by rw [hcast_l]; omega), hcast_l]
        unfold I2.bit30
        have hpow : 2 ≤ 2 ^ l := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl1
        have hdiv : (1#u64).val / 2 ^ l = 0 := Nat.div_eq_of_lt (by change 1 < 2 ^ l; omega)
        rw [hdiv]; rfl
      have hidx_e := I2.idx_ok29 empty iter.start (by change _ < 21; rw [hst]; omega)
      have hlv : iter.start.val = l := hst
      have hel_can : DigCanon (empty[l]!) :=
        digCanon_of_digestTail _ (hempty_can l (Nat.zero_le _) (by change l < 21; omega))
      obtain ⟨nxt, hnxt_par, hnxt_can_t⟩ := pool_v1_tree_parent_ok platform cur (empty[l]!)
        (hempty_can l (Nat.zero_le _) (by change l < 21; omega))
      have hnxt_can : DigCanon nxt := digCanon_of_digestTail nxt hnxt_can_t
      have hbody : incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
          1#u64 frontier1 empty iter cur = ok (.cont (iter1, nxt)) := by
        unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hnxt_par
        simp [hnext_eq, lift, hbit_zero, hidx_e, hlv, hnxt_par]
      unfold incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop at hres
      rw [loop_cont_pair (incremental_merkle.IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop.body
        1#u64 frontier1 empty) _ _ _ _ hbody] at hres
      have happ_nxt : app_cur_r records.w records.p (u32Of (l + 1) (by omega)) = ok nxt := by
        have h0v_u32 : (0#u32).val = 0 := rfl
        have hne0 : u32Of (l + 1) (by omega) ≠ 0#u32 := fun h => by
          have := congrArg UScalar.val h; rw [u32Of_val, h0v_u32] at this; omega
        have hsub : Std.U32.wrapping_sub (u32Of (l + 1) (by omega)) 1#u32 = u32Of l (by omega) := by
          apply UScalar.eq_of_val_eq
          rw [u32_sub_one _ (by rw [u32Of_val]; omega), u32Of_val, u32Of_val]; omega
        rw [app_cur_r]
        simp only [hne0, ↓reduceIte]
        simp only [lift, bind_ok, hsub]
        have hcur' : app_cur_r records.w records.p (u32Of l (by omega)) = ok cur := hcur
        rw [hcur', bind_ok]
        have hbit_f : app_bit_r records.p (u32Of l (by omega)) = ok false := by
          unfold app_bit_r
          rw [hspec.next_idx_eq, hidx0]
          simp only [lift, bind_ok]
          have hz : (Std.U64.wrapping_shr 0#u64 (u32Of l (by omega)) &&& 1#u64) = 0#u64 := by
            apply UScalar.eq_of_val_eq
            rw [I2.u64_bit_val30 0#u64 _ (by rw [u32Of_val]; omega)]; unfold I2.bit30; simp
          rw [hz]; rfl
        have hsib_e : app_sib_r records.p (u32Of l (by omega)) = ok (empty[l]!) := by
          unfold app_sib_r
          rw [hbit_f, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
          have hcu : (UScalar.cast .Usize (u32Of l (by omega))).val = l := by
            simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, platform, u32Of_val]
            exact Nat.mod_eq_of_lt (by omega)
          rw [I2.idx_ok29 records.p.empty _ (by change _ < 20; rw [hcu]; exact hl20), hcu,
            hspec.empty_eq l hl20]
        rw [hsib_e, bind_ok, hbit_f, bind_ok]
        unfold ordered_r
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨d1, hd1, _⟩ := node_digest_r_ok platform cur (empty[l]!) hcur_can hel_can
        have heq := I2.writer_stmt_agree29 platform cur (empty[l]!) d1 nxt (hel_can 7 (by omega)) hd1 hnxt_par
        change node_digest_r cur (empty[l]!) = ok nxt
        rw [hd1, heq]
      have happ_nxt' : app_cur_r records.w records.p (u32Of (20 - k) (by omega)) = ok nxt := by
        have hequ : u32Of (20 - k) (by omega) = u32Of (l + 1) (by omega) :=
          UScalar.eq_of_val_eq (by rw [u32Of_val, u32Of_val]; omega)
        rw [hequ]; exact happ_nxt
      exact ih (by omega) iter1 (by rw [hstart1, hst]; omega) hend1 nxt happ_nxt' hnxt_can hres
  have happ20 : app_cur_r records.w records.p 20#u32 = ok next.root :=
    hstep 19 (le_refl 19) { start := 1#usize, «end» := 20#usize }
      (by change 1 = 20 - 19; omega) rfl node1 happ1 hnode1_can hrec_loop
  unfold CopyRecords.append_root
  rw [happ20, bind_ok, digest_eq_ok_self arrayMap]

#print axioms copy_records_new_spec
#print axioms copy_records_input_leaf_ok
#print axioms copy_records_path_digest_ok
#print axioms copy_records_nullifier_ok
#print axioms copy_records_recipient_ok
#print axioms copy_records_change_ok
#print axioms copy_records_output_pair_ok
#print axioms copy_records_append_root_ok
#print axioms reconstruct_nonfull_root_ok
#print axioms path1_eq_leaf_digest
#print axioms path21_eq_lane_root
#print axioms append_root_eq_append_one_zero
end PTOP.R2L.Inhab2
end
