import VerifierValid

/-! Verifier-side statement of the wallet's public payment (`pubV`) with the transition clause of
`StatementValid`, copied from `clientproof10/Transition10.lean` with `AspisV2Prover` replaced by
`AspisV2`. -/

noncomputable section
namespace V2.Complete.VPub
open Aeneas Aeneas.Std AspisV2
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.poseidon24
open V2.Sound V2.Sound.IOP V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.R3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

section
variable (a : Wire.PublicPayment)

def transferV : PrivateTransferPublic24 :=
  ⟨Builder.addr32 a.data.pool, Builder.addr32 a.data.domain, Builder.sequence a,
    Builder.row a.data.anchor, Builder.row a.data.nullifier, Builder.word a.data.asset,
    Builder.row a.data.recipient, Builder.row a.data.change, Builder.word a.data.fee,
    Builder.addr32 a.data.payout, Builder.addr32 a.envelope.delivery, Builder.expiry a⟩

def withdrawV : WithdrawalPublic24 :=
  ⟨Builder.addr32 a.data.pool, Builder.addr32 a.data.domain, Builder.sequence a,
    Builder.row a.data.anchor, Builder.row a.data.nullifier, Builder.word a.data.asset,
    Builder.word a.data.amount, Builder.addr32 a.data.destination, Builder.row a.data.change,
    Builder.word a.data.fee, Builder.addr32 a.data.payout, Builder.addr32 a.envelope.delivery, Builder.expiry a⟩

def variantV : PaymentPublic24 :=
  if a.data.transfer then PaymentPublic24.PrivateTransfer (transferV a)
  else PaymentPublic24.Withdrawal (withdrawV a)

def pubV : PairForestTerminalStatement24 :=
  ⟨variantV a, ⟨⟨Builder.addr32 a.data.livePool, Builder.addr32 a.data.liveDomain, Builder.counter a,
      Builder.index a, Builder.row a.data.current, Builder.front a.data.frontier⟩,
    ⟨Builder.after a, Builder.row a.data.nextRoot, Builder.front a.data.after⟩,
    Builder.lane a, Builder.sequence a⟩⟩
end

/-- The transition clause of `StatementValid`. -/
def TransitionV (pub : PairForestTerminalStatement24) : Prop :=
  ∃ a a1, PaymentPublic24.pool pub.payment = Result.ok a ∧
    PaymentPublic24.deployment_domain pub.payment = Result.ok a1 ∧
    validate_transition_24 a a1 pub.transition = Result.ok (.Ok ())

private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hloop : ∀ xs : List T,
        List.allM (fun (x, y) => do
            let b' ← inst.ne x y
            Result.ok (decide (¬ b' = true)))
          (List.zip xs xs) = Result.ok true := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have h1 : (do let b' ← inst.ne x x; Result.ok (decide (¬ b' = true))) = Result.ok true := by
          rw [hrefl x]; simp
        have hstep : ∀ (r : Result Bool), r = Result.ok true →
            (do let b ← r; if b = true then List.allM (fun (x, y) => do
                let b' ← inst.ne x y; Result.ok (decide (¬ b' = true))) (List.zip xs xs) else pure false) =
              List.allM (fun (x, y) => do let b' ← inst.ne x y; Result.ok (decide (¬ b' = true))) (List.zip xs xs) := by
          intro r hr; subst hr; simp [Bind.bind]
        exact (hstep _ h1).trans ih
    exact hloop a.val
  unfold core.array.equality.PartialEqArray.ne
  rw [heq]; simp [Bind.bind]

private def carryFrom (x c : ℕ) : ℕ :=
  ((List.range 20).drop c).find? (fun j => !(x.testBit j)) |>.getD 20

private theorem carryFrom_20 (x : ℕ) : carryFrom x 20 = 20 := by
  unfold carryFrom
  have h : (List.range 20).drop 20 = [] := by decide
  rw [h]; rfl

private theorem carryFrom_step (x c : ℕ) (hc : c < 20) :
    carryFrom x c = if x.testBit c then carryFrom x (c + 1) else c := by
  unfold carryFrom
  have hdrop : (List.range 20).drop c = c :: (List.range 20).drop (c + 1) := by
    have hlen : c < (List.range 20).length := by simp [hc]
    rw [← List.cons_getElem_drop_succ (h := hlen)]
    simp [List.getElem_range]
  rw [hdrop, List.find?_cons]
  cases hbit : x.testBit c <;> simp

private theorem u64_and_one_eq (idx : U64) :
    (idx &&& 1#u64 = 1#u64) ↔ idx.val % 2 = 1 := by
  constructor
  · intro h
    have hv : (idx &&& 1#u64).val = 1 := congrArg UScalar.val h
    have hland : (idx &&& 1#u64).val = idx.val &&& 1 := by
      change (idx.bv &&& 1#64).toNat = idx.bv.toNat &&& 1
      simp [BitVec.toNat_and]
    rw [hland, Nat.and_one_is_mod] at hv
    exact hv
  · intro h
    apply UScalar.eq_of_val_eq
    have hland : (idx &&& 1#u64).val = idx.val &&& 1 := by
      change (idx.bv &&& 1#64).toNat = idx.bv.toNat &&& 1
      simp [BitVec.toNat_and]
    rw [hland, Nat.and_one_is_mod, h]; rfl

private theorem u64_shr_one_val (idx : U64) :
    (Std.U64.wrapping_shr idx 1#u32).val = idx.val / 2 := by
  change (idx.bv >>> ((1#u32).val % UScalarTy.U64.numBits)).toNat = idx.bv.toNat / 2
  simp [UScalarTy.numBits, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem u64_shr_val (n : U64) (k : Usize) (hk : k.val < 20) :
    (Std.U64.wrapping_shr n (UScalar.cast .U32 k)).val = n.val / 2 ^ k.val := by
  have hcast : (UScalar.cast .U32 k).val = k.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change k.val < 2 ^ 32; omega)]
  change (n.bv >>> ((UScalar.cast .U32 k).val % UScalarTy.U64.numBits)).toNat = n.bv.toNat / 2 ^ k.val
  rw [hcast, show UScalarTy.U64.numBits = 64 from rfl, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bounded_append_carry_loop_eq (n : U64) :
    ∀ (k : ℕ) (c : Usize) (idx : U64),
      c.val + k = 20 →
      idx.val = n.val / 2 ^ c.val →
      ∃ res : Usize, bounded_append_carry_loop idx c = Result.ok res ∧
        res.val = carryFrom n.val c.val := by
  intro k
  induction k with
  | zero =>
    intro c idx hc _
    have hc20 : c.val = 20 := by omega
    refine ⟨c, ?_, by rw [hc20, carryFrom_20]⟩
    unfold bounded_append_carry_loop
    rw [loop]
    unfold bounded_append_carry_loop.body
    have hnotlt : ¬(c < 20#usize) := by show ¬(c.val < 20); omega
    simp only [hnotlt, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro c idx hc hidx
    have hlt20 : c.val < 20 := by omega
    have hbit : n.val.testBit c.val = decide (idx.val % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, ← hidx, Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one idx.val with h | h <;> simp [h]
    have hstep := carryFrom_step n.val c.val hlt20
    rw [hbit] at hstep
    by_cases h1 : idx.val % 2 = 1
    · have hand : idx &&& 1#u64 = 1#u64 := (u64_and_one_eq idx).mpr h1
      have hc1 : (Std.Usize.wrapping_add c 1#usize).val = c.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
        change (c.val + 1) % UScalar.size .Usize = c.val + 1
        exact Nat.mod_eq_of_lt (by omega)
      have hidx1 : (Std.U64.wrapping_shr idx 1#u32).val = n.val / 2 ^ (Std.Usize.wrapping_add c 1#usize).val := by
        rw [u64_shr_one_val, hidx, hc1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      obtain ⟨res, hrec, hval⟩ := ih (Std.Usize.wrapping_add c 1#usize) (Std.U64.wrapping_shr idx 1#u32)
        (by omega) hidx1
      refine ⟨res, ?_, ?_⟩
      · have hbody : bounded_append_carry_loop.body idx c =
            Result.ok (.cont (Std.U64.wrapping_shr idx 1#u32, Std.Usize.wrapping_add c 1#usize)) := by
          unfold bounded_append_carry_loop.body
          have hclt : c < 20#usize := hlt20
          simp only [hclt, ↓reduceIte, Aeneas.Std.lift, bind_ok, hand]
        unfold bounded_append_carry_loop
        rw [loop]; dsimp only; rw [hbody, bind_ok]
        exact hrec
      · rw [hstep, ite_eq_left (decide_eq_true h1), ← hc1]
        exact hval
    · have hand : ¬(idx &&& 1#u64 = 1#u64) := fun h => h1 ((u64_and_one_eq idx).mp h)
      refine ⟨c, ?_, ?_⟩
      · have hbody : bounded_append_carry_loop.body idx c = Result.ok (.done c) := by
          unfold bounded_append_carry_loop.body
          have hclt : c < 20#usize := hlt20
          simp only [hclt, ↓reduceIte, Aeneas.Std.lift, bind_ok, hand]
        unfold bounded_append_carry_loop
        rw [loop]; dsimp only; rw [hbody, bind_ok]
      · rw [hstep, ite_eq_right (by simp [h1])]

private theorem bounded_append_carry_eq (s : Payment.Statement) (n : U64)
    (hn : n.val = s.appendIndex) :
    ∃ c : Usize, bounded_append_carry n = Result.ok c ∧ c.val = Payment.carry s := by
  obtain ⟨c, hok, hval⟩ := bounded_append_carry_loop_eq n 20 0#usize n rfl (by simp)
  refine ⟨c, ?_, ?_⟩
  · unfold bounded_append_carry; exact hok
  · rw [hval]
    have h0 : (0#usize).val = 0 := rfl
    simp only [carryFrom, h0, List.drop_zero, hn, Payment.carry]

private theorem empty_roots_val_eq (j : Fin 20) :
    PAIR_EMPTY_ROOTS_24.val[j.val]'(by rw [PAIR_EMPTY_ROOTS_24.property]; change j.val < 21; omega) =
      Builder.row (Payment.emptyAt j.val) := by
  have hval : ∀ (a b : Array aspis_core.field.M31 10#usize),
      (∀ k : Fin 10, (a.val[k.val]'(by rw [a.property]; exact k.isLt)).val =
        (b.val[k.val]'(by rw [b.property]; exact k.isLt)).val) → a = b := by
    intro a b hab
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem (by rw [a.property, b.property])
    intro k hk _
    have hk10 : k < 10 := by rw [a.property] at hk; exact hk
    exact UScalar.eq_of_val_eq (hab ⟨k, hk10⟩)
  apply hval
  intro k
  have hrow : ((Builder.row (Payment.emptyAt j.val)).val[k.val]'(by rw [Array.property]; exact k.isLt)).val =
      (Payment.emptyAt j.val k).val := by
    simp only [Builder.row, Builder.valArr, List.getElem_ofFn, Builder.word, UScalar.ofNatCore_val_eq]
    rfl
  rw [hrow]
  unfold Payment.emptyAt
  have hlt : ((Payment.emptyRoots[j.val]?.getD [])[k.val]?.getD 0) < Sound.p := by
    fin_cases j <;> fin_cases k <;> decide
  rw [ZMod.val_natCast_of_lt hlt]
  unfold PAIR_EMPTY_ROOTS_24
  fin_cases j <;> fin_cases k <;> decide

private theorem pair_empty_roots_index_eq (lvl : Usize) (hlvl : lvl.val < 20) :
    Array.index_usize PAIR_EMPTY_ROOTS_24 lvl =
      Result.ok (Builder.row (Payment.emptyAt lvl.val)) := by
  have hget : PAIR_EMPTY_ROOTS_24.val[lvl.val]? = some (Builder.row (Payment.emptyAt lvl.val)) := by
    rw [List.getElem?_eq_getElem (by rw [PAIR_EMPTY_ROOTS_24.property]; change lvl.val < 21; omega)]
    exact congrArg some (empty_roots_val_eq ⟨lvl.val, hlvl⟩)
  simp [Array.index_usize, hget]

private theorem front_index_eq (f : ℕ → Payment.Digest) (lvl : Usize) (hlvl : lvl.val < 20) :
    Array.index_usize (Builder.front f) lvl = Result.ok (Builder.row (f lvl.val)) := by
  have hget : (Builder.front f).val[lvl.val]? = some (Builder.row (f lvl.val)) := by
    rw [List.getElem?_eq_getElem (by rw [Array.property]; exact hlvl)]
    simp only [Builder.front, Builder.valArr, List.getElem_ofFn]
  simp [Array.index_usize, hget]

/-- Unconditional proof of `TransitionOK (pubV p)` for every `p : Wire.PublicPayment`,
discharged purely from `p.valid.2.1 : Payment.transitionValid p.data` with zero external axioms. -/
theorem transitionV_pubV (p : Wire.PublicPayment) :
    TransitionV (pubV p) := by
  have htr : Payment.transitionValid p.data := p.valid.2.1
  obtain ⟨hpool, hdom, hseq, hcap, hnext, hfront⟩ := htr
  refine ⟨Builder.addr32 p.data.pool, Builder.addr32 p.data.domain, ?_, ?_, ?_⟩
  · cases ht : p.data.transfer <;>
      simp [pubV, variantV, ht, PaymentPublic24.pool, withdrawV, transferV]
  · cases ht : p.data.transfer <;>
      simp [pubV, variantV, ht, PaymentPublic24.deployment_domain, withdrawV, transferV]
  · unfold validate_transition_24 pubV
    dsimp only
    rw [hpool, hdom]
    have hu8_ne : ∀ x : U8, core.cmp.PartialEqU8.ne x x = Result.ok false := fun x => by
      simp [core.cmp.impls.PartialEqU8.ne]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx_val : (Builder.index p).val = p.data.appendIndex := by
      simp [Builder.index, Builder.from64]
    have hcnt_eq : Builder.counter p = Builder.index p := by
      apply UScalar.eq_of_val_eq
      simp [Builder.counter, Builder.index, Builder.from64, hseq]
    rw [hcnt_eq]
    have hcap_val : PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
      unfold PAIR_CAPACITY_24 TREE_DEPTH_24; rfl
    have hlt_cap : ¬(Builder.index p ≥ 1048576#u64) := by
      show ¬((Builder.index p).val ≥ 1048576)
      rw [hidx_val]; omega
    have hafter_val : (Builder.after p).val = (Builder.index p).val + 1 := by
      simp [Builder.after, Builder.from64, hidx_val, hnext]
    have hchk : U64.checked_add (Builder.index p) 1#u64 = some (Builder.after p) := by
      have hspec := U64.checked_add_bv_spec (Builder.index p) 1#u64
      cases hc : U64.checked_add (Builder.index p) 1#u64 with
      | none =>
        rw [hc] at hspec
        have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
        have h1 : (1#u64).val = 1 := rfl
        rw [hmax, hidx_val, h1] at hspec
        omega
      | some z =>
        rw [hc] at hspec
        congr 1
        apply UScalar.eq_of_val_eq
        have hv : z.val = (Builder.index p).val + (1#u64).val := hspec.2.1
        have h1 : (1#u64).val = 1 := rfl
        omega
    have hoptne : core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        (some (Builder.after p)) (some (Builder.after p)) = Result.ok false := by
      change (do let b ← core.cmp.PartialEqU64.eq (Builder.after p) (Builder.after p); Result.ok (!b)) =
        Result.ok false
      simp [core.cmp.impls.PartialEqU64.eq, liftFun2]
    obtain ⟨c, hc_ok, hc_val⟩ := bounded_append_carry_eq p.data.toStatement (Builder.index p) hidx_val
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcap_val, hlt_cap,
      hchk, Aeneas.Std.lift, hoptne, bind_ok, hc_ok]
    have hm31_refl : ∀ x : aspis_core.field.M31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = Result.ok false := by
      intro x
      change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
      simp
    have hloop : ∀ (k : ℕ) (lvl : Usize), lvl.val + k = 20 →
        validate_transition_24_loop
          (Builder.front p.data.frontier) (Builder.front p.data.after)
          (Builder.index p) c lvl = Result.ok (.Ok ()) := by
      intro k
      induction k with
      | zero =>
        intro lvl hlvl
        unfold validate_transition_24_loop
        rw [loop]; unfold validate_transition_24_loop.body
        have hge : ¬(lvl < 20#usize) := by show ¬(lvl.val < 20); omega
        simp [hge]
      | succ k ih =>
        intro lvl hlvl
        have hlvl_lt : lvl.val < 20 := by omega
        have hstep_lvl : (Std.Usize.wrapping_add lvl 1#usize).val + k = 20 := by
          rw [Usize.wrapping_add_val_eq]
          have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
          change (lvl.val + 1) % UScalar.size .Usize + k = 20
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbody : validate_transition_24_loop.body
            (Builder.front p.data.frontier) (Builder.front p.data.after)
            (Builder.index p) c lvl =
            Result.ok (.cont (Std.Usize.wrapping_add lvl 1#usize)) := by
          unfold validate_transition_24_loop.body
          have hlt20 : lvl < 20#usize := hlvl_lt
          simp only [hlt20, ↓reduceIte]
          by_cases hceq : lvl = c
          · subst hceq
            simp [Aeneas.Std.lift]
          · have hne : (lvl != c) = true := bne_iff_ne.mpr hceq
            have hne_val : lvl.val ≠ Payment.carry p.data.toStatement := by
              rw [← hc_val]; exact fun h => hceq (UScalar.eq_of_val_eq h)
            simp only [hne, ↓reduceIte]
            have ha_after := hfront lvl.val hlvl_lt hne_val
            have ha1 := front_index_eq p.data.after lvl hlvl_lt
            by_cases hltc : lvl < c
            · have hltc_val : lvl.val < Payment.carry p.data.toStatement := by
                rw [← hc_val]; exact hltc
              rw [ite_eq_left (Or.inl hltc_val)] at ha_after
              simp only [hltc, ↓reduceIte, pair_empty_roots_index_eq lvl hlvl_lt, ha1, ha_after,
                partialEqArray_refl_ne _ hm31_refl, Bool.false_eq_true, Aeneas.Std.lift, bind_ok]
            · have hnotltc_val : ¬(lvl.val < Payment.carry p.data.toStatement) := by
                rw [← hc_val]; exact hltc
              simp only [hltc, ↓reduceIte, Aeneas.Std.lift, bind_ok]
              have hshr := u64_shr_val (Builder.index p) lvl hlvl_lt
              have hbit_eq : ((Std.U64.wrapping_shr (Builder.index p) (UScalar.cast .U32 lvl) &&& 1#u64) = 0#u64) ↔
                  p.data.appendIndex.testBit lvl.val = false := by
                have hland : (Std.U64.wrapping_shr (Builder.index p) (UScalar.cast .U32 lvl) &&& 1#u64).val =
                    (p.data.appendIndex / 2 ^ lvl.val) % 2 := by
                  have h1 : (Std.U64.wrapping_shr (Builder.index p) (UScalar.cast .U32 lvl) &&& 1#u64).val =
                      (Std.U64.wrapping_shr (Builder.index p) (UScalar.cast .U32 lvl)).val &&& 1 := by
                    rw [UScalar.val_and]; rfl
                  rw [h1, Nat.and_one_is_mod, hshr, hidx_val]
                have htb : p.data.appendIndex.testBit lvl.val = decide ((p.data.appendIndex / 2 ^ lvl.val) % 2 = 1) := by
                  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
                  rcases Nat.mod_two_eq_zero_or_one (p.data.appendIndex / 2 ^ lvl.val) with h | h <;> simp [h]
                rw [htb]
                constructor
                · intro hz
                  have hv : (Std.U64.wrapping_shr (Builder.index p) (UScalar.cast .U32 lvl) &&& 1#u64).val = 0 :=
                    congrArg UScalar.val hz
                  rw [hland] at hv
                  simp [hv]
                · intro hf
                  apply UScalar.eq_of_val_eq
                  rw [hland]
                  rcases Nat.mod_two_eq_zero_or_one (p.data.appendIndex / 2 ^ lvl.val) with h | h
                  · exact h
                  · simp [h] at hf
              by_cases hz : (Std.U64.wrapping_shr (Builder.index p) (UScalar.cast .U32 lvl) &&& 1#u64) = 0#u64
              · have hbf := hbit_eq.mp hz
                rw [ite_eq_left (Or.inr hbf)] at ha_after
                simp only [hz, ↓reduceIte, pair_empty_roots_index_eq lvl hlvl_lt, ha1, ha_after,
                  partialEqArray_refl_ne _ hm31_refl, Bool.false_eq_true, bind_ok]
              · have hbt : p.data.appendIndex.testBit lvl.val ≠ false := fun hf => hz (hbit_eq.mpr hf)
                rw [ite_eq_right (by intro hor; rcases hor with h1 | h2; exact hnotltc_val h1; exact hbt h2)] at ha_after
                simp only [hz, ↓reduceIte, front_index_eq p.data.frontier lvl hlvl_lt, ha1, ha_after,
                  partialEqArray_refl_ne _ hm31_refl, Bool.false_eq_true, bind_ok]
        unfold validate_transition_24_loop
        rw [loop, hbody, bind_ok]
        exact ih _ hstep_lvl
    exact hloop 20 0#usize rfl

end V2.Complete.VPub
