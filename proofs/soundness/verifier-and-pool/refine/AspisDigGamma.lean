import AspisDigCarryRank

set_option autoImplicit false
namespace AspisRefine.SamplerGamma
open Aeneas Aeneas.Std AspisX1
open SamplerDivision SamplerCarry
open AspisV8R19.SourceDuplexStep
attribute [local irreducible] SamplerValues.digits8 SamplerValues.remaining

theorem low_word_of_rank_lt (a : Words) (hb : prefixValue a 8 < B) :
    (SamplerDecode.limb a 0).val = prefixValue a 8 := by
  have hl : a.val.length = 8 := a.property
  cases hs : a.val with
  | nil => simp [hs] at hl
  | cons d ds =>
    have hr : prefixValue a 8 = d.val+B*SamplerDivision.value ds := by
      unfold prefixValue
      rw [List.take_of_length_le (by omega), hs]
      rfl
    have hz : SamplerDivision.value ds = 0 := by
      rw [hr] at hb
      dsimp only [B] at hb
      omega
    rw [hr, hz]
    simp only [Nat.mul_zero, Nat.add_zero, SamplerDecode.limb, hs]
    rfl

theorem block_bound (s : State) : (R0C.ModuloField.blockRank s).val < 2^256 := by
  exact (R0C.ModuloField.blockRank s).isLt

theorem quotient_value (s : State) :
    (SamplerDecode.limb (SamplerValues.remaining (bytesOf s)) 0).val =
      (R0C.ModuloField.blockRank s).val / P^8 := by
  have hb := gamma_quotient_bound _ (block_bound s)
  rw [low_word_of_rank_lt _ (by rw [SamplerValues.remaining_rank]; dsimp only [B]; omega),
    SamplerValues.remaining_rank]

def foldDigits (a : Words) (q : U32) : Words :=
  let first := carry 8 0 a (U32.wrapping_add q 1#u32)
  if first.2 != 0#u32 then (carry 8 0 first.1 1#u32).1 else first.1

def gammaDigits (b : DigestBytes) : Words :=
  foldDigits (SamplerValues.digits8 b) (SamplerDecode.limb (SamplerValues.remaining b) 0)

def finish (a : Words) (q : U32) : Result aspis_core.field.wide_exact.WideExact := do
  let (wrapped, a1) ← aspis_r1_cost_probe.sampler.add_small_base_p a (U32.wrapping_add q 1#u32)
  let a2 ← if wrapped then do
    let (_, a3) ← aspis_r1_cost_probe.sampler.add_small_base_p a1 1#u32
    .ok a3
    else .ok a1
  aspis_r1_cost_probe.sampler.decode8 a2

theorem finish_total (a : Words) (q : U32) : finish a q =
    .ok ⟨SamplerDecode.canonQ (SamplerDecode.lowQ (foldDigits a q)),
      SamplerDecode.canonQ (SamplerDecode.highQ (foldDigits a q))⟩ := by
  by_cases h : (carry 8 0 a (U32.wrapping_add q 1#u32)).2 != 0#u32
  all_goals simp only [finish, add_total, bind_tc_eq, bind_ok, h,
    ite_true, ite_false, Bool.false_eq_true, foldDigits, SamplerDecode.decode8_total]
  · change (do
      let a2 ← Result.ok (carry 8 0 (carry 8 0 a (U32.wrapping_add q 1#u32)).1 1#u32).1
      Result.ok (⟨SamplerDecode.canonQ (SamplerDecode.lowQ a2),
        SamplerDecode.canonQ (SamplerDecode.highQ a2)⟩ : aspis_core.field.wide_exact.WideExact)) = _
    simp only [bind_tc_eq, bind_ok]
  · change (do
      let a2 ← Result.ok (carry 8 0 a (U32.wrapping_add q 1#u32)).1
      Result.ok (⟨SamplerDecode.canonQ (SamplerDecode.lowQ a2),
        SamplerDecode.canonQ (SamplerDecode.highQ a2)⟩ : aspis_core.field.wide_exact.WideExact)) = _
    simp only [bind_tc_eq, bind_ok]

theorem gamma_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.gamma_sample b =
      .ok ⟨SamplerDecode.canonQ (SamplerDecode.lowQ (gammaDigits b)),
        SamplerDecode.canonQ (SamplerDecode.highQ (gammaDigits b))⟩ := by
  rw [aspis_r1_cost_probe.sampler.gamma_sample, SamplerValues.low_digits_total]
  simp only [bind_tc_eq, bind_ok, lift]
  exact finish_total (SamplerValues.digits8 b) (SamplerDecode.limb (SamplerValues.remaining b) 0)

theorem gamma_digits_canon (b : DigestBytes) (h : Canon (SamplerValues.digits8 b)) :
    Canon (gammaDigits b) := by
  dsimp only [gammaDigits, foldDigits]
  split
  · exact carry_canon 8 0 (by omega) _ _ (carry_canon 8 0 (by omega) _ _ h)
  · exact carry_canon 8 0 (by omega) _ _ h

/-- One end-around carry implements reduction modulo P^8-1 with positive offset.
This is a generic numeric join of the two already-proved carry operations. -/
theorem folded_rank (n d q r c r2 : Nat) (hn : n=q*P^8+d)
    (hd : d<P^8) (hq : q<257) (hr : r<P^8)
    (hadd : r+c*P^8=d+q+1) (hr2 : r2=(r+1)%P^8) :
    (if c=0 then r else r2) = n%(P^8-1)+1 := by
  have hf := gamma_fold n d q hn hd hq
  norm_num only [P, Nat.reducePow, Nat.reduceSub] at *
  split_ifs at hf ⊢ <;> omega

theorem fold_digits_rank (a : Words) (q : U32) (ca : Canon a) (bq : q.val<257) :
    rank (foldDigits a q) = (q.val*P^8+rank a)%(P^8-1)+1 := by
  let inc := U32.wrapping_add q 1#u32
  let first := carry 8 0 a inc
  let second := carry 8 0 first.1 1#u32
  have cf : Canon first.1 := carry_canon 8 0 (by omega) a inc ca
  have ei : inc.val = q.val+1 := gamma_increment_exact q bq
  have ef : rank first.1+first.2.val*P^8 = rank a+q.val+1 := by
    have h := add_rank a inc
    rw [ei] at h
    simpa only [first, Nat.add_assoc] using h
  have es : rank second.1 = (rank first.1+1)%P^8 := by
    simpa only [second, show (1#u32).val=1 from rfl] using (add_division first.1 1#u32 cf).1
  have hf := folded_rank (q.val*P^8+rank a) (rank a) q.val
    (rank first.1) first.2.val (rank second.1) rfl (rank_bound a ca) bq
    (rank_bound first.1 cf) ef es
  have hz : first.2=0#u32 ↔ first.2.val=0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.val_eq_imp _ _ h
  change rank (if first.2 != 0#u32 then second.1 else first.1) = _
  by_cases h : first.2=0#u32
  · have hv := hz.mp h
    simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false]
    simpa only [hv, ite_true] using hf
  · have hv : first.2.val ≠ 0 := fun he => h (hz.mpr he)
    have hb : (first.2 != 0#u32) = true := by simp [h]
    simp only [hb, ite_true]
    simpa only [if_neg hv] using hf

theorem fold_digits_join (a : Words) (q : U32) (n : Nat) (ca : Canon a)
    (hq : q.val=n/P^8) (ha : rank a=n%P^8) (hn : n<2^256) :
    rank (foldDigits a q) = n%(P^8-1)+1 := by
  have bq : q.val<257 := by rw [hq]; exact gamma_quotient_bound n hn
  have he : q.val*P^8+rank a=n := by rw [hq,ha]; simpa only [Nat.mul_comm] using Nat.div_add_mod n (P^8)
  exact (fold_digits_rank a q ca bq).trans (congrArg (fun k => k%(P^8-1)+1) he)

theorem gamma_digits_rank (s : State) : rank (gammaDigits (bytesOf s)) =
    (R0C.ModuloField.blockRank s).val % (P^8-1)+1 :=
  fold_digits_join (SamplerValues.digits8 (bytesOf s))
    (SamplerDecode.limb (SamplerValues.remaining (bytesOf s)) 0)
    (R0C.ModuloField.blockRank s).val (digits8_canon s) (quotient_value s)
    (digits8_rank s) (block_bound s)

theorem gamma_sample_model (s : State) :
    (do let q ← aspis_r1_cost_probe.sampler.gamma_sample (bytesOf s)
        Result.ok (absE q)) = .ok (R0C.ModuloField.gamma s) := by
  rw [gamma_total]
  simp only [bind_tc_eq, bind_ok]
  apply congrArg Result.ok
  rw [decode8_rank (gammaDigits (bytesOf s)) (gamma_digits_canon _ (digits8_canon s))]
  change R0C.ModuloField.fieldRank _ = R0C.ModuloField.fieldRank _
  apply congrArg R0C.ModuloField.fieldRank
  apply Fin.ext
  exact gamma_digits_rank s

#print axioms finish_total
#print axioms fold_digits_join
#print axioms fold_digits_rank
#print axioms folded_rank
#print axioms gamma_digits_rank
#print axioms gamma_sample_model
#print axioms gamma_total
#print axioms gamma_digits_canon
#print axioms low_word_of_rank_lt
#print axioms block_bound
#print axioms quotient_value
end AspisRefine.SamplerGamma
