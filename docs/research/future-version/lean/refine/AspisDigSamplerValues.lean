import AspisDigDigitLoops
import AspisDigWordRank
import R0P.SemD2

set_option autoImplicit false
namespace AspisRefine.SamplerValues
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.SamplerFieldDecode
open SamplerDivision SamplerDigits

abbrev Digits4 := Array U32 4#usize

def digits4 (b : DigestBytes) : Digits4 :=
  (iterate 4 0 (SamplerWords.loaded b) (Array.repeat 4#usize 0#u32)).2

def digits8 (b : DigestBytes) : Words :=
  (iterate 8 0 (SamplerWords.loaded b) (Array.repeat 8#usize 0#u32)).2

def remaining (b : DigestBytes) : Words :=
  (iterate 8 0 (SamplerWords.loaded b) (Array.repeat 8#usize 0#u32)).1

theorem qm31_digits_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.qm31_digits b = .ok (digits4 b) := by
  rw [aspis_r1_cost_probe.sampler.qm31_digits, SamplerWords.load_total]
  simp only [bind_ok]
  exact four_loop 4 _ _ 0#usize (by simp)

theorem low_digits_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.low_base_p_digits b =
      .ok (digits8 b, SamplerDecode.limb (remaining b) 0) := by
  rw [aspis_r1_cost_probe.sampler.low_base_p_digits, SamplerWords.low_loop_eq,
    SamplerWords.load_total]
  simp only [bind_ok]
  rw [eight_loop 8 _ _ 0#usize (by simp)]
  simp only [bind_ok, SamplerDecode.index8 _ 0#usize (by simp)]
  rfl

theorem digit4 (s : State) (j : Fin 4) :
    (SamplerDecode.limb4 (digits4 (bytesOf s)) j).val =
      (R0C.ModuloField.blockRank s).val / P^j.val % P := by
  have h := iterate_digit 4 0 j.val (SamplerWords.loaded (bytesOf s))
    (Array.repeat 4#usize 0#u32) (by omega) j.isLt (by simpa using j.isLt)
  simpa only [digits4, SamplerDecode.limb4, Nat.sub_zero, SamplerWords.loaded_rank] using h

theorem digit8 (s : State) (j : Fin 8) :
    (SamplerDecode.limb (digits8 (bytesOf s)) j).val =
      (R0C.ModuloField.blockRank s).val / P^j.val % P := by
  have h := iterate_digit 8 0 j.val (SamplerWords.loaded (bytesOf s))
    (Array.repeat 8#usize 0#u32) (by omega) j.isLt (by simpa using j.isLt)
  simpa only [digits8, SamplerDecode.limb, Nat.sub_zero, SamplerWords.loaded_rank] using h

theorem remaining_rank (s : State) : prefixValue (remaining (bytesOf s)) 8 =
    (R0C.ModuloField.blockRank s).val / P^8 := by
  rw [remaining, iterate_rank, SamplerWords.loaded_rank]

theorem low_digit (n m j : Nat) (hj : j < m) :
    (n % P^m / P^j) % P = n / P^j % P := by
  have he : P^m = P^j * P^(m-j) := by rw [←pow_add]; congr 1; omega
  rw [he, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  refine ⟨P^(m-j-1), ?_⟩
  rw [←pow_succ']
  congr 1
  omega

def raw4 (ds : Digits4) : aspis_core.field.QM31 :=
  ⟨⟨SamplerDecode.limb4 ds 0, SamplerDecode.limb4 ds 1⟩,
    ⟨SamplerDecode.limb4 ds 2, SamplerDecode.limb4 ds 3⟩⟩

theorem qm31_sample_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.qm31_sample b = .ok (raw4 (digits4 b)) := by
  simp only [aspis_r1_cost_probe.sampler.qm31_sample, qm31_digits_total, bind_ok,
    SamplerDecode.index4 _ 0#usize (by simp), SamplerDecode.index4 _ 1#usize (by simp),
    SamplerDecode.index4 _ 2#usize (by simp), SamplerDecode.index4 _ 3#usize (by simp),
    aspis_core.field.CM31.new]
  rfl

theorem qm31_sample_canon (s : State) : CanonQM31 (raw4 (digits4 (bytesOf s))) := by
  have hc (j : Fin 4) : CanonM31 (SamplerDecode.limb4 (digits4 (bytesOf s)) j) := by
    unfold CanonM31
    rw [digit4]
    exact Nat.mod_lt _ (by decide)
  exact ⟨⟨hc 0,hc 1⟩,⟨hc 2,hc 3⟩⟩

/-- Equality to the existing selected QM31 positional sampler, on every block. -/
theorem qm31_sample_model (s : State) :
    absQM31 (raw4 (digits4 (bytesOf s))) = R0P.SemSource.qm31Sample s := by
  change decode4 _ _ _ _ = _
  dsimp only [raw4]
  rw [digit4, digit4, digit4, digit4]
  change decode4 _ _ _ _ = decode4
    ((_ % P^4 / P^0) % P) ((_ % P^4 / P^1) % P)
    ((_ % P^4 / P^2) % P) ((_ % P^4 / P^3) % P)
  rw [low_digit _ 4 0 (by omega), low_digit _ 4 1 (by omega),
    low_digit _ 4 2 (by omega), low_digit _ 4 3 (by omega)]
  rfl

theorem qm31_sample_refines (s : State) :
    ∃ q, aspis_r1_cost_probe.sampler.qm31_sample (bytesOf s) = .ok q ∧
      CanonQM31 q ∧ absQM31 q = R0P.SemSource.qm31Sample s :=
  ⟨_, qm31_sample_total _, qm31_sample_canon s, qm31_sample_model s⟩

theorem ordinary_sample_model (s : State) :
    (do let q ← aspis_r1_cost_probe.sampler.ordinary_sample (bytesOf s)
        Result.ok (absE q)) = .ok (R0C.ModuloField.ordinary s) := by
  rw [SamplerDecode.ordinary_abstract_decode, low_digits_total]
  simp only [bind_ok]
  apply congrArg Result.ok
  rw [digit8, digit8, digit8, digit8, digit8, digit8, digit8, digit8]
  change (⟨decode4 _ _ _ _, decode4 _ _ _ _⟩ : AspisWideTower.WideExact) =
    ⟨decode4 ((_ % P^8 / P^0) % P) ((_ % P^8 / P^1) % P)
        ((_ % P^8 / P^2) % P) ((_ % P^8 / P^3) % P),
      decode4 ((_ % P^8 / P^4) % P) ((_ % P^8 / P^5) % P)
        ((_ % P^8 / P^6) % P) ((_ % P^8 / P^7) % P)⟩
  rw [low_digit _ 8 0 (by omega), low_digit _ 8 1 (by omega),
    low_digit _ 8 2 (by omega), low_digit _ 8 3 (by omega),
    low_digit _ 8 4 (by omega), low_digit _ 8 5 (by omega),
    low_digit _ 8 6 (by omega), low_digit _ 8 7 (by omega)]
  rfl

#print axioms qm31_digits_total
#print axioms low_digits_total
#print axioms digit4
#print axioms digit8
#print axioms remaining_rank
#print axioms low_digit
#print axioms qm31_sample_total
#print axioms qm31_sample_canon
#print axioms qm31_sample_model
#print axioms qm31_sample_refines
#print axioms ordinary_sample_model
end AspisRefine.SamplerValues
