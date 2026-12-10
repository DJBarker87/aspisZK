import AspisPrivacyCertificate63n
import HvzkNoPole46
import HvzkNoPoleWr
import HvzkNoPole_62w23
import HvzkNoPole_62x1
import HvzkNoPole_62v5
import HvzkNoPole_62v6
import HvzkNoPole_62w22
import HvzkNoPole_62w24
import HvzkNoPole_63_65i
import HvzkNoPole_63_65o
import HvzkNoPole_63_65q
import HvzkNoPole_63g21
import HvzkNoPole_63_65r
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeStop45P
set_option autoImplicit false
set_option maxRecDepth 4096





/-- Pure arithmetic for the requested specialization. This does not assert
any game or sampler hypothesis. ADDED `nonkey_count_added`, `key_count_added`
are the PreAny inventory bounds; the Hit inventory uses k = 8. -/
theorem total190_distinct63_np (Q1 Q2 nk nr : Nat) (epsChk : ℚ)
    (nonkey_count_added : nk ≤ 264) (key_count_added : nr ≤ 8) :
    ((Q1 : ℚ) * ((28423216 : ℚ)+nk) / (2 : ℚ)^256 +
      (Q1 : ℚ)*nr / (2 : ℚ)^190) / delta190_63 +
    ((156044361 : ℚ)*((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190)) / delta190_63 +
    8*epsChk +
      (403939589679720 : ℚ)/(2 : ℚ)^256 ≤
    (Q1 : ℚ)/(2 : ℚ)^186 + ((Q2 : ℚ)+1256)/(2 : ℚ)^159 +
      1/(2 : ℚ)^200 + 8*epsChk := by
  have hn : (nk : ℚ) ≤ 264 := by exact_mod_cast nonkey_count_added
  have hr : (nr : ℚ) ≤ 8 := by exact_mod_cast key_count_added
  have base : ((28423216 : ℚ)+nk)/(2 : ℚ)^256+(nr : ℚ)/(2 : ℚ)^190 ≤
      (28423480 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190 := by
    exact add_le_add
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (div_le_div_of_nonneg_right hr (by positivity))
  have preCoeff : (((28423216 : ℚ)+nk)/(2 : ℚ)^256+(nr : ℚ)/(2 : ℚ)^190)/delta190_63 ≤
      1/(2 : ℚ)^186 :=
    (div_le_div_of_nonneg_right base (le_of_lt delta190_pos63)).trans (by norm_num [delta190_63])
  have pre : ((Q1 : ℚ)*((28423216 : ℚ)+nk)/(2 : ℚ)^256+(Q1 : ℚ)*nr/(2 : ℚ)^190)/delta190_63 ≤
      (Q1 : ℚ)/(2 : ℚ)^186 := by
    convert mul_le_mul_of_nonneg_left preCoeff (Nat.cast_nonneg Q1) using 1 <;> ring
  have hitCoeff : (156044361 : ℚ)*((28423472 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190)/delta190_63 ≤
      1/(2 : ℚ)^159 := by norm_num [delta190_63]
  have hit : ((156044361 : ℚ)*((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190))/delta190_63 ≤
      ((Q2 : ℚ)+1256)/(2 : ℚ)^159 := by
    convert mul_le_mul_of_nonneg_left hitCoeff (by positivity : 0 ≤ (Q2 : ℚ)+1256) using 1 <;> ring
  have model : (8 : ℚ)*((4096*fibre45 : Nat) : ℚ)/(2 : ℚ)^256 ≤ 1/(2 : ℚ)^108 := by
    norm_num [fibre45]
  have collision : (403939589679720 : ℚ)/(2 : ℚ)^256 ≤ 1/(2 : ℚ)^200 := by norm_num
  linarith

/-- The same numeric total holds without distinctness conditioning. -/
theorem total190_63_np (Q1 Q2 nk nr : Nat) (epsChk : ℚ)
    (nonkey_count_added : nk ≤ 264) (key_count_added : nr ≤ 8) :
    ((Q1 : ℚ) * ((28423216 : ℚ)+nk) / (2 : ℚ)^256 +
      (Q1 : ℚ)*nr / (2 : ℚ)^190) +
    ((156044361 : ℚ)*((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190)) +
    8*epsChk +
      (403939589679720 : ℚ)/(2 : ℚ)^256 ≤
    (Q1 : ℚ)/(2 : ℚ)^186 + ((Q2 : ℚ)+1256)/(2 : ℚ)^159 +
      1/(2 : ℚ)^200 + 8*epsChk := by
  let preE : ℚ := (Q1 : ℚ)*((28423216 : ℚ)+nk)/(2 : ℚ)^256+(Q1 : ℚ)*nr/(2 : ℚ)^190
  let hitE : ℚ := (156044361 : ℚ)*((Q2 : ℚ)+1256)*((28423472 : ℚ)/(2 : ℚ)^256+8/(2 : ℚ)^190)
  have hd : delta190_63 ≤ 1 := by norm_num [delta190_63]
  have pre0 : 0 ≤ preE := by dsimp [preE]; positivity
  have hit0 : 0 ≤ hitE := by dsimp [hitE]; positivity
  have preDiv : preE ≤ preE/delta190_63 := by
    apply (le_div_iff₀ delta190_pos63).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd pre0
  have hitDiv : hitE ≤ hitE/delta190_63 := by
    apply (le_div_iff₀ delta190_pos63).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hit0
  have bound := total190_distinct63_np Q1 Q2 nk nr epsChk nonkey_count_added key_count_added
  dsimp only [preE,hitE] at preDiv hitDiv
  linarith

#print axioms delta190_pos63
#print axioms total190_distinct63_np
#print axioms total190_63_np
end PTOP.AspisPrivacyCertificate62
