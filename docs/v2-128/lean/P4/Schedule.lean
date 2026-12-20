import P4.Blocks
import P4.Scan
import P4.Transform

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO

/-- Independent coordinates of a single grouped read. -/
structure Stream where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [nx : Nonempty X]
  [ny : Nonempty Y]
  count : ℕ
  draw : X → Option Y
  a : ℚ
  law : ∀ y, prob (event fun x => draw x = some y) ≤ a

attribute [instance] Stream.fx Stream.fy Stream.nx Stream.ny

def inflation (t : Stream) : ℚ := (t.a * Fintype.card t.Y)^t.count

theorem stream_density (t : Stream) {Z : Type} [Fintype Z]
    (decode : (Fin t.count → t.Y) ≃ Z) :
    Density (pack t.draw decode) (inflation t) := by
  intro z
  apply (packed t.draw decode t.law z).trans
  rw [inflation, ← Fintype.card_congr decode, Fintype.card_pi_const, Nat.cast_pow,
    mul_pow, mul_div_cancel_right₀ _ (by positivity)]

variable (schedule : Test → Stream) (s : Test → Stage)
abbrev Raw := ∀ i, Fin (schedule i).count → (schedule i).X
abbrev Packing := ∀ i, (Fin (schedule i).count → (schedule i).Y) ≃ (s i).coins
def grouped (decode : Packing schedule s) : Sampler s (Raw schedule) :=
  fun i x => pack (schedule i).draw (decode i) (x i)

theorem grouped_density (decode : Packing schedule s) (i : Test) :
    Density (grouped schedule s decode i) (inflation (schedule i)) := by
  intro z
  let e := Equiv.piSplitAt i (fun j => Fin (schedule j).count → (schedule j).X)
  have h := sections e (fun _ => event fun x =>
    pack (schedule i).draw (decode i) x = some z)
    (fun _ => stream_density (schedule i) (decode i) z)
  apply le_trans _ h
  apply prob_mono
  intro x hx
  rw [occurs] at hx ⊢
  rw [occurs]
  exact hx

abbrev orderF := Fintype.card F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

theorem f_size : (orderF : ℚ) = base^5 := by
  unfold orderF
  rw [← Nat.card_eq_fintype_card, card_f, p, Nat.cast_pow, Nat.cast_sub (by decide),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rfl

variable (e : Fin orderF ≃ F)

def fieldStream (n : ℕ) : Stream where
  X := Digest
  Y := F
  count := n
  draw x := some (reduce e x)
  a := atom
  law y := by simpa only [Option.some.injEq] using reduction e f_size y

def circleStream : Stream where
  X := Fin 16 → Digest
  Y := Outside Record.excluded
  count := 3
  draw := outsideDraw Record.excluded (reduce e) 16
  a := accepted
  law := outside_mass Record.excluded (reduce e) (reduction e f_size)
    (by rw [Record.excluded_size,p,Nat.cast_sub (by decide),Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one]; rfl) 16

def queryStream : Stream where
  X := Fin 64 → Line₁
  Y := Sample
  count := 1
  draw := chooseSet
  a := 1 / Fintype.card Sample
  law := scan_density

def v2 : Test → Stream
  | .copy => fieldStream e 4
  | .equality | .masked => fieldStream e 10
  | .finalRounds => fieldStream e 6
  | .affineBatch => fieldStream e 58
  | .fold₀ | .fold₁ => fieldStream e 2
  | .ood => circleStream e
  | .queries => queryStream
  | _ => fieldStream e 1

variable (D : IOP.Geometry M F G)
local notation "S" => IOP.Game D Record.excluded

theorem encodable : Nonempty (Packing (v2 e) S) := by
  have h : Nat.card G = Nat.card F ^ 2 := by
    rw [field_tower.2, card_f, ← pow_mul]
  refine ⟨fun i => Fintype.equivOfCardEq ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  cases i <;> simp only [v2,fieldStream,circleStream,queryStream,IOP.Game,stage,
    Triple,Coeff,Nat.card_prod,Nat.card_fun,Nat.card_fin,pow_one,h] <;> ring

def factor : ℚ := max (max 1 ((atom * base^5)^58)) ((accepted * (base^5 - base))^3)

theorem limits (i : Test) : inflation (v2 e i) ≤ factor := by
  have fld (n : ℕ) (hn : n ≤ 58) : inflation (fieldStream e n) ≤ factor := by
    change (atom * (orderF : ℚ))^n ≤ _
    rw [f_size]
    unfold factor
    refine le_trans ?_ (le_max_left _ _)
    rcases le_total 1 (atom * base^5) with h|h
    · exact (pow_le_pow_right₀ h hn).trans (le_max_right _ _)
    · have hb := (by norm_num : (0:ℚ) ≤ 200).trans base_lower
      exact (pow_le_one₀ (mul_nonneg atom_nonneg (by positivity)) h).trans (le_max_left _ _)
  cases i <;> first | apply fld; decide | skip
  · unfold factor
    refine le_trans ?_ (le_max_right _ _)
    change (accepted * (Fintype.card (Outside Record.excluded) : ℚ))^3 ≤ _
    have h : Fintype.card (Outside Record.excluded) + Record.excluded.card = orderF := by
      unfold Outside
      rw [Fintype.card_subtype_compl,Fintype.card_coe]
      exact Nat.sub_add_cancel (card_le_univ _)
    have hc : (Fintype.card (Outside Record.excluded) : ℚ) + Record.excluded.card = orderF :=
      by exact_mod_cast h
    have ex : (Record.excluded.card : ℚ) = base := by
      rw [Record.excluded_size,p,Nat.cast_sub (by decide),Nat.cast_pow,Nat.cast_ofNat,
        Nat.cast_one]
      rfl
    rw [f_size,ex] at hc
    rw [show (Fintype.card (Outside Record.excluded) : ℚ) = base^5 - base from
      eq_sub_of_add_eq hc]
  · change (1 / (Fintype.card Sample : ℚ) * Fintype.card Sample)^1 ≤ _
    rw [pow_one,div_mul_cancel₀ _ (by positivity)]
    unfold factor
    exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem scheduled {P : Type} (layout : Layout M F G P) (order : IOP.Scan)
    (submit : Log P (Raw (v2 e)) → Submission D P (Raw (v2 e)) → Prop)
    (book : Book S P (Raw (v2 e))) (decode : Packing (v2 e) S)
    (C : IOP.Codes D) (restore : Restoration D layout submit (grouped (v2 e) S decode) book C)
    (bch : BCH25_Theorem_4_6 G) (policy : Policy P (Raw (v2 e))) (Q : ℕ) :
    prob (event fun w => win D layout order submit (run policy Q [] w)) ≤
      Q * (factor * readLimit) + J Q := by
  have h : 1 ≤ factor := by unfold factor; exact le_trans (le_max_left _ _) (le_max_left _ _)
  refine transform D layout order submit _ book C restore bch (fun _ => factor)
    (fun _ => zero_le_one.trans h) ?_ (fun i => mul_le_mul_of_nonneg_left
      (read_bound i) (zero_le_one.trans h)) policy Q
  intro i z
  exact (grouped_density (v2 e) S decode i z).trans
    (div_le_div_of_nonneg_right (limits e i) (Nat.cast_nonneg _))

#print axioms stream_density
#print axioms grouped_density
#print axioms f_size
#print axioms encodable
#print axioms limits
#print axioms scheduled
end V2.Sound.RO
