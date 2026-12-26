import RedirectReduction

noncomputable section
namespace V2.Redirect2
open V2.Redirect V2.Campaign V2.Cost2.Security V2.Sound V2.Sound.IOP V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Key := Payment.Digest
abbrev Keys (h : ℕ) := Fin h → Key
abbrev Answers (k : ℕ) := Fin k → Option Input20

/-- Public schedule fixed independently of the secret keys. Repetition of a
key index or salt is allowed. All m salts are available to the algorithm. -/
structure Schedule (h m : ℕ) where
  idx : Fin m → Fin h
  salt : Fin m → Key

structure Public (h m : ℕ) where
  pk : Fin h → Key
  serial : Fin m → Payment.Digest

variable {h m k : ℕ} {Ω : Type}

def owner (x : Key) : Key :=
  let init : StateM := fun i => if i = 14 then 0x41530001 else if i = 15 then 10 else 0
  let msg : StateM := fun i => if hi : i < 10 then x ⟨i,hi⟩ else 0
  fun i => blockState init msg 11 i.val

def input (d : Schedule h m) (x : Keys h) (j : Fin m) : Input20 :=
  fun i => if hi : i.val < 10 then x (d.idx j) ⟨i.val,hi⟩ else d.salt j ⟨i.val-10,by omega⟩

def publish (d : Schedule h m) (x : Keys h) : Public h m :=
  ⟨fun i => owner (x i), fun j => nf (input d x j)⟩

def keyPart (y : Input20) : Key := fun i => y ⟨i.val,by omega⟩

theorem keyPart_input (d : Schedule h m) (x : Keys h) (j : Fin m) :
    keyPart (input d x j) = x (d.idx j) := by
  funext i
  simp only [keyPart, input, i.isLt, ↓reduceDIte, Fin.eta]

/-- Uniform product law on h ten-word keys. The inner probability is over
independent algorithm coins, sampled once for the entire list of answers. -/
def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

theorem avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (sub : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => sub x) (Nat.cast_nonneg _)

theorem avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  have ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c ne

theorem avg_add {α : Type} [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, Finset.sum_add_distrib, add_div]
  rfl

/-- Wallet-entropy prerequisite for same-nullifier redirect resistance (not only
cross-nullifier theft): the h distinct wallet owner keys are drawn independently
and uniformly from `Key = Fin 10 → M` (equivalently, `keyLaw` equals the product
uniform distribution `V2.ZK.uniformOfFintype (Keys h)`), independent of the public
schedule `d` and attacker auxiliary state. Reusing one owner key across multiple
notes with distinct salts is permitted by `Schedule.idx`; the independence
requirement applies across the h distinct keys. Without this premise, `avg` over
`Keys h` does not equal the deployment key distribution in `V2.Redirect2.sound`
or `V2.Redirect2.destination`. -/
def WalletKeysIndependentUniform (keyLaw : PMF (Keys h)) : Prop :=
  keyLaw = V2.ZK.uniformOfFintype (Keys h)

/-- Joint experiment probability obtained by sampling the h wallet keys from
`keyLaw` and then executing `law x`. -/
def jointMass {β : Type} (keyLaw : PMF (Keys h))
    (law : Keys h → PMF β) (ev : Keys h → β → Prop) : ℝ :=
  mass (keyLaw.bind fun x => (law x).map fun y => (x, y)) (fun p => ev p.1 p.2)

theorem jointMass_eq_avg {β : Type} {keyLaw : PMF (Keys h)}
    (keys : WalletKeysIndependentUniform keyLaw)
    (law : Keys h → PMF β) (ev : Keys h → β → Prop) :
    jointMass keyLaw law ev = avg (fun x => mass (law x) (ev x)) := by
  unfold WalletKeysIndependentUniform at keys
  rw [jointMass, keys]
  unfold avg V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x : Keys h,
      (V2.ZK.uniformOfFintype (Keys h)) x *
        (((law x).map fun y => (x, y)).map (fun p => decide (ev p.1 p.2))) true =
      ((law x).map fun y => decide (ev x y)) true * (Fintype.card (Keys h) : ENNReal)⁻¹ := by
    intro x
    rw [V2.ZK.uniformOfFintype_apply, PMF.map_comp, mul_comm]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _), div_eq_mul_inv]

def guessed (x : Keys h) (a : Answers k) :=
  ∃ i y, a i = some y ∧ ∃ r, keyPart y = x r

def clash (d : Schedule h m) (x : Keys h) (a : Answers k) :=
  ∃ i y, a i = some y ∧ ∃ j, y ≠ input d x j ∧ nf y = nf (input d x j)

def ownerBound (t h m : ℕ) : ℚ :=
  if h + 2*m ≤ t ∧ (t : ℚ) < pM^10 then
    min 1 ((t : ℚ) * (h / (pM^10 - t) + ((h : ℚ) + m) / (pM^14 - t) +
      2*(m : ℚ) / (pM^24 - t - h - 2*m) + ((h : ℚ) + m) * pM^14 / (pM^24 - t)))
  else 1

def crBound (t : ℕ) : ℚ :=
  if (t : ℚ) < pM^10 then min 1 ((2 * (t.choose 2 : ℚ) + t) * (pM^14 / (pM^24 - t)))
  else 1

def openingBound (t h m : ℕ) : ℝ := min 1 ((ownerBound t h m : ℝ) + (crBound t : ℝ))

/-- External work judgement for a classical implementation of the given map.
Include setup, coins, preprocessing, all answers and their evaluation in both
games. The last argument bounds work on each input and tape. -/
abbrev Meter (h m k : ℕ) (Ω : Type) :=
  Schedule h m → PMF Ω → (Public h m → Ω → Answers k) → (Public h m → Ω → ℕ) → Prop

def within (meter : Meter h m k Ω) (d : Schedule h m) (μ : PMF Ω)
    (a : Public h m → Ω → Answers k) (t : ℕ) :=
  ∃ cost, meter d μ a cost ∧ ∀ p ω, cost p ω ≤ t

/-- Named multi-target preimage assumption for the fixed Plonky3 0.6.1
M31 Poseidon2-24 permutation (8 full and 22 partial rounds, exponent 5,
width 24, rate 14, capacity 10). The algorithm knows d (all key indices
and salts) and receives all h owner digests (domain 0x41530001, length 10)
and all m nullifiers (Redirect.nf, domain 0x41530002, length 20, absorbed
as 14 then 6 key-and-salt words). Success means recovering any sampled key.
Game conventions: Rogaway & Shrimpton (FSE 2004, https://eprint.iacr.org/2004/035);
permutation construction: Grassi, Khovratovich & Schofnegger (AFRICACRYPT 2023,
https://eprint.iacr.org/2023/323); sponge-mode ideal-permutation model: Bertoni,
Daemen, Peeters & Van Assche (EUROCRYPT 2008, LNCS 4965, pp. 181-197).
Scope: `ownerBound` (`179.16` bits at `Q = 2^96, h = m = 2^20, U = 3840 Q`)
is an ideal-permutation capacity extrapolation (`~288.4`-bit multi-target scale
for `c = 10` M31 words), beyond the cited generic definitions. Plonky3 0.6.1's
round numbers (`R_F = 8`, `R_P = 22`, width `24`, M31) target `128`-bit
security; under that design-level assumption Poseidon2 contributes at the
`128`-bit class, and the V2 redirect claim is `128`-bit class (as with the
SHA-256 birthday term), not above. -/
def OwnerNfPre (meter : Meter h m k Ω) : Prop :=
  ∀ d μ a t, within meter d μ a t →
    avg (fun x : Keys h => mass μ (fun ω => guessed x (a (publish d x) ω))) ≤
      (ownerBound t h m : ℝ)

/-- Nullifier CR from PROOF128.md, restricted to a pair from the two
lists. The reduction samples x itself and evaluates both lists, including
the honest inputs. See https://eprint.iacr.org/2023/323 for the permutation.
Scope: `crBound` (`91.50` bits at `Q = 2^96, U = 3840 Q`, `~155`-bit birthday
scale for `c = 10` M31 words) is an ideal-permutation capacity extrapolation.
Plonky3 0.6.1's round numbers (`R_F = 8`, `R_P = 22`, width `24`, M31) target
`128`-bit security; under that design-level assumption Poseidon2 contributes at
the `128`-bit class, and the V2 redirect claim is `128`-bit class (as with the
SHA-256 birthday term), not above. -/
def NullifierCR (meter : Meter h m k Ω) : Prop :=
  ∀ d μ a t, within meter d μ a t →
    avg (fun x : Keys h => mass μ (fun ω => clash d x (a (publish d x) ω))) ≤
      (crBound t : ℝ)

#print axioms keyPart_input
#print axioms avg_mono
#print axioms avg_const
#print axioms avg_add
#print axioms jointMass_eq_avg
end V2.Redirect2
