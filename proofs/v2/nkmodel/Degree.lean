import nkmodel.Copy
import P8.PaymentDegree

/-!
# Degree Bounds (`≤ 27`) and Complete Terminal AIR for the Split-Key Layout

Proves that adding Block 3 (`AUTH_DOMAIN`, length `10`), Block 0 (`OWNER_TWEAK`,
initial lanes `10..19` free), and link `138` (`row 59[0..9] → row 0[10..19]`)
preserves:
- payment constraint degree `≤ 20` (`paymentDNK`);
- LogUp copy helper degree `≤ 18` (`helperDNK`);
- batched row constraint degree `≤ 26` (`laneDNK`);
- total sumcheck summand individual degree `≤ 27` (`terminalDNK`, `individualNK`);
- sound extraction of the `139`-link indexed AIR predicate `AirNK` from any
  valid listed codeword outside the copy exception (`toAirNK`).
-/

noncomputable section
namespace V2.Sound.IOP.Payment.NKCopy

open Polynomial Finset V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Terminal AIR evaluation at an arbitrary point `x : Fin 10 → F` -/

def activeAtNK (x : Fin 10 → F) : F :=
  ∑ r : Fin 1024, if inactiveNK (V2.ZK.Concrete.row r.val) then 0 else selector x r.val

section TerminalDefs
variable (s : Statement)

def atSlotNK (x : Fin 10 → F) (a : Opening) (side : Edge → Endpoint)
    (j : ℕ) (z : F × F) : F × F :=
  let atRow := fun i => selector x (side (edgeNK i)).r
  let keys := univ.filter fun i : LinkNK => (side (edgeNK i)).slot = j
  let value := fun i => (patternNK (fun c _ => a 0 (baseCol c)) i (side (edgeNK i))).eval z.1
  (z.2 - ∑ i ∈ keys, atRow i * value i,
   ∑ i ∈ keys, if enabledNK s i then atRow i else 0)

def helperAtNK (x : Fin 10 → F) (a : Opening) (z : F × F) (h : F) : F :=
  let u := atSlotNK s x a Edge.src 0 z
  let v := atSlotNK s x a Edge.src 1 z
  let w := atSlotNK s x a Edge.dst 0 z
  let y := atSlotNK s x a Edge.dst 1 z
  let pd := u.1 * v.1
  let cd := w.1 * y.1
  let pn := u.2 * v.1 + v.2 * u.1
  let cn := w.2 * y.1 + y.2 * w.1
  activeAtNK x * (pd * cd * (pd * (h * cd + cn) - cd * pn))

def atPointNK (z : Challenges F) (x : Fin 10 → F) (a : Opening) (j : Fin 33) : F :=
  let state := fun (b : Fin 4) (k : ℕ) => a b (baseCol ⟨k % 27, by omega⟩)
  if j.val < 7 then
    evaluatePoseidon24Quad (localSelector x) (block x) (state 0) (state 1) (state 2) j.val
  else if j.val < 31 then
    ∑ r : Fin 1024, selector x r.val *
      pack (paymentNK s r.val (state 0) (state 1) (state 2)) (j.val - 7)
  else if j.val = 31 then helperAtNK s x a z.1 (a 0 27)
  else helperAtNK s x a z.2 (a 0 28)

def terminalAtNK (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu eta : F)
    (x : Fin 10 → F) (a : Opening) : F :=
  let eq := ∏ i, ((1 - y i) * (1 - x i) + y i * x i)
  let comp := (ofFn 33 (atPointNK s z x a)).eval theta
  a 3 29 + eta * (eq * comp + (mu + mu ^ 2 * (1 - activeAtNK x)) * (a 0 27 + mu ^ 2 * a 0 28))

def completeAirNK (D : Geometry M F G) : Air F G where
  terminal := terminalAtNK s
  weight := pointWeights D
  inactive i := if inactiveNK (number i).val then 1 else 0
  finalEval := Cube.evaluate 6
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows := rowsNK s
  sums := sumsNK
  maskTotal := maskTotal
  link := differenceNK s

theorem completeAirNK_eq_airNK (D : Geometry M F G) :
    airNK s (completeAirNK s D) = completeAirNK s D := rfl

end TerminalDefs

/-! ## 2. Degree bounds (`paymentDNK ≤ 20`, `helperDNK ≤ 18`, `laneDNK ≤ 26`, `terminalDNK ≤ 27`) -/

namespace Degree
open Payment.Degree

theorem occB3D {z : F → State} (a : Vector 10 z) (j : ℕ) :
    Degree 20 (fun t => occB3 (z t) j) := by
  unfold occB3
  exact branch _ ((a 0).mul ((a 0).sub (const 1)))
    (branch _ ((a 1).mul ((const 1).sub (a 0))) (const 0))

theorem initialDNK {z : F → State} (s : Statement) (b : ℕ) (a : Vector 10 z) (j : ℕ) :
    Degree 20 (fun t => initialNK s b (z t) j) := by
  have aa := widen a (by decide : 10 ≤ 20)
  unfold initialNK
  exact branch _
    (branch _ (const 0) ((aa j).sub (const _)))
    (branch _
      (branch _ (const 0) ((aa j).sub (const _)))
      (branch _ ((aa j).sub (const _)) (const 0)))

theorem paymentDNK {z y x : F → State} (s : Statement) (r : ℕ)
    (a : Vector 10 z) (b : Vector 10 y) (c : Vector 10 x) :
    Vector 20 (fun t => paymentNK s r (z t) (y t) (x t)) := by
  have aa := widen a (by decide : 10 ≤ 20)
  have pat (j) : Degree 20 (fun t => path (z t) (y t) j) :=
    branch _ ((a 0).mul ((a 0).sub (const 1)))
      (branch _ (((const 1).sub (a 0)).mul ((b _).sub (a _)))
        (branch _ ((a 0).mul ((b _).sub (a _))) (const 0)))
  have dig (k) : Degree 20 (fun t => digests s r (z t) k) := by
    unfold digests
    dsimp only
    repeat first | apply branch | apply add | apply sub | exact aa _ | exact const _
  have sc (k) : Degree 20 (fun t => scalar s r (z t) k) := by
    unfold scalar
    repeat first | apply branch | apply sub | exact aa _ | exact const _
  intro j
  dsimp only [paymentNK]
  apply branch
  · exact branch _ (occB3D a _) (branch _ (initialDNK s (r / 16) a _) (const 0))
  apply branch
  · exact branch _ ((aa _).sub (const _)) (branch _ (pat _) (const 0))
  apply branch
  · exact branch _ (amountD a b c _) (branch _ (conservationD s a b _) (const 0))
  split
  · exact dig _
  · exact sc _

variable (s : Statement) (r : Point) (i : Fin 10)
local notation "X₀" => fun t => Function.update r i t

theorem activeDNK : Degree 1 (fun t => activeAtNK (X₀ t)) :=
  Payment.Degree.sum _ fun j => branch _ (const 0) (sel r i j.val)

variable {a : F → Opening} (h : ∀ j, Degree 1 (fun t => a t 0 j))
include h

theorem patternDNK (j : LinkNK) (e : Endpoint) (z : F) :
    Degree 1 (fun t => (patternNK (fun c _ => a t 0 (baseCol c)) j e).eval z) := by
  simp only [patternNK, eval_add, eval_C, eval_mul, eval_X, eval_finsetSum, eval_pow, cell]
  exact (const _).add (scale _ (Payment.Degree.sum _ fun k => (h _).right _))

theorem slotDNK (side : Edge → Endpoint) (k : ℕ) (z : F × F) :
    Degree 2 (fun t => (atSlotNK s (X₀ t) (a t) side k z).1) ∧
    Degree 1 (fun t => (atSlotNK s (X₀ t) (a t) side k z).2) := by
  unfold atSlotNK
  exact ⟨(const _).sub (Payment.Degree.sum _ fun j => (sel r i _).mul (patternDNK h j _ _)),
    Payment.Degree.sum (univ.filter fun j : LinkNK => (side (edgeNK j)).slot = k)
      fun j => branch (enabledNK s j) (sel r i (side (edgeNK j)).r) (const 0)⟩

theorem helperDNK (z : F × F) (c : Col) :
    Degree 18 (fun t => helperAtNK s (X₀ t) (a t) z (a t 0 c)) := by
  have u := slotDNK s r i h Edge.src 0 z
  have v := slotDNK s r i h Edge.src 1 z
  have w := slotDNK s r i h Edge.dst 0 z
  have y := slotDNK s r i h Edge.dst 1 z
  have pd := u.1.mul v.1
  have cd := w.1.mul y.1
  have pn := (u.2.mul v.1).add (v.2.mul u.1)
  have cn := (w.2.mul y.1).add (y.2.mul w.1)
  exact (activeDNK r i).mul ((pd.mul cd).mul
    ((pd.mul (((h c).mul cd).add (cn.weaken (by decide)))).sub
      ((cd.mul pn).weaken (by decide))))

variable (hy : ∀ j, Degree 10 (fun t => a t 1 j)) (hx : ∀ j, Degree 1 (fun t => a t 2 j))
include hy hx

theorem laneDNK (z : Challenges F) (j : Fin 33) :
    Degree 26 (fun t => atPointNK s z (X₀ t) (a t) j) := by
  let state := fun (b : Fin 4) (t : F) (k : ℕ) => a t b (baseCol ⟨k % 27, by omega⟩)
  have hz : Vector 1 (state 0) := fun _ => h _
  have hs : Vector 10 (state 1) := fun _ => hy _
  have hf : Vector 1 (state 2) := fun _ => hx _
  unfold atPointNK
  apply branch
  · exact roundD r i hz hs hf _
  apply branch
  · apply Payment.Degree.sum
    intro k
    exact ((sel r i k.val).mul
      (packD (paymentDNK s k.val (widen hz (by decide)) hs (widen hf (by decide))) _)).weaken
        (by decide)
  exact branch _ ((helperDNK s r i h z.1 27).weaken (by decide : 18 ≤ 26))
    ((helperDNK s r i h z.2 28).weaken (by decide))

theorem terminalDNK (hm : Degree 27 (fun t => a t 3 29)) (z : Challenges F)
    (θ : F) (y : Point) (μ η : F) :
    Degree 27 (fun t => terminalAtNK s z θ y μ η (X₀ t) (a t)) := by
  have eq : Degree 1 (fun t => ∏ j, ((1 - y j) * (1 - X₀ t j) + y j * X₀ t j)) :=
    oneVariable id Function.injective_id i
      (fun j => (scale _ ((const 1).sub (atVar r i j))).add (scale _ (atVar r i j)))
      (fun _ _ => le_rfl)
  have u := (const μ).add (scale (μ ^ 2) ((const 1).sub (activeDNK r i)))
  have v := (h 27).add (scale (μ ^ 2) (h 28))
  exact hm.add (scale η ((eq.mul (batched θ (laneDNK s r i h hy hx z))).add
    ((u.mul v).weaken (by decide))))

end Degree

def summandNK (s : Statement) (t : Trace F) (z : Challenges F) (θ : F)
    (y : Point) (μ η : F) (x : Point) : F :=
  terminalAtNK s z θ y μ η x (openedAt t x)

/-- Individual degree bound `≤ 27` for the split-key sumcheck summand in every
coordinate `i : Fin 10`. -/
theorem individualNK (s : Statement) (t : Trace F) (z : Challenges F)
    (θ : F) (y : Point) (μ η : F) : Individual (summandNK s t z θ y μ η) :=
  fun r i => Degree.terminalDNK s r i (a := fun u => openedAt t (Function.update r i u))
    (Payment.Degree.stateD r i t 0 (by decide) (by decide)) (Payment.Degree.nextD r i t)
    (Payment.Degree.stateD r i t 2 (by decide) (by decide)) (Payment.Degree.maskD r i t) z θ y μ η

/-! ## 3. From a valid listed codeword to `AirNK` outside the copy exception -/

section ToAir
variable (s : Statement) (D : Geometry M F G)
local notation "m" => Record.excluded

/-- A witness in coefficient order with a listed codeword, valid row equations,
and the copy test outside the copy loss event. -/
structure CheckedNK (a : Witness M) where
  codes : Codes D
  messages : Messages M F G
  coins : Coins D m
  strategy : Strategy (Game D m)
  tuple : Tuple F
  same : liftTrace D a = trace D tuple
  read : (msg D m coins strategy .copy : Copies F) = copiesNK s D codes messages.base
  outside : ¬ lost m D.e D.nodes .copy (msg D m coins strategy .copy) (coins .copy)
  member : listed D messages tuple
  code : InCode D tuple
  rows : ValidRows D (completeAirNK s D) m coins tuple

/-- Soundness of the split-key LogUp check: outside the copy loss event, any valid
listed codeword satisfies the exact 139-link indexed AIR `AirNK`. -/
theorem toAirNK {a : Witness M} (c : CheckedNK s D a) :
    AirNK s D (unpermute perm a) := by
  let A := completeAirNK s D
  have test : CopyTestsNK D A m c.messages c.coins c.strategy (linksNK s) :=
    copyTestsNK s D A c.coins c.codes c.messages c.strategy c.read
  have valid : ValidRows D A m c.coins c.tuple := c.rows
  have h (i j) := V2.Sound.IOP.unpack (valid.1 i) j
  apply (exactAirNK s D _).mpr
  have lay : RowLayout D A perm (baseNK s D) := layoutNK s D A
  constructor
  · intro i j
    rw [lay.rows (c.coins .copy) (data D c.tuple) a
      (fun k r => (congrFun (congrFun c.same k) r).symm) i j]
    exact h _ _
  · rw [lay.copies, c.same]
    exact copy_linksNK s D A c.coins c.messages c.strategy test
      c.outside c.member c.code valid

end ToAir

#print axioms Degree.paymentDNK
#print axioms Degree.helperDNK
#print axioms Degree.laneDNK
#print axioms Degree.terminalDNK
#print axioms individualNK
#print axioms toAirNK
end V2.Sound.IOP.Payment.NKCopy
