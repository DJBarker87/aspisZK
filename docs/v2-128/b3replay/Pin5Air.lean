import b3replay.Blob
import b3sound.HeaderCheck
import b3model.Base
import model.Bridge.Ordered
import GeomDec.ScaledLayout
import Cost2.Decode
import Batch

/-!
# V2-PIN-5 (Option B3) model verifier acceptance predicate

Defines the Option B3 AIR (`138` copy links from `V2.Sound.IOP.Payment.edgesB3`,
`213` active rows with rows `1018` and `1019` inactive and row `1017` collapsed
to `occB3`, `pair_leaf_compress_24` with tweak `0x41531006` and explicit
`st[22]` occupancy bit on blocks `4` and `33`, and zero `cm[9] != 0` sentinel
checks) paired with the PIN-5 wire header (`ASPIS5F5`, `...-fg5`).
-/

noncomputable section
namespace V2Model.B3Replay
open Polynomial Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.RO.Exchange.Strict.Run.Online
open V2.Sound.Geom V2.Sound.GeomDec V2.Sound.Concrete V2.Cost2 V2.Refine.Fwd8 V2.Refine.Fwd8.Pin3
open V2.Campaign
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Exact 64-block bitmask of Option B3 active rows (`build_copy_schedule_24_pin5().active_masks`). -/
def activeMasksB3 : List ℕ :=
  [6144, 6144, 6145, 0, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
   6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6144, 6145, 6144, 6145, 2049, 6144, 6145,
   2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
   6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145, 4097, 26214, 26214, 26214, 26214, 26214, 26214, 725]

def isActiveRowB3 (r : ℕ) : Bool :=
  ((activeMasksB3.getD (r / 16) 0) >>> (r % 16)) &&& 1 == 1

/-- Option B3 active/inactive predicate in S2 coefficient order (`213` active, `811` inactive):
rows `1018` and `1019` are inactive, row `1017` is active, and rows `427, 444, 492` are active. -/
def inactiveB3 (j : ℕ) : Bool :=
  !isActiveRowB3 (V2.ZK.Concrete.row j)

private def popcount16 (m : ℕ) : ℕ :=
  ((List.range 16).filter fun k => (m >>> k) &&& 1 == 1).length

private theorem activeCount_blocks : (activeMasksB3.map popcount16).sum = 213 := by decide

theorem activeMasksB3_len : activeMasksB3.length = 64 := by decide

theorem activeCountB3 :
    ((List.range 1024).filter fun r => isActiveRowB3 r).length = 213 := by
  have hblk (b : ℕ) (hb : b < 64) :
      ((List.range 16).filter fun l => isActiveRowB3 (16 * b + l)).length =
        popcount16 (activeMasksB3.getD b 0) := by
    unfold isActiveRowB3 popcount16
    congr 1
    refine List.filter_congr fun l hl => ?_
    have hlt : l < 16 := List.mem_range.mp hl
    rw [show (16 * b + l) / 16 = b by omega, show (16 * b + l) % 16 = l by omega]
  have hsplit : ∀ k : ℕ, k ≤ 64 →
      ((List.range (16 * k)).filter fun r => isActiveRowB3 r).length =
        ((List.range k).map fun b => popcount16 (activeMasksB3.getD b 0)).sum := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have htail : List.range (16 * k + 16) =
          List.range (16 * k) ++ (List.range 16).map (fun l => 16 * k + l) := List.range_add
      rw [show 16 * (k + 1) = 16 * k + 16 by omega, htail, List.filter_append,
        List.length_append, ih (by omega), show List.range (k + 1) = List.range k ++ [k] from List.range_succ,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1
      rw [List.filter_map, List.length_map]
      exact hblk k (by omega)
  have hsum : ((List.range 64).map fun b => popcount16 (activeMasksB3.getD b 0)).sum =
      (activeMasksB3.map popcount16).sum := by
    have hlen : activeMasksB3.length = 64 := activeMasksB3_len
    apply congrArg List.sum
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < activeMasksB3.length := by rw [hlen]; simp at hi1; exact hi1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [show (1024 : ℕ) = 16 * 64 by decide, hsplit 64 le_rfl, hsum, activeCount_blocks]

/-- Every endpoint of all `138` Option B3 copy links is marked active in `activeMasksB3`. -/
theorem edgesB3_endpoints_active :
    edgesB3.all (fun e => isActiveRowB3 e.src.r && isActiveRowB3 e.dst.r) = true := by
  decide

theorem row1017_activeB3 : isActiveRowB3 1017 = true := by decide
theorem row1018_inactiveB3 : isActiveRowB3 1018 = false := by decide
theorem row1019_inactiveB3 : isActiveRowB3 1019 = false := by decide

def activeAtB3 (x : Fin 10 → F) : F :=
  ∑ r : Fin 1024, if inactiveB3 (V2.ZK.Concrete.row r.val) then 0
    else selector x r.val

variable (s : Statement)

def atSlotB3 (x : Fin 10 → F) (a : Opening) (side : Edge → Endpoint)
    (j : ℕ) (z : F × F) : F × F :=
  let atRow := fun i : LinkB3 => selector x (side (edgeB3 i)).r
  let keys := univ.filter fun i : LinkB3 => (side (edgeB3 i)).slot = j
  let value := fun i : LinkB3 => (patternB3 (fun c _ => a 0 (baseCol c)) i (side (edgeB3 i))).eval z.1
  (z.2 - ∑ i ∈ keys, atRow i * value i,
   ∑ i ∈ keys, if enabledB3 s i then atRow i else 0)

def helperAtB3 (x : Fin 10 → F) (a : Opening) (z : F × F) (h : F) : F :=
  let u := atSlotB3 s x a Edge.src 0 z
  let v := atSlotB3 s x a Edge.src 1 z
  let w := atSlotB3 s x a Edge.dst 0 z
  let y := atSlotB3 s x a Edge.dst 1 z
  let pd := u.1 * v.1
  let cd := w.1 * y.1
  let pn := u.2 * v.1 + v.2 * u.1
  let cn := w.2 * y.1 + y.2 * w.1
  activeAtB3 x * (pd * cd * (pd * (h * cd + cn) - cd * pn))

def atPointB3 (z : Challenges F) (x : Fin 10 → F) (a : Opening) (j : Fin 33) : F :=
  let state := fun (b : Fin 4) (k : ℕ) => a b (baseCol ⟨k % 27, by omega⟩)
  if j.val < 7 then
    evaluatePoseidon24Quad (localSelector x) (block x) (state 0) (state 1) (state 2) j.val
  else if j.val < 31 then
    ∑ r : Fin 1024, selector x r.val *
      pack (paymentB3 s r.val (state 0) (state 1) (state 2)) (j.val - 7)
  else if j.val = 31 then helperAtB3 s x a z.1 (a 0 27)
  else helperAtB3 s x a z.2 (a 0 28)

def terminalAtB3 (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu eta : F)
    (x : Fin 10 → F) (a : Opening) : F :=
  let eq := ∏ i, ((1 - y i) * (1 - x i) + y i * x i)
  let comp := (ofFn 33 (atPointB3 s z x a)).eval theta
  a 3 29 + eta * (eq * comp + (mu + mu ^ 2 * (1 - activeAtB3 x)) * (a 0 27 + mu ^ 2 * a 0 28))

def slotsB3 (a : BaseTrace) (r : ℕ) (side : Edge → Endpoint) (j : ℕ)
    (z : F × F) : F × F :=
  let keys := univ.filter fun i : LinkB3 =>
    (side (edgeB3 i)).r = r ∧ (side (edgeB3 i)).slot = j
  (z.2 - ∑ i ∈ keys, (patternB3 a i (side (edgeB3 i))).eval z.1,
   ∑ i ∈ keys, if enabledB3 s i then 1 else 0)

def copyLaneB3 (a : BaseTrace) (r : ℕ) (z : F × F) (h : F) : F :=
  let u := slotsB3 s a r Edge.src 0 z
  let v := slotsB3 s a r Edge.src 1 z
  let w := slotsB3 s a r Edge.dst 0 z
  let y := slotsB3 s a r Edge.dst 1 z
  let pd := u.1 * v.1
  let cd := w.1 * y.1
  let pn := u.2 * v.1 + v.2 * u.1
  let cn := w.2 * y.1 + y.2 * w.1
  pd * cd * (pd * (h * cd + cn) - cd * pn)

def rowsB3 (z : Challenges F) (t : IOP.Trace F) (i : IOP.Row) (j : Fin 33) : F :=
  if h : j.val < 31 then lanesB3 s (base t) (perm.symm i) ⟨j.val,h⟩
  else if inactiveB3 (number i) then 0
  else if j.val = 31 then copyLaneB3 s (base t) (number (perm.symm i)) z.1 (t 27 i)
  else copyLaneB3 s (base t) (number (perm.symm i)) z.2 (t 28 i)

def sumsB3 (t : IOP.Trace F) (j : Fin 4) : F :=
  ∑ i, if j.val % 2 = 0 ∨ inactiveB3 (number i) then
    t (if j.val < 2 then 27 else 28) i else 0

variable (D : Geometry M F G)

def completeAirB3 : Air F G where
  terminal := terminalAtB3 s
  weight := pointWeights D
  inactive i := if inactiveB3 (number i).val then 1 else 0
  finalEval := Cube.evaluate 6
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows := rowsB3 s
  sums := sumsB3
  maskTotal := maskTotal
  link := differenceB3 s

attribute [local irreducible] lanesB3 perm in
theorem layoutB3 : RowLayout D (completeAirB3 s D) perm (baseB3 s D) := by
  constructor
  · intro z t a h i j
    have eq : base t = liftTrace D a := funext fun k => funext (h k)
    simp only [baseB3, Payment.order, completeAirB3, rowsB3, Fin.val_castLE,
      dite_eq_left j.isLt, eq, Equiv.symm_apply_apply]
  · intro a
    simp only [baseB3, Payment.order, completeAirB3]

#print axioms layoutB3

local notation "mB3" => Record.excluded

/-- PIN-5 (Option B3) scan-ordered online acceptance predicate:
uses the PIN-5 header (`ASPIS5F5`, `...-fg5`) via `parseProof` and `Run.Recorded`,
and verifies `completeAirB3` (`138` links, `213` active rows, `occB3`, `pair_leaf_compress_24`)
with zero `cm[9] != 0` sentinel restriction. -/
def orderedAcceptedB3 {Q : ℕ} (e : Fin orderF ≃ F)
    (packing : Packing (v2 e) (Game D mB3)) (L : ScaledLayout M F G Bytes)
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Run.Recorded t e l)
    (success : ∀ i, (Run.Online.readCoins e D packing t log i).isSome)
    (leaves : Leaves Bytes) (p : Payment.Public) (env : Run.Envelope)
    (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁) : Prop :=
  let r := Run.Online.attempt e D packing t log success leaves
  let c := scaledClaim D L t r
  parseProof t (Run.script log) x claims stops (Run.publicBytes p env) ≠ none ∧
  traceScanTuple e t (Run.script log .queries 0).pos = some ord ∧
  (∃ perm c₁ c₂ v, Run.Nodes D t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D mB3 c.messages r.w ∧
  readG claims 1 = orderedQueryClaim D mB3 c.messages r.w ord ∧
  OrderedAccept D (completeAirB3 p.toStatement D) mB3 (scaledFill L c.messages leaves) r.w ord

/-- Complete V2-PIN-5 model-verifier acceptance predicate for an offer `a` on trace `t`.
Unlike PIN-4 `V2.Campaign.Pin3.accepts`, there are no `NonEmptySentinel` checks. -/
def acceptsB3 (Q : ℕ) (z : Exchange.Trace) (a : Offer) : Prop :=
  Payment.validPublic a.pay ∧
  ∃ (l : List (Fin Q)) (log : Run.Recorded z v2EquivF_comp l)
    (success : ∀ i, (Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp z log i).isSome)
    (leaves : Leaves Bytes),
    orderedAcceptedB3 v2Geometry v2EquivF_comp v2Packing_comp v2ScaledLayout
      z log success leaves a.pay a.env a.proof a.claims a.counters a.order

#print axioms activeCountB3
#print axioms edgesB3_endpoints_active
#print axioms row1017_activeB3
#print axioms row1018_inactiveB3
#print axioms row1019_inactiveB3
end V2Model.B3Replay
