import GuardModelTables
import GuardModelWide
import TraceModelP
import EndLinkPivot

/-! AUTHORED MODEL BY SOURCE READING of c88da9f6fbd. No emitted/native routine
is attached. Definitions are mathematical public predicates; no bridge is proved
in this file. GUARD-MODEL-SOURCE.tsv records each authored/reused definition.
Physical rows are MSB first; padding/G4a balances coord 0; trace balances coord 1023.
The literal 1272-coordinate extension includes the 188 claim/extra coordinates.
The model uses inverses of chart matrices to express elimination residuals;
identification with sequential Rust elimination remains separately owed. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.FoldCoset PTOP.EndLink
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

abbrev Public (Ch : Type) := PTOP.SpecAttempt.Public QM31 WideE Ch 10 64 22

/-- The already specified MSB-first row convention. -/
abbrev physicalRow := PTOP.TraceModelP.physicalRow

def limb (x : QM31) (i : Fin 4) : M31 := ![x.re.re,x.re.im,x.im.re,x.im.im] i

def tower (i : Fin 4) : QM31 := ![1,⟨⟨0,1⟩,0⟩,wideU,⟨0,⟨0,1⟩⟩] i

def pair (x : WideE) (i : Fin 2) : QM31 := ![x.re,x.im] i

def embed (x : QM31) : WideE := algebraMap QM31 WideE x

def NonDegenerate {Ch : Type} (c : Public Ch) : Prop :=
  NonDegenerateValues c.kappa c.alpha0

/-- c.inactive excludes the model's dependent pivot. Source membership includes it. -/
def inactive {Ch : Type} (c : Public Ch) (r : Fin 1024) : Prop :=
  physicalRow r ∈ PTOP.LinkModelPivot.allInactive (physicalRow 0) c

/-- All base challenge-only functionals already specified, including S2 coefficient order. -/
def weightAt {Ch : Type} (c : Public Ch) (kind : Fin 7) (row : Fin 10 → Bool) : QM31 :=
  PTOP.LateRows.functionals c.order c.first
    (PTOP.LinkModelPivot.allInactive (physicalRow 0) c) c.alpha c.shift c.zx c.zy kind
      (Pi.single row 1)

def rawWeight {Ch : Type} (c : Public Ch) (kind : Fin 7) (r : Fin 1024) : QM31 :=
  weightAt c kind (physicalRow r)

/-- Trace raw: six four-limb functionals followed by 88 scalar query functionals. -/
def raw {Ch : Type} (c : Public Ch) (r : Fin 1024) (k : Fin 112) : M31 :=
  if h : k.val < 24 then
    limb (rawWeight c ⟨1+k.val/4,by omega⟩ r) ⟨k.val%4,by omega⟩
  else
    let q : Fin 22 := ⟨(k.val-24)/4,by omega⟩
    let s : Fin 4 := ⟨(k.val-24)%4,by omega⟩
    limb ((PTOP.LateRows.fibreL (c.cx q) (c.cy q))
      (PTOP.LateRows.coefficient c.order (Pi.single (physicalRow r) 1)) s) 0

def balancedRaw {Ch : Type} (c : Public Ch) (pivot r : Fin 1024) : Fin 112 → M31 :=
  if inactive c r then raw c r - raw c pivot else raw c r

def privateRows : List (Fin 1024) := (List.finRange 1024).filter (fun r => r.val < 1023)

def eligibleRows (lane : Fin 16) : List (Fin 1024) :=
  privateRows.filter (fun r => PTOP.TraceLinkP.eligible r.val lane.val)

/-- Mathematical rank version of guard_covered, retaining the lazy full-width branch. -/
def covered {Ch : Type} (c : Public Ch) (n : Nat) (hn : n ≤ 112) : Prop :=
  ∀ lane : Fin 16,
    let project := fun r (k : Fin n) => balancedRaw c 1023 r (Fin.castLE hn k)
    let rl := (searchColumns ((eligibleRows lane).map project)).rank
    let rp := (searchColumns (privateRows.map project)).rank
    rl = n ∨ rl = rp

def traceGuard {Ch : Type} (c : Public Ch) : Prop := covered c 112 le_rfl

def early16 {Ch : Type} (c : Public Ch) : Prop := covered c 16 (by omega)

/-- S2 digit permutation, in coefficient-to-physical direction. -/
def tau (j : Nat) : Nat :=
  ∑ d : Fin 5, (j / 4^d.val % 4) * 4^((![3,4,2,0,1] : Fin 5 → Nat) d)

def bit (row j : Nat) : Bool := row.testBit (9-j)

def semanticWeight (lane j : Nat) : QM31 :=
  (3+22*j+if lane=27 then 16*(17+8*j) else 0 : Nat)

def exponent (lane : Nat) : Nat :=
  if lane=27 then 26 else ([1,3,5,7,9,11,15,17,19,21] : List Nat).getD (lane-16) 0

def semanticTower (lane : Nat) : QM31 :=
  if lane=27 then 1 else tower ⟨(lane-16)%4,by omega⟩

def semanticLinear {Ch : Type} (c : Public Ch) (lane row round : Nat) : QM31 :=
  ∑ j : Fin 10, if j.val < round then c.alpha j * semanticWeight lane j.val
    else if round < j.val ∧ bit row j.val then semanticWeight lane j.val else 0

/-- Coefficient formula for (a+bX)^e, plus the G constant when k=0. -/
def polyCoefficient {Ch : Type} (c : Public Ch) (lane row round k : Nat) : QM31 :=
  (if k ≤ exponent lane then
    (Nat.choose (exponent lane) k : QM31) *
      semanticLinear c lane row round ^ (exponent lane-k) * semanticWeight lane round ^ k
    else 0) + if lane=27 ∧ k=0 then 1 else 0

def semanticPrefix {Ch : Type} (c : Public Ch) (row round : Nat) : QM31 :=
  ∏ j : Fin 10, if j.val < round then
    (if bit row j.val then c.alpha j else 1-c.alpha j) else 1

/-- The 271 K coordinates: initial sum, then 27 nonconstant coefficients per round. -/
def semantics {Ch : Type} (c : Public Ch) (lane row : Nat) (coord : Fin 271) : QM31 :=
  if lane=28 then
    ∑ j : Fin 56, if tau j.val = row then
      let k := j.val%28
      let i := 8+j.val/28
      if coord.val=0 then (if k=0 then 1024 else 512)
      else if 0<k ∧ coord.val=1+27*i+k-1 then (if i=8 then 2 else 1) else 0
    else 0
  else if coord.val=0 then
    ((∑ j : Fin 10, if bit row j.val then semanticWeight lane j.val else 0)^exponent lane +
      if lane=27 then 1 else 0) * semanticTower lane
  else
    let round := (coord.val-1)/27
    let k := (coord.val-1)%27+1
    semanticPrefix c row round * semanticTower lane *
      ((if bit row round then 0 else polyCoefficient c lane row round k) +
       (if bit row round then polyCoefficient c lane row round (k-1)
        else -polyCoefficient c lane row round (k-1)))

def balancedSemantics {Ch : Type} (c : Public Ch) (lane : Nat) (row : Fin 1024) : Fin 271 → QM31 :=
  if inactive c row then semantics c lane row.val - semantics c lane 0
  else semantics c lane row.val

/-- Packed coverage direction is (physical lane, physical row, tower limb). -/
def coverageCell (j : Fin 1272) : Nat × Fin 1024 × Fin 4 :=
  let p := Tables.coverage.getD j.val 0
  (p/4096,⟨p/4%1024,by omega⟩,⟨p%4,by omega⟩)

/-- Claim/extra extension: 11 lanes with 16 limbs, then D with 12 limbs. -/
def coverageColumn {Ch : Type} (c : Public Ch) (j : Fin 1272) (coord : Fin 1272) : M31 :=
  let (lane,row,beta) := coverageCell j
  if h : coord.val < 1084 then
    limb (balancedSemantics c lane row ⟨coord.val/4,by omega⟩ * tower beta) ⟨coord.val%4,by omega⟩
  else
    let offset := 1084+16*(if lane<26 then lane-16 else lane-17)
    if offset ≤ coord.val ∧ coord.val < offset+(if lane=28 then 12 else 16) then
      let kind : Fin 7 := ⟨1+(coord.val-offset)/4%4,by omega⟩
      let v := rawWeight c kind row - if inactive c row then rawWeight c kind 0 else 0
      limb (v * tower beta) ⟨(coord.val-offset)%4,by omega⟩
    else 0

/-- Mathematical 1272-coordinate guard3 schedule; separate from the early16 trace guard. -/
def earlySearch {Ch : Type} (c : Public Ch) : Prop :=
  inactive c 0 ∧ scheduledChart (coverageColumn c)

def ownRows (j : Fin 112) : Fin 1024 := ⟨Tables.own.getD j.val 0 % 1024,by omega⟩
def paddingRows (j : Fin 94) : Fin 1024 := ⟨Tables.padding.getD j.val 0 % 1024,by omega⟩
def semanticCell (j : Fin 1080) : Fin 10 × Fin 1024 :=
  let p := Tables.semantic.getD j.val 0
  (⟨p/1024%10,by omega⟩,⟨p%1024,by omega⟩)

def ownK {Ch : Type} (c : Public Ch) (row : Fin 1024) (j : Fin 94) : QM31 :=
  let v := balancedRaw c 0 row
  if h : j.val<6 then
    ⟨⟨v ⟨4*j.val,by omega⟩,v ⟨4*j.val+1,by omega⟩⟩,
     ⟨v ⟨4*j.val+2,by omega⟩,v ⟨4*j.val+3,by omega⟩⟩⟩
  else algebraMap M31 QM31 (v ⟨j.val+18,by omega⟩)

def gammaDet {Ch : Type} (c : Public Ch) : QM31 :=
  (c.gamma^27).re*(c.gamma^28).im-(c.gamma^27).im*(c.gamma^28).re

def compensation {Ch : Type} (c : Public Ch) (lane : Fin 10) : QM31 × QM31 :=
  let z := c.gamma^(16+lane.val)
  ((z.re*(c.gamma^28).im-z.im*(c.gamma^28).re)/gammaDet c,
   ((c.gamma^27).re*z.im-(c.gamma^27).im*z.re)/gammaDet c)

def compensated {Ch : Type} (c : Public Ch) (lane : Fin 10) (row : Fin 1024) : Fin 1084 → M31 :=
  let (a,b) := compensation c lane
  fun k => limb (balancedSemantics c (16+lane.val) row ⟨k.val/4,by omega⟩ -
    a * balancedSemantics c 27 row ⟨k.val/4,by omega⟩ -
    b * balancedSemantics c 28 row ⟨k.val/4,by omega⟩) ⟨k.val%4,by omega⟩

/-- Matrix inverse expression of the tested local own chart's elimination. -/
def ownMatrix {Ch : Type} (c : Public Ch) : Matrix (Fin 112) (Fin 112) M31 :=
  fun i j => balancedRaw c 0 (ownRows j) i

def semanticResidual {Ch : Type} (c : Public Ch) (j : Fin 1080) : Fin 1084 → M31 :=
  let (lane,row) := semanticCell j
  let coeff := (ownMatrix c)⁻¹.mulVec (balancedRaw c 0 row)
  compensated c lane row - ∑ i : Fin 112, coeff i • compensated c lane (ownRows i)

/-- The already specified seven-weight public polynomial, coord a physical coefficient. -/
def publicWeight {Ch : Type} (c : Public Ch) (j : Fin 1024) : WideE :=
  ∑ kind : Fin 7, c.kappa^kind.val * embed (weightAt c kind (c.order j))

/-- Four-point fold uses PERM=[0,3,2,1] and quarter. -/
def foldedWeight {Ch : Type} (c : Public Ch) (j : Fin 256) : WideE :=
  ∑ t : Fin 4, publicWeight c ⟨4*j.val+t.val,by omega⟩ *
    c.alpha0^((![0,3,2,1] : Fin 4 → Nat) t) / 4

def tailColumn {Ch : Type} (c : Public Ch) (j : Fin 1024) (k : Fin 21) : WideE :=
  let row := c.order j
  if k.val=0 then embed (weightAt c 0 row)
  else if h : k.val<7 then embed (weightAt c ⟨k.val,by omega⟩ row)
  else if k.val<14 then
    ∑ t : Fin 4, if k.val=7+j.val%4+((![0,3,2,1] : Fin 4 → Nat) t) then
      publicWeight c ⟨4*(j.val/4)+t.val,by omega⟩ / 4 else 0
  else ∑ t : Fin 4, if k.val=14+(j.val/4)%4+((![0,3,2,1] : Fin 4 → Nat) t) then
      foldedWeight c ⟨4*(j.val/16)+t.val,by omega⟩ * c.alpha0^(j.val%4) / 4 else 0

/-- Original interpolation basis, with the public node transported to its M31 limb. -/
def interpolation {Ch : Type} (c : Public Ch) (family : Fin 2) (d : Nat) (q : Fin 22) : M31 :=
  let node := if family=0 then c.node (c.queries q) else c.node (4*(c.queries q/4))
  limb node.re 0 |> fun x => lineBasis (if family=0 then d else 4*d) x

def familyTail {Ch : Type} (c : Public Ch) (family : Fin 2) (channel : Fin 3) (d : Nat) : Fin 21 → WideE :=
  let ch := channel.val+1
  let scale := (if family=0 then c.alpha0 else c.alpha1)^ch
  let coord := if family=0 then 4*d+ch else 16*d+4*ch
  let dep := if family=0 then 4*d else 16*d
  fun k => tailColumn c ⟨coord%1024,by omega⟩ k - scale * tailColumn c ⟨dep%1024,by omega⟩ k

def interpolationMatrix {Ch : Type} (c : Public Ch) (family : Fin 2) : Matrix (Fin 22) (Fin 22) M31 :=
  fun q d => interpolation c family d.val q

def reducedTail {Ch : Type} (c : Public Ch) (family : Fin 2) (channel : Fin 3) (d : Nat) : Fin 21 → WideE :=
  let coeff := (interpolationMatrix c family)⁻¹.mulVec (interpolation c family d)
  familyTail c family channel d - ∑ i : Fin 22,
    (algebraMap M31 WideE (coeff i)) • familyTail c family channel i.val

/-- Concrete challenge-indexed guard matrices; no arbitrary matrix callback. -/
def matrices {Ch : Type} (c : Public Ch) : GuardMatrices M31 QM31 WideE where
  inactive r := decide (inactive c r)
  paddingRows := paddingRows
  padding j := ownK c (paddingRows j)
  semanticLane j := (semanticCell j).1
  own _ j := balancedRaw c 0 (ownRows j)
  gamma27 := pair (c.gamma^27)
  gamma28 := pair (c.gamma^28)
  residuals := semanticResidual c
  interpolation family d := interpolation c family d.val
  tails0 channel d := reducedTail c 0 channel (22+d.val)
  tails1 channel d := reducedTail c 1 channel (22+d.val)

/-- Reuses the existing row-zero G4aAt and G4b..G4e predicates. -/
def guard4 {Ch : Type} (c : Public Ch) : Prop := PTOP.EndLinkPivot.Guard4PassAt 0 (matrices c)

/-- Definition-only target on the public datum consumed by the model self-check.
The source layout datum g is kept explicit, exactly as in instance23. -/
def ModelTarget {Ch : Type} (g c : Public Ch) (base : Subfield QM31) : Prop :=
  traceGuard c ∧ guard4 c ∧ NonDegenerate c →
    PTOP.TypedSpecPivot.specPassT (physicalRow 0) base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) g base
        (PTOP.TraceModelP.elig (physicalRow 0) g) (PTOP.TraceModelP.depR (physicalRow 0) g)) c
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) g base
        (PTOP.TraceModelP.elig (physicalRow 0) g) (PTOP.TraceModelP.depR (physicalRow 0) g))

end PTOP.GuardModel
