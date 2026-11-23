import AspisRR214Comp
import AspisRRKS1End
import AspisRRSaltInventory
import AspisRRSalt4Code

/-! RR-SALT round 6, item 3 (data): the primitive-by-primitive form of the round 5 classification of the declarations that
`AspisRR.Round214.RR_end_N_comp` rests on.

For every project declaration (module name starting with `AspisRR`) reachable from the statement and
the proof term of `RR_end_N_comp`, the audit reports

* `code`: the STATEMENT of the declaration (for a definition: its type and its value) reaches, through
  project definitions, one of the constants that define the model's honest code and experiment:
  `genN`, `callCodeN`, `callRunsN`, `saltsN`, `sampleN`, `baseN`, `deriveN`, `inputsN`;
* `census`: the statement reaches one of the census constants `leaves`, `hiddenPerCall`,
  `guardsPerCall`, `firstReadsPerCall`, `traceLenPerCall`, `KK`, `Bc`, `Gc`, `Sc`, `Qc`, `QSc`, `QN`,
  `traceLenN`, or contains one of the numerals 262144, 262142, 262143, 262145, 524287, 524288;
* `lit`: the numerals of that list occurring directly in the declaration's own statement.

A proof term is traversed only to find the declarations it uses; it does not make a theorem
specific. A declaration with `code = 0` does not mention the honest code of `genN`. -/
set_option autoImplicit false
open Lean

namespace AspisRR.RoundSalt6Audit

def codeSeeds : List String :=
  ["genN", "callCodeN", "callRunsN", "saltsN", "sampleN", "baseN", "deriveN", "inputsN"]

def censusSeeds : List String :=
  ["leaves", "hiddenPerCall", "guardsPerCall", "firstReadsPerCall", "traceLenPerCall", "KK",
   "Bc", "Gc", "Sc", "Qc", "QSc", "QN", "traceLenN"]

def censusLits : List Nat := [262144, 262142, 262143, 262145, 524287, 524288]

def lastStr : Name → String
  | .str _ s => s
  | .num _ k => toString k
  | .anonymous => ""

def modOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def isProj (env : Environment) (n : Name) : Bool :=
  match modOf env n with
  | some m => (m.toString.take 7) == "AspisRR"
  | none => false

def isSeedNs (n : Name) : Bool := (n.toString.take 8) == "AspisRR."

/-- numerals of `censusLits` occurring in an expression. -/
def litsOf (e : Expr) : List Nat :=
  let rec go : Expr → List Nat → List Nat
    | .lit (.natVal k), acc => if censusLits.contains k then k :: acc else acc
    | .app f a, acc => go a (go f acc)
    | .lam _ t b _, acc => go b (go t acc)
    | .forallE _ t b _, acc => go b (go t acc)
    | .letE _ t v b _, acc => go b (go v (go t acc))
    | .mdata _ b, acc => go b acc
    | .proj _ _ b, acc => go b acc
    | _, acc => acc
  go e []

/-- bit i (i < 8): reaches `codeSeeds[i]`; bit 8: reaches a census seed or numeral. -/
partial def reach (env : Environment) (c : Name) : StateM (NameMap Nat) Nat := do
  let mut own := 0
  if isSeedNs c then
    match codeSeeds.idxOf? (lastStr c) with
    | some i => own := own ||| (1 <<< i)
    | none => pure ()
  if isSeedNs c && censusSeeds.contains (lastStr c) then own := own ||| 256
  if own != 0 then return own
  if !isProj env c then return 0
  if let some b := (← get).find? c then return b
  modify (·.insert c 0)
  let some ci := env.find? c | return 0
  let mut ns := ci.type.getUsedConstants
  let mut lits := litsOf ci.type
  match ci with
  | .defnInfo d =>
    ns := ns ++ d.value.getUsedConstants
    lits := lits ++ litsOf d.value
  | _ => pure ()
  let mut r := if lits.isEmpty then 0 else 256
  for n in ns do
    r := r ||| (← reach env n)
  modify (·.insert c r)
  return r

def numAfter (s p : String) : Bool :=
  s.startsWith p && (s.drop p.length).all Char.isDigit && !(s.drop p.length).isEmpty

def auxComp (s : String) : Bool :=
  ["rec", "below", "brecOn", "casesOn", "noConfusion", "noConfusionType", "ibelow",
   "binductionOn", "inj", "injEq", "sizeOf_spec", "_unsafe_rec", "_sunfold", "_unfold",
   "ctorIdx"].contains s ||
  numAfter s "match_" || numAfter s "proof_" || numAfter s "eq_" || numAfter s "_cstage" ||
  numAfter s "_lambda_" || numAfter s "_closed_" || numAfter s "_elambda_" ||
  s.startsWith "_private" || s.startsWith "_spec_"

/-- `n` is an equation or unfolding lemma of one of the code seeds (`sampleN.eq_1`, `genN.eq_def`, ...). -/
def isUnfoldOfSeed (n : Name) : Bool :=
  isSeedNs n && codeSeeds.contains (lastStr n.getPrefix) &&
    (((lastStr n).startsWith "eq_") || lastStr n == "_unfold" || lastStr n == "eq_def")

def auxName (n : Name) : Bool := n.components.any fun c => auxComp (lastStr c)

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .recInfo _ => "rec"

open Meta in
def audit (root : Name) : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let mut ns := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants
    for n in ns do
      if isProj env n && !seen.contains n then stack := stack.push n
  let mut memo : NameMap Nat := {}
  let mut rows : Array (String × String × String × Nat × List Nat) := #[]
  for c in seen.toList do
    let some ci := env.find? c | continue
    if auxName c then continue
    let (r0, m) := (reach env c).run memo
    memo := m
    let unf := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.any isUnfoldOfSeed
      | none => false
    let r := if unf then r0 ||| 512 else r0
    let lits := (litsOf ci.type).eraseDups
    let md := (modOf env c).map toString |>.getD "?"
    rows := rows.push (md, c.toString, kindOf ci, r, lits)
  -- direct-use edges among declarations that reach a code seed
  let mut codeSet : NameSet := {}
  for c in seen.toList do
    if auxName c then continue
    let (r0, m) := (reach env c).run memo
    memo := m
    if r0 &&& 255 != 0 then codeSet := codeSet.insert c
  for c in codeSet.toList do
    let some ci := env.find? c | continue
    let mut ns := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants
    for d in ns.toList.eraseDups do
      if d != c && codeSet.contains d then IO.println s!"EDGE\t{c}\t{d}"
  let sorted := rows.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  IO.println s!"ROWS {sorted.size} CLOSURE {seen.size}"
  for (md, n, k, r, _) in sorted do
    IO.println s!"ROW\t{md}\t{n}\t{k}\t{r}"

#eval audit `AspisRR.Round214.RR_end_N_comp

end AspisRR.RoundSalt6Audit
