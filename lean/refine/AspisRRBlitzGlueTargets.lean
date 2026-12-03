import AspisRRRealReuseKS

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.MemoizedProgramLaw (eval)
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- Data specifying a possible call start. It contains no proposition or family. -/
structure CallStart (Public Request Q A Ctx SimStore Seed : Type) where
  context : Ctx
  request : Request
  statement : Public
  store : SimStore
  samplerCoins : Seed
  codeCoins : Seed
  oracle : Q → A
  state : OracleState Q A

section Generic
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

def callPatch (i : Nat) (a : CallStart Public Request Q A Ctx SimStore Seed) : Patch Q A :=
  ((preTrace RP i a.context a.request a.statement a.store a.samplerCoins a.codeCoins).runFrom a.oracle a.state).result.1.2

/-- Provider owner: at most P attempted points in any call, including dropped points. -/
def ProviderPatchCap (P : Nat) : Prop := ∀ i a, (callPatch RP i a).length ≤ P

/-- A fixed target list from n call patches and an explicit list of extra aliases.
The branch inclusions must use exactly this list. Its starts may depend on the draw. -/
def patchTargets {D : Type} (n : Nat) (starts : D → Fin n → CallStart Public Request Q A Ctx SimStore Seed)
    (extra : List A) (d : D) : List A :=
  extra ++ (List.finRange n).flatMap (fun i => (callPatch RP i.val (starts d i)).map Prod.snd)

theorem flatMap_length_cap {J : Type} (f : J → List A) (P : Nat) :
    ∀ xs : List J, (∀ i ∈ xs, (f i).length ≤ P) → (xs.flatMap f).length ≤ xs.length * P := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons i xs ih =>
    intro h
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

theorem patchTargets_length {D : Type} (P n : Nat) (hP : ProviderPatchCap RP P)
    (starts : D → Fin n → CallStart Public Request Q A Ctx SimStore Seed) (extra : List A) (d : D) :
    (patchTargets RP n starts extra d).length ≤ extra.length + n * P := by
  have h := flatMap_length_cap (fun i : Fin n => (callPatch RP i.val (starts d i)).map Prod.snd) P
    (List.finRange n) (fun i _ => by simpa only [List.length_map] using hP i.val (starts d i))
  simpa only [patchTargets, List.length_append, List.length_finRange] using Nat.add_le_add_left h extra.length

/-- An arbitrary target list cannot be bounded from an empty patch list alone. -/
theorem arbitrary_targets_counterexample (a : A) (M : Nat) :
    ([] : Patch Q A).length = 0 ∧ ¬ (List.replicate (M+1) a).length ≤ M := by simp
end Generic

/-- Provider patch cap discharges the target bound with M = |extra| + n*P. -/
theorem targetHitBound_of_patchCap
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) {O : Type}
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O) (Nr P n : Nat)
    (starts : Draw Secrets Bytes State Seed → Fin n → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (hP : ProviderPatchCap RP P)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr) :
    TargetHitBound law prog (patchTargets RP n starts extra)
      ((Nr : ℚ) * ((extra.length + n * P : Nat) : ℚ) / Fintype.card State) :=
  targetHitBound_of law prog (patchTargets RP n starts extra) Nr (extra.length + n * P) hcount
    (fun d => patchTargets_length RP P n hP starts extra d)
end AspisRR.BlitzGlue

#check @AspisRR.BlitzGlue.patchTargets_length
#check @AspisRR.BlitzGlue.targetHitBound_of_patchCap
#check @AspisRR.BlitzGlue.arbitrary_targets_counterexample
#print axioms AspisRR.BlitzGlue.patchTargets_length
#print axioms AspisRR.BlitzGlue.targetHitBound_of_patchCap
#print axioms AspisRR.BlitzGlue.arbitrary_targets_counterexample
end
