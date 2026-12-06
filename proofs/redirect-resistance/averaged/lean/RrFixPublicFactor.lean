import MultiCompiled

/-! Audit 20 Finding A (factoring layer):
Every compiled row's `protocol`, `publicInput`, and `ready` factor purely through:
1. the typed public statement `I3.publicOf32 payment compiled : r0.Public`, and
2. a fixed, instance-independent guard triple `(earlyGuard, traceGuard, guard4)` and
   fixed, instance-independent readiness predicate `readyFn : Nat → Fin 16 → Bool`.

Also defines the fixed length-indexed schedule routing (`fixedFallback` = row 0,
`fixedEntry n` = row `min n (m - 1)`), proving `fixedEntry` is surjective so every row
is reachable without any per-instance routing function. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical
namespace ManySpend.RrFix

open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Typed relayer public statement (`r0.Public`). -/
abbrev TypedPublic := r0.Public

def terminalOfPublic (x : TypedPublic) :=
  I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base))
    (Compile.semanticView x)

def indexOfPublic (x : TypedPublic) : Nat :=
  (Compile.semanticView x).transition.live_snapshot.next_pair_index.val

def variantOfPublic (x : TypedPublic) : R0P.Variant :=
  match x with
  | .Transfer _ _ => .privateTransfer
  | .Withdrawal _ _ => .withdrawal

theorem semantic_factors (p : I3.Payment32) (c : I1.Compilation) :
    CompileB.sourceSemantic p c = Compile.semanticView (I3.publicOf32 p c) := rfl

theorem terminal_factors (p : I3.Payment32) (c : I1.Compilation) :
    CompileB.sourceTerminal p c = terminalOfPublic (I3.publicOf32 p c) := by
  unfold CompileB.sourceTerminal
  rw [semantic_factors]
  rfl

theorem index_factors (p : I3.Payment32) (c : I1.Compilation) :
    I3.indexOf47 c = indexOfPublic (I3.publicOf32 p c) := by
  cases p <;> rfl

theorem variant_factors (p : I3.Payment32) (c : I1.Compilation) :
    I3.modelVariantOf48 p = variantOfPublic (I3.publicOf32 p c) := by
  cases p <;> rfl

/-- Public protocol determined solely by a fixed guard triple and a typed public statement `x`.
All structural fields (`g`, `base`, `words`, `ext`, `tower`, `domain`, `queryPoint`, `foldPoint`,
`terminalShape`, `Code`, `hfacts`, `hcode`) are constants of the compiled model. -/
def protOfPublic
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (x : TypedPublic) : PublicProtocol Compile.maskPivot F E where
  g := Compile.publicTemplate Compile.unissuedPublic
  base := base
  words := words
  ext := ext
  tower := tower
  index := indexOfPublic x
  variant := variantOfPublic x
  terminal := terminalOfPublic x
  domain := Native.domain
  queryPoint := Native.queryPoint
  foldPoint := Compile.nativeFoldPoint
  earlyGuard := earlyGuard
  traceGuard := traceGuard
  guard4 := guard4
  terminalShape := Compile.template_terminal_shape Compile.unissuedPublic
  Code := Compile.inactiveCode
  hfacts := Compile.template_family Compile.unissuedPublic
  hcode := Compile.template_code_card

/-- A compiled row's `protocol` equals `protOfPublic` applied to its typed public statement
whenever its effects use the fixed guard triple. -/
theorem compiledRow_protocol_eq_protOfPublic
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (c : CompiledPayment)
    (hg1 : c.effects.earlyGuard = earlyGuard)
    (hg2 : c.effects.traceGuard = traceGuard)
    (hg3 : c.effects.guard4 = guard4) :
    (compiledRow c).protocol =
      protOfPublic earlyGuard traceGuard guard4 (I3.publicOf32 c.payment c.compiled) := by
  cases c with
  | mk effects payment compiled =>
    dsimp only at hg1 hg2 hg3 ⊢
    dsimp only [compiledRow, AllPay.protocol, AllPayModel.protocol,
      Compile.compiledSourceModel, CompileB.terminalModel, Compile.sourceModel,
      CompileB.terminalInputs, Compile.sourceInputs, Compile.model, protOfPublic]
    rw [index_factors payment compiled, variant_factors payment compiled,
      terminal_factors payment compiled, hg1, hg2, hg3]

/-- A compiled row's serialized `publicInput` depends only on its typed public statement. -/
theorem compiledRow_publicInput_eq_sourcePublic (c : CompiledPayment) :
    (compiledRow c).publicInput = Compile.sourcePublic (I3.publicOf32 c.payment c.compiled) :=
  rfl

/-- A compiled row's `ready` predicate equals the fixed readiness predicate whenever its
effects availability matches `readyFn`. -/
theorem compiledRow_ready_eq
    (c : CompiledPayment)
    (readyFn : Nat → Fin 16 → Bool)
    (hready : ∀ t : Nat, (c.effects.data t).available = readyFn t) :
    (compiledRow c).ready = fun _ => readyFn := by
  funext _ t
  exact hready t

/-- The public observer's view of a compiled schedule: the list of typed public statements
in schedule order, and nothing else. The order of the rows is the honest user's schedule
and is treated as public. -/
def publicSchedule (schedule : List CompiledPayment) : List TypedPublic :=
  schedule.map (fun c => I3.publicOf32 c.payment c.compiled)

theorem publicSchedule_length (schedule : List CompiledPayment) :
    (publicSchedule schedule).length = schedule.length :=
  List.length_map _

/-- Fixed fallback: always row 0 (requires `0 < m`). -/
def fixedFallback (m : Nat) (hm : 0 < m) : Fin m := ⟨0, hm⟩

/-- Fixed entry map: note `n` routes to row `min n (m - 1)` (requires `0 < m`). -/
def fixedEntry (m : Nat) (hm : 0 < m) (n : Nat) : Fin m :=
  ⟨min n (m - 1), by omega⟩

/-- Every row `j : Fin m` is reached by `fixedEntry m hm` (specifically at note `n = j.val`). -/
theorem fixedEntry_surjective (m : Nat) (hm : 0 < m) :
    Function.Surjective (fixedEntry m hm) := by
  intro j
  refine ⟨j.val, ?_⟩
  apply Fin.ext
  change min j.val (m - 1) = j.val
  have hj : j.val ≤ m - 1 := by omega
  exact Nat.min_eq_left hj

/-- Protocol table determined solely by the fixed guard triple and `xs : List TypedPublic`. -/
def protOfSchedule
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (xs : List TypedPublic) (j : Fin xs.length) : PublicProtocol Compile.maskPivot F E :=
  protOfPublic earlyGuard traceGuard guard4 xs[j]

/-- Serialized public-input table determined solely by `xs : List TypedPublic`. -/
def pubInOfSchedule (xs : List TypedPublic) (j : Fin xs.length) : AspisRR.Public :=
  Compile.sourcePublic xs[j]

/-- Sigma-packaged protocol signature `(m, prot)` for clean dependent transport between
`schedule.length` and `(publicSchedule schedule).length`. -/
abbrev ProtSig := Σ m : Nat, Fin m → PublicProtocol Compile.maskPivot F E

def protSigOfPublic
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (xs : List TypedPublic) : ProtSig :=
  ⟨xs.length, protOfSchedule earlyGuard traceGuard guard4 xs⟩

def protSigOfCompiled (schedule : List CompiledPayment) : ProtSig :=
  ⟨schedule.length, fun j => (compiledRows schedule j).protocol⟩

/-- The protocol signature of `compiledRows schedule` equals `protSigOfPublic` of
`publicSchedule schedule` whenever all rows use the fixed guard triple. -/
theorem protSigOfCompiled_eq_protSigOfPublic
    (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (schedule : List CompiledPayment)
    (hguards : ∀ j : Fin schedule.length,
      schedule[j].effects.earlyGuard = earlyGuard ∧
      schedule[j].effects.traceGuard = traceGuard ∧
      schedule[j].effects.guard4 = guard4) :
    protSigOfCompiled schedule =
      protSigOfPublic earlyGuard traceGuard guard4 (publicSchedule schedule) := by
  unfold protSigOfCompiled protSigOfPublic
  have hlen : schedule.length = (publicSchedule schedule).length := (publicSchedule_length schedule).symm
  refine Sigma.ext hlen ?_
  have hty : (Fin schedule.length → PublicProtocol Compile.maskPivot F E) =
      (Fin (publicSchedule schedule).length → PublicProtocol Compile.maskPivot F E) :=
    congrArg (fun n => Fin n → PublicProtocol Compile.maskPivot F E) hlen
  refine (cast_heq hty (fun k => (compiledRows schedule k).protocol)).symm.trans (heq_of_eq ?_)
  funext j
  have hj : j.val < schedule.length := by
    simpa [publicSchedule_length] using j.isLt
  have hcast :
      cast hty (fun k => (compiledRows schedule k).protocol) j =
      (compiledRows schedule ⟨j.val, hj⟩).protocol := by
    revert hty j hj
    generalize (publicSchedule schedule).length = n at hlen ⊢
    cases hlen
    intro _ j _
    rfl
  rw [hcast]
  let idx : Fin schedule.length := ⟨j.val, hj⟩
  have hg := hguards idx
  have hprot := compiledRow_protocol_eq_protOfPublic earlyGuard traceGuard guard4
    schedule[idx] hg.1 hg.2.1 hg.2.2
  change (compiledRow schedule[idx]).protocol =
    protOfPublic earlyGuard traceGuard guard4 (publicSchedule schedule)[j]
  rw [hprot]
  congr 1
  exact (List.getElem_map (f := fun c : CompiledPayment => I3.publicOf32 c.payment c.compiled)
    (l := schedule) (i := j.val) (h := j.isLt)).symm

end ManySpend.RrFix
end

#print axioms ManySpend.RrFix.compiledRow_protocol_eq_protOfPublic
#print axioms ManySpend.RrFix.fixedEntry_surjective
#print axioms ManySpend.RrFix.protSigOfCompiled_eq_protSigOfPublic
