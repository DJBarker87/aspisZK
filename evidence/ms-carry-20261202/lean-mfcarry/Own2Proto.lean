import AllPayData

/-! Statement-derived `PublicProtocol` construction (removing Restriction 1:
table-fallback protocol dispatch). For any `x : AspisRR.Public` that is the
serialized public input of some semantic statement `pub : r0.Public`,
`ownProtoOf ownEffects x` returns `some (protocolOfPublic ownEffects pub)` with
its statement-dependent fields (`terminal`, `index`, `variant`) derived directly
from `pub` and no payment table or fallback row. For `x` not in the image of
`Compile.sourcePublic`, `ownProtoOf ownEffects x = none` (refusal). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Classical

namespace ManySpend.Own2

open PTOP.R2L PTOP.Satisfier
open ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal
open V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- `x` is the serialized public input of some semantic statement `pub : r0.Public`. -/
def IsSemanticStatement (x : AspisRR.Public) : Prop :=
  ∃ pub : r0.Public, Compile.sourcePublic pub = x

/-- Statement-dependent protocol fields derived directly from `pub : r0.Public`. -/
def terminalOfPublic (x : r0.Public) :=
  I3.terminal40 (I3.terminalTransport42 PTOP.Satisfier.base
    (I3.canonicalEmbedding42 PTOP.Satisfier.base)) (Compile.semanticView x)

def indexOfPublic (x : r0.Public) : Nat :=
  (Compile.semanticView x).transition.live_snapshot.next_pair_index.val

def variantOfPublic (x : r0.Public) : R0P.Variant :=
  match x with
  | .Transfer _ _ => .privateTransfer
  | .Withdrawal _ _ => .withdrawal

/-- Protocol constructed directly from a semantic public statement `pub` and
the client prover's local guard effects, with no payment table or fallback row. -/
def protocolOfPublic (ownEffects : Compile.SourceEffects) (pub : r0.Public) :
    PublicProtocol Compile.maskPivot F E where
  g := Compile.publicTemplate Compile.unissuedPublic
  base := PTOP.Satisfier.base
  words := PTOP.Satisfier.words
  ext := PTOP.Satisfier.ext
  tower := PTOP.Satisfier.tower
  index := indexOfPublic pub
  variant := variantOfPublic pub
  terminal := terminalOfPublic pub
  domain := PTOP.Satisfier.Native.domain
  queryPoint := PTOP.Satisfier.Native.queryPoint
  foldPoint := Compile.nativeFoldPoint
  earlyGuard := ownEffects.earlyGuard
  traceGuard := ownEffects.traceGuard
  guard4 := ownEffects.guard4
  terminalShape := Compile.template_terminal_shape Compile.unissuedPublic
  Code := Compile.inactiveCode
  hfacts := Compile.template_family Compile.unissuedPublic
  hcode := Compile.template_code_card

/-- Statement-indexed protocol lookup: `some (protocolOfPublic ...)` when `x`
is the serialized statement of some `pub : r0.Public`, and `none` otherwise. -/
def ownProtoOf (ownEffects : Compile.SourceEffects) (x : AspisRR.Public) :
    Option (PublicProtocol Compile.maskPivot F E) :=
  if h : IsSemanticStatement x then
    some (protocolOfPublic ownEffects (Classical.choose h))
  else
    none

theorem ownProtoOf_none (ownEffects : Compile.SourceEffects) (x : AspisRR.Public)
    (h : ¬ IsSemanticStatement x) :
    ownProtoOf ownEffects x = none := by
  simp only [ownProtoOf, h, ↓reduceDIte]

/-- On any compiled payment's public statement, `protocolOfPublic` reproduces the
exact statement-dependent fields (`terminal`, `index`, `variant`). -/
theorem protocolOfPublic_compiled_fields (ownEffects : Compile.SourceEffects)
    (p : I3.Payment32) (c : I1.Compilation) :
    let P := protocolOfPublic ownEffects (I3.publicOf32 p c)
    P.terminal = CompileB.sourceTerminal p c ∧
    P.index = I3.indexOf47 c ∧
    P.variant = I3.modelVariantOf48 p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold protocolOfPublic terminalOfPublic CompileB.sourceTerminal CompileB.sourceSemantic
    rfl
  · cases p <;> rfl
  · cases p <;> rfl

end ManySpend.Own2
end
