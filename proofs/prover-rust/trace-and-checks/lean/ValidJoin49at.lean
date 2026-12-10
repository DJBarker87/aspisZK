import ValidJoin49as
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
open I2 aspis_statement.pool_v1.pair_forest_trace
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] R0P.copyLinks encodeColumns42 actualSelectedPolynomial claimAtPolynomial

/-- Cellwise model helper / native registry readback at every clear challenge.
ADDED public correspondence and literal table are retained explicitly.
The index and payment variant are fixed by the compilation. -/
theorem helper_literal_readback49 {E : Type} [Field E]
    (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (R : alloc.vec.Vec CLink)
    (added_table49 : LiteralTable49 R)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (clear : helperClear23 (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))
    (r : Nat) (hr : r < 1024) :
    colCell23 (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))) 26 r =
      regP (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r -
      regC (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r := by
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let columns := encodeColumns42 (witnessAt23 pivot pub pre (indexOf47 compiled)
    (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))
  let point : Nat → Polynomial QM31Exact := fun i => C (if (r / 2^(9-i)) % 2 = 0 then 0 else 1)
  let z := selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0
  have hp : ∀ i, i < 10 → (point i).eval 0 = if (r / 2^(9-i)) % 2 = 0 then 0 else 1 := by
    intro i _; exact Polynomial.eval_C
  have hpar := public_copy_parameters49 payment compiled sp added_public49
  have hg := genuine_columns49 platform pivot pub shape pre compiled.public_statement.live_snapshot.next_pair_index
    (modelVariantOf48 payment) sp hpar.1 hpar.2 c hlam clear r hr point 0 hp
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact (I1.i1_target platform).1 p w ctx s compiled h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact (I1.i1_target platform).2 p w ctx s compiled h
  have hag : CopyColumnsAgree26 columns compiled := by
    intro i rr hu
    have hb : i < 16 ∧ rr < 1023 := by unfold CopyUsed26 at hu; omega
    exact encoded_witness_used44 base pivot pub shape platform payment compiled hcompile
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi) i rr hb.1 hb.2
  have hopen := copy_open26 compiled columns hag point z 0 r hr hp (fun i hi => hz_lane27 columns _ i hi)
  have hvar := callerbound_variant27 (publicOf32 payment compiled) compiled
    (callerbound32 payment compiled hcompile) sp added_public49
  have hreg := genuine_fold_literal49 platform R added_table49 compiled.trace
    hcan.1 hcan.2.1 c.lambda hlam (absQM31 c.chi) compiled.public_statement.live_snapshot.next_pair_index
    (copyVariantModel sp.variant) hvar point z 0 r hr hp hopen
  have hh := hhelp_lane26 columns point (actualSelectedPolynomial columns (fun i => point i.val) 26)
    0 r hr hp (hph_lane27 columns _)
  have erow : evaluatedCopyRow44 sp c.lambda columns point 0 =
      (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
        (compressedPatternPolynomial c.lambda z) compiled.public_statement.live_snapshot.next_pair_index
        (copyVariantModel sp.variant) 136) s i).eval 0) := by
    funext s i
    unfold evaluatedCopyRow44
    rw [hpar.1]
  rw [← hh]
  exact hg.2.trans ((congrArg (genuineHelper44 (absQM31 c.chi)) erow).trans hreg)

/-- Unconditional cellwise model helper / native registry readback (no `helperClear23`). -/
theorem helper_literal_readback49_total {E : Type} [Field E]
    (platform : I1.PlatformWord64)
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub)
    (payment : Payment32) (compiled : I1.Compilation) (hcompile : CompileReturn32 payment compiled)
    (sp : DigestPublic)
    (added_public49 : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (publicOf32 payment compiled) = ok sp)
    (R : alloc.vec.Vec CLink)
    (added_table49 : LiteralTable49 R)
    (c : aspis_core.state_only_prefix.r0.Challenges) (hlam : CanonQM31 c.lambda)
    (r : Nat) (hr : r < 1024) :
    colCell23 (encodeColumns42 (witnessAt23 pivot pub (preOf39 (canonicalEmbedding42 base) compiled)
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))) 26 r =
      regP (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r -
      regC (absQM31 c.chi) compiled.trace compiled.public_statement.live_snapshot.next_pair_index c.lambda R.val 136 r := by
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let columns := encodeColumns42 (witnessAt23 pivot pub pre (indexOf47 compiled)
    (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi))
  let point : Nat → Polynomial QM31Exact := fun i => C (if (r / 2^(9-i)) % 2 = 0 then 0 else 1)
  let z := selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0
  have hp : ∀ i, i < 10 → (point i).eval 0 = if (r / 2^(9-i)) % 2 = 0 then 0 else 1 := by
    intro i _; exact Polynomial.eval_C
  have hpar := public_copy_parameters49 payment compiled sp added_public49
  have hg := genuine_columns49_total platform pivot pub shape pre compiled.public_statement.live_snapshot.next_pair_index
    (modelVariantOf48 payment) sp hpar.1 hpar.2 c hlam r hr point 0 hp
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact (I1.i1_target platform).1 p w ctx s compiled h
    | Withdrawal p => obtain ⟨w,ctx,s,h⟩ := hcompile; exact (I1.i1_target platform).2 p w ctx s compiled h
  have hag : CopyColumnsAgree26 columns compiled := by
    intro i rr hu
    have hb : i < 16 ∧ rr < 1023 := by unfold CopyUsed26 at hu; omega
    exact encoded_witness_used44 base pivot pub shape platform payment compiled hcompile
      (indexOf47 compiled) (modelVariantOf48 payment) (absQM31 c.lambda) (absQM31 c.chi) i rr hb.1 hb.2
  have hopen := copy_open26 compiled columns hag point z 0 r hr hp (fun i hi => hz_lane27 columns _ i hi)
  have hvar := callerbound_variant27 (publicOf32 payment compiled) compiled
    (callerbound32 payment compiled hcompile) sp added_public49
  have hreg := genuine_fold_literal49 platform R added_table49 compiled.trace
    hcan.1 hcan.2.1 c.lambda hlam (absQM31 c.chi) compiled.public_statement.live_snapshot.next_pair_index
    (copyVariantModel sp.variant) hvar point z 0 r hr hp hopen
  have hh := hhelp_lane26 columns point (actualSelectedPolynomial columns (fun i => point i.val) 26)
    0 r hr hp (hph_lane27 columns _)
  have erow : evaluatedCopyRow44 sp c.lambda columns point 0 =
      (fun s i => (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
        (compressedPatternPolynomial c.lambda z) compiled.public_statement.live_snapshot.next_pair_index
        (copyVariantModel sp.variant) 136) s i).eval 0) := by
    funext s i
    unfold evaluatedCopyRow44
    rw [hpar.1]
  rw [← hh]
  exact hg.trans ((congrArg (genuineHelper44 (absQM31 c.chi)) erow).trans hreg)

#print axioms helper_literal_readback49
#print axioms helper_literal_readback49_total
end I3
