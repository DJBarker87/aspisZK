import AspisPrivacyCertificate63_68bo
import AspisPrivacyCertificate63_68bn
import AspisPrivacyCertificate63_68bp
import AspisPrivacyCertificate63_68br

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode

open AspisV8R19.OracleProgramOps

open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic24P

/-- Actual first-body scanner acceptance at both root choices and both final
callback settings. Only the original guard and first-fill availability are
ADDED input antecedents; all construction and scanner-value facts are supplied. -/
theorem publication_scanner68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) :
    NativeScannerRemaining68 s0 enabled := by
  intro changed
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  let d := attemptData7 (backbone21 s).data 0 []
  let f := fixedPublication68 s0 enabled (publicationCoins68 changed)
  let p := eval H (honestCode4 (fun _ : Unit => d) () f.publicInput f.history f.helper
    f.padding f.encodeC2 f.maskSum f.arith4)
  obtain ⟨ready,accepted_added⟩ := switched_native_prelude68 s0 enabled changed available_added
  obtain ⟨sem,semantic_added⟩ := publication_semantic68 s0 enabled (publicationCoins68 changed) H d ready
  have success_added := publication_arithmetic_success68 s0 enabled changed guard_added available_added
  dsimp only at success_added
  rw [publication_arithmetic_program68] at success_added
  obtain ⟨m,ctx,seed,st,material_added⟩ := arithmetic_opening_material68 H f d ready sem
    accepted_added semantic_added success_added
  have body_added := honest_opening_eval68 H f d m ctx seed st material_added
  dsimp only at body_added
  have prefix_lower_added : 6*2^18 ≤ p.1.length := by
    have lower_added := honestPrefix_lower68 H f d ready accepted_added
    have prefix_added := bind_record_reads14m H
      (honestCode3 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding f.encodeC2 f.maskSum)
      (afterPrefix4 f.arith4 d f.publicInput f.helper f.padding f.encodeC2 f.maskSum)
    exact lower_added.trans prefix_added.length_le
  have prefix_upper_added : p.1.length < 2200000 :=
    honestArithmetic_safe_bound68 _ _ _ _ H _ _ _ _ _ (switchedHash_safe68 t [] changed)
  let w : Vector5 1024 := fun _ _ => 0
  let word : Vector5 (2^18) := fun _ _ => 0
  have weights_added : f.arith5.weights (restrictMaterial5 m)
      (ordinarySample5 (openingStem35 H f.arith5 m 2 st).2.1.squeezed) = some w := rfl
  have evaluation_added : f.arith5.evaluate (f.arith5.fold (openingStem35 H f.arith5 m 2 st).1
      (ordinarySample5 (openingB035 H f.arith5 m 2 st w).squeezed) false) = some word := rfl
  let q := openingQuery35 H f.arith5 m f.publicInput 2 st (nonceId d.coins.1) ctx seed w word
  let qr := queryAnswers5 H q.1 q.2
  obtain ⟨before,after,opening_trace_added,before_length_added⟩ := opening_query_trace68 H f.arith5 m
    f.publicInput st (nonceId d.coins.1) ctx seed w word weights_added evaluation_added
  have call_prefix_added := honest_body_call_prefix68 H s []
    (publicationFixture_precheck68 s0 enabled guard_added)
  dsimp only at call_prefix_added
  have padding_added := publication_padding68 s0 enabled (publicationCoins68 changed) H d
  change paddingAt14m H (backbone21 s) (padding21 s) d = zeroPadding68 at padding_added
  rw [padding_added] at call_prefix_added
  change (eval H (honestCode6 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
    f.encodeC2 f.maskSum f.arith4 f.arith5)).1.IsPrefix
    (eval H (honestCallGuarded21 s [])).1 at call_prefix_added
  rw [body_added] at call_prefix_added
  obtain ⟨tail,tail_added⟩ := call_prefix_added
  have segment_added : (eval H (honestCallGuarded21 s [])).1 =
      (p.1++before) ++ qr.reads ++ (after++tail) := by
    rw [← tail_added]
    change (p.1 ++ (eval H (openingCode f.arith5 m f.publicInput 2 st
      (nonceId d.coins.1) ctx seed)).1) ++ tail = _
    rw [opening_trace_added]
    simp only [List.append_assoc]
    rfl
  obtain ⟨positions,selected,query_accepted_added⟩ := publication_query_accept68 s0 enabled changed
    guard_added q.1 q.2 (p.1++before) (after++tail)
    (by simp only [List.length_append,before_length_added]; norm_num at prefix_lower_added ⊢; omega)
    (by simp only [List.length_append,before_length_added]; norm_num; omega) segment_added
  have normal_added := opening_normal24 f.arith5 m f.publicInput H st (nonceId d.coins.1)
    ctx seed w word (by rfl) (by rfl)
  have queries_added := normal_added.2.2.1
  rw [← opening_query_receipt68] at queries_added
  change (eval H (openingCode f.arith5 m f.publicInput 2 st (nonceId d.coins.1) ctx seed)).2.queries =
    some qr at queries_added
  refine ⟨_,qr,positions,selected,?_,queries_added,query_accepted_added⟩
  change (eval H (honestCode6 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
    f.encodeC2 f.maskSum f.arith4 f.arith5)).2.opening = _
  rw [body_added]
  rfl

#print axioms publication_scanner68
end PTOP.AspisPrivacyCertificate62
