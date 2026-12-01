import V1PrefixPreservation
import AspisPrivacyCertificate63_68ai

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] circleMap4 qpow4

theorem circle_of_zero_sample (b : State) (second : Bool)
    (h : Semantic.sample b = Semantic.zero) :
    circleSample4 second b = circleMap4 (fallbackParameter4 second) := by
  have hz : circleTry4 Semantic.zero = none := by
    unfold circleTry4
    split
    · rfl
    · simp only [Semantic.zero,true_and,decide_true,ite_true]
  rw [circleSample4,h,hz,Option.getD_none,fallback_try68,Option.getD_some]

/-- Program the two distinct source fallback circles while preserving the
complete prior execution. Only the public protocol row widths are used. -/
theorem consistent_distinct_circles {O Z : Type} (a : Arith4 Z) (z : Z)
    (x : AspisRR.Public) (c : Cursor4) (H : Hash) (p : Program Bytes State O)
    (fresh : BeforeSemanticRow 25 (eval H p).1)
    (room : 2*((eval H p).1.length+6) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      (eval K (circleCode a z x c)).2.equalPoints = false := by
  let payload0 := (a.encodeClaims (a.claimsRecord z c.alpha)).1
  let row0 := rowCode4 x c.state 25 4 payload0
  obtain ⟨K,hp,hq,hs⟩ := extend_row_preserving H p x c.state 0 25 4 payload0 Semantic.zero
    (fresh 25 (by omega) (by omega) c.state 4 payload0
      (by exact (a.encodeClaims _).2)) (by omega)
  let u := (eval K row0).2
  have hu : circleSample4 false u.squeezed = circleMap4 (fallbackParameter4 false) :=
    circle_of_zero_sample _ false hq
  let payload1 := (a.encodeEndpoint (a.endpointRecord z (circleSample4 false u.squeezed))).1
  let prior := bind p (fun _ => row0)
  have hf : BeforeSemanticRow 26 (eval K prior).1 :=
    row_extension_fresh K p x c.state 25 4 payload0 (by rw [hp]; exact fresh) (by omega)
  have plen : (eval K prior).1.length = (eval H p).1.length+3 := by
    rw [eval_bind,hp,List.length_append,row_eval_length]
  obtain ⟨L,hprior,hv,_⟩ := extend_row_preserving K prior x u.advanced 0 26 5 payload1 Semantic.zero
    (hf 26 (by omega) (by omega) u.advanced 5 payload1
      (by exact (a.encodeEndpoint _).2)) (by rw [plen]; omega)
  have htrace := congrArg Prod.fst hprior
  have hleft : eval L p = eval K p := contained_eval_preserved K L p prior
    (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
  have hrow : eval L row0 = eval K row0 := contained_eval_preserved K L row0 prior
    (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
  refine ⟨L,hleft.trans hp,?_⟩
  have hv' := circle_of_zero_sample (eval L (rowCode4 x u.advanced 26 5 payload1)).2.squeezed true hv
  simp only [circleCode,eval_bind]
  change decide (circleSample4 false (eval L row0).2.squeezed =
    circleSample4 true (eval L (rowCode4 x (eval L row0).2.advanced 26 5
      (a.encodeEndpoint (a.endpointRecord z (circleSample4 false (eval L row0).2.squeezed))).1)).2.squeezed) = false
  rw [hrow]
  change decide (circleSample4 false u.squeezed =
    circleSample4 true (eval L (rowCode4 x u.advanced 26 5 payload1)).2.squeezed) = false
  rw [hu,hv']
  exact decide_eq_false fallback_circles_distinct68

#print axioms circle_of_zero_sample
#print axioms consistent_distinct_circles
end V1Close
