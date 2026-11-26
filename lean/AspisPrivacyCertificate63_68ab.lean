import AspisPrivacyCertificate63_68aa

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Explicit callback DATA for the publication sanity input. -/
def publicationArith468 : Arith421 Unit where
  columns := fun _ => ()
  initial := fun _ _ => Semantic.zero
  roundValues := fun _ _ _ _ => Semantic.zero
  interpolate := id
  boundaryOk := fun _ _ => true
  evalPolynomial := fun _ _ => Semantic.zero
  terminalOk := fun _ _ _ _ => true
  extraMaskOk := fun _ => true
  claimsRecord := fun _ _ _ => Semantic.zero
  endpointRecord := fun _ _ _ => Semantic.zero
  encodeRound := fun _ => ⟨List.replicate 896 0,by simp only [List.length_replicate]⟩
  encodeClaims := fun _ => ⟨List.replicate 3712 0,by simp only [List.length_replicate]⟩
  encodeEndpoint := fun _ => ⟨List.replicate 928 0,by simp only [List.length_replicate]⟩

def publicationArith568 : Arith521 Unit where
  columns := fun _ => ()
  y1 := fun _ _ _ _ => 0
  batch := fun _ _ _ _ => 0
  inactive := fun _ _ _ => 0
  weights := fun _ _ => some (fun _ _ => 0)
  round := fun _ _ _ _ => 0
  fold := fun _ _ _ _ _ => 0
  evaluate := fun _ => some (fun _ _ => 0)
  encode := fun {n} _ => ⟨List.replicate (32*n) 0,by simp only [List.length_replicate]⟩

/-- This input enables every final guard when enabled=true. Actual
publication still requires the native circle and query-scan gates. -/
def publicationFixture68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool) : CallInputs21 Unit Unit where
  data k := {s0.data k with encoder := fun _ _ _ _ => ⟨List.replicate 480 0,by simp only [List.length_replicate]⟩}
  publicInput := s0.publicInput
  history := s0.history
  variant := 2
  helper := zeroHelper68
  padding := fun _ => zeroPadding68
  fallbackPadding := zeroPadding68
  encodeC2 := fun _ _ _ => List.replicate 128 0
  maskSum := fun _ _ => Semantic.zero
  arith4 := publicationArith468
  arith5 := publicationArith568
  traceGuard := fun _ => true
  guard4 := fun _ => true
  publicCheck := fun _ => enabled

theorem publicationFixture_precheck68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true) :
    publicPrecheck21 (publicationFixture68 s0 enabled) = true := by
  change (true && sourcePublicCheck s0.publicInput) = true
  rw [guard_added]
  rfl

theorem publicationFixture_width68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (r : Ready) (hs : List Semantic.Q) (i : Nat) :
    ((backbone21 (publicationFixture68 s0 enabled)).encodeC2 r hs i).length = 128 := by
  exact List.length_replicate

theorem publication_extra_gate68 (r : Nat) (alpha : List Q4) :
    (liftArith421 publicationArith468).extraMaskOk r alpha = true := by
  change (if r = 9 then true else true) = true
  split <;> rfl

/-- The fixture's native sumcheck has no refusal for ANY oracle/cursor.
This does not bypass the later circle gate or assert publication. -/
theorem publication_sum_path68 (sem : Semantic.Success) (pub : AspisRR.Public) (H : Hash)
    (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path_added : SumPath4 (liftArith421 publicationArith468) () sem pub H n r c o) : o.cut = none := by
  induction path_added with
  | terminal r c => rfl
  | boundary n r c hb => change true = false at hb; cases hb
  | extra n r c hb he => rw [publication_extra_gate68] at he; cases he
  | next n r c o hb he tail ih => exact ih

theorem publication_sumcheck68 (sem : Semantic.Success) (pub : AspisRR.Public) (H : Hash)
    (n r : Nat) (c : Cursor4) :
    (eval H (sumcheckCode (liftArith421 publicationArith468) () sem pub n r c)).2.cut = none ∧
    (eval H (sumcheckCode (liftArith421 publicationArith468) () sem pub n r c)).2.rows.length = n := by
  obtain ⟨o,path_added,eval_added⟩ := sumcheckCode_eval (liftArith421 publicationArith468) () sem pub H n r c
  have cut_added := publication_sum_path68 sem pub H n r c o path_added
  have count_added := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path_added).1
  rw [eval_added]
  exact ⟨cut_added,by simpa only [sumCount4,cut_added] using count_added⟩

#print axioms publicationFixture_precheck68
#print axioms publicationFixture_width68
#print axioms publication_extra_gate68
#print axioms publication_sum_path68
#print axioms publication_sumcheck68
end PTOP.AspisPrivacyCertificate62
