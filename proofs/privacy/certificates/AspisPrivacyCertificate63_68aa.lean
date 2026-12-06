import AspisPrivacyCertificate63_68y
import AspisPrivacyCertificate63_68j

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

/-- A concrete helper/padding fixture for the successful-publication test.
The fixture is input data; it is not an adopted protocol row. -/
def zeroPadding68 : Semantic.Padding := ⟨fun _ => true,fun _ => Semantic.zero⟩

def zeroHelper68 : Semantic.Helper := fun _ _ => .ok (List.replicate 1024 Semantic.zero)

theorem semantic_add_zero68 (q : Semantic.Q) : Semantic.add q Semantic.zero = q := by
  funext i
  apply Fin.ext
  simp [Semantic.add,Semantic.zero]

theorem zero_fold68 (n : Nat) (q : Semantic.Q) :
    (List.replicate n Semantic.zero).foldl Semantic.add q = q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.foldl_cons,semantic_add_zero68,ih]

theorem zero_sum68 (n : Nat) : Semantic.sum (List.replicate n Semantic.zero) = Semantic.zero :=
  zero_fold68 n Semantic.zero

theorem zero_zip68 (n : Nat) :
    List.zipWith Semantic.add (List.replicate n Semantic.zero) (List.replicate n Semantic.zero) =
      List.replicate n Semantic.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.zipWith_cons_cons,semantic_add_zero68,ih]

theorem zero_padding68 :
    Semantic.applyPadding zeroPadding68 (List.replicate 1024 Semantic.zero) =
      .ok (List.replicate 1024 Semantic.zero) := by
  have mapped_added : (List.finRange 1024).map (fun _ => Semantic.zero) =
      List.replicate 1024 Semantic.zero := by simp
  simp [Semantic.applyPadding,zeroPadding68,Semantic.sum,mapped_added,semantic_add_zero68]

/-- The concrete fixture reaches semantic success for every oracle, with
no assumed successful prefix and without normalizing either large tree. -/
theorem zero_semantic_success68 (pub : AspisRR.Public) (H : Hash) (attempt : Nat)
    (coins : Coins) (store : Store) (ready : Ready) (state : State) (prior : List PVSim.PreludeJoin.EEvent)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    ∃ sem, (eval H (semanticCode pub attempt coins store ready state prior zeroHelper68
      (Semantic.applyPadding zeroPadding68) enc mask)).2.outcome = .success sem := by
  rw [semanticCode_eval]
  simp only [semanticFrom3,zeroHelper68,zero_padding68,List.length_replicate,ne_eq,not_true_eq_false,
    ite_false,zero_sum68]
  exact ⟨_,rfl⟩

#print axioms semantic_add_zero68
#print axioms zero_fold68
#print axioms zero_sum68
#print axioms zero_zip68
#print axioms zero_padding68
#print axioms zero_semantic_success68
end PTOP.AspisPrivacyCertificate62
