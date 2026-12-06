import AspisRRObligationConcreteGrammar

/-! The actual context constructor has a common suffix, irrespective of its
fingerprint bytes. Consumers need its prefix shape, not a copied fingerprint. -/
namespace PTOP.ContextFrameS5Core
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisRR.Fixed

theorem drop_prefix {A : Type} (leading suffix : List A) :
    (leading ++ suffix).drop leading.length = suffix := by
  simp only [List.drop_append,List.drop_length,Nat.sub_self,List.drop_zero,List.nil_append]

/-- Read the suffix from one actual context rather than spelling its bytes. -/
def contextTrailer : Bytes :=
  (contextBytes (fun _ => 0) (fun _ => 0)).drop 65

theorem context_suffix : ∃ trailer : Bytes, ∀ d n : State,
    contextBytes d n = ([1] ++ bytes d) ++ bytes n ++ trailer := by
  refine ⟨contextTrailer, ?_⟩
  intro d n
  simp [contextTrailer,contextBytes,List.drop_append,bytes_length]

#print axioms drop_prefix
#check context_suffix
#print axioms context_suffix
end PTOP.ContextFrameS5Core
