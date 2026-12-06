import AspisPrivacyCertificate63_69hi
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Original prelude designated-answer edges, at semantic sites. -/
def preludeSourceSite69 : Site33 → Option Site33
  | .maskBlock _ => some .maskSeed
  | .dSeed => some .sourceSeed
  | .dBlock _ => some .dSeed
  | _ => none

/-- The predecessor's original label is determined entirely by the consumer
label. No bytes, hash answers, coins or output comparison is assumed. -/
theorem prelude_source_site69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) :
    (preludeAnswerSource69 p).map preludePointSite36s =
      (preludeSourceSite69 (preludePointSite36s p).2).map (fun site => ((preludePointSite36s p).1,site)) := by
  cases p <;> rfl

/-- Pure projection of an optional pair source. -/
theorem option_pair_source69 {A B : Type} (source : Option B) (a a' : A) (b : B)
    (map_added : some (a,b) = source.map (fun value => (a',value))) : source = some b := by
  cases source with
  | none => cases map_added
  | some value => exact congrArg some (congrArg Prod.snd (Option.some.inj map_added)).symm

/-- Every coin-free prelude window has the exact source site forced by its
consumer label and its actual native source hash. All three predecessor
constructors are supplied; the added window and coin-free facts are local. -/
theorem prelude_window_site69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (guard_added : sourcePublicCheck s.publicInput = true)
    (p : PreludePoint36s H s store) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length (preludePointFrame36s p).address)
    (free_added : siteCoin69 (preludePointSite36s p).2 = none) :
    ∃ q : PreludePoint36s H s store,
      preludeSourceSite69 (preludePointSite36s p).2 = some (preludePointSite36s q).2 ∧
      (preludePointSite36s q).1 = (preludePointSite36s p).1 ∧
      w = H (preludePointFrame36s q).address := by
  obtain ⟨q,source_added,attempt_added,value_added⟩ :=
    prelude_window_predecessor69 H s store guard_added p w window_added free_added
  refine ⟨q,?_,attempt_added,value_added⟩
  have label_added := prelude_source_site69 p
  rw [source_added,Option.map_some] at label_added
  exact option_pair_source69 _ _ _ _ label_added
#print axioms prelude_source_site69
#print axioms option_pair_source69
#print axioms prelude_window_site69
end PTOP.AspisPrivacyCertificate62
