import AspisPrivacyCertificate63_67l

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeSeparation36sP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Literal every-hidden-read-is-fresh requirement. It is a construction
proposition being tested, not a new row or an adopted exclusion event. -/
def AllHiddenFreshDistinct67 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State), Good65 s0 store publish0 Dc67 x u →
    ∀ (a : Bytes) (b : State) (before after_reads : List (Bytes × State)),
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 = before ++ (a,b) :: after_reads →
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a →
      cacheAfter67 (fun _ => none) before a = none

/-- The required literal freshness statement is false on G_distinct, even
with empty initial reservation store and no charged answer collision.
This is NOT an impossibility theorem for a common inventory. -/
theorem allHiddenFreshDistinct_false67 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = true)
    (available_added : (s0.data 0).available 0 = true) :
    ¬AllHiddenFreshDistinct67 (noPublishInput67 s0) [] publish0 := by
  intro fresh_added
  obtain ⟨good_added,c,b,before,middle,after_reads,log_added,hidden_added,cached_added⟩ :=
    distinct_hidden_cached_binding67 s0 publish0 precheck_added available_added
  let t := noPublishInput67 s0
  let u := bindingTestPoint67 false
  let x : ↥(AD57 t []) → State := fun _ => word36s 7
  let a := (bindingFrame c).address
  have split_added : (sim62 t [] publish0 (sharedHash62 t [] x) u).1 =
      (before ++ (a,b) :: middle) ++ (a,b) :: after_reads := by
    simpa only [a,List.append_assoc,List.cons_append] using log_added
  exact cached_added (fresh_added x u good_added a b (before ++ (a,b) :: middle)
    after_reads split_added hidden_added)

#print axioms allHiddenFreshDistinct_false67
end PTOP.AspisPrivacyCertificate62
