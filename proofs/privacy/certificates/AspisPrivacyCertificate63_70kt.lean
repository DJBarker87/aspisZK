import AspisPrivacyCertificate63_70kp
import AspisPrivacyCertificate63_70bp
import AspisPrivacyCertificate63_70bq

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Equal original folded event lists identify the original leaf payload. -/
theorem folded_event_payload70 (x : AspisRR.Public) (H : Hash) (d e : PModel.Input)
    (same_added : foldedEvents6 x H d 18 = foldedEvents6 x H e 18)
    (i : Nat) (bound_added : i < 2^18) : d.payload i = e.payload i := by
  have eq := congrArg (fun events => leafData8 events .folded i) same_added
  rw [folded_retained_leaf11 x H d 18 i bound_added,folded_retained_leaf11 x H e 18 i bound_added] at eq
  exact congrArg OpenedLeaf8.payload (Option.some.inj eq)

/-- A pure ordered-list extensionality rule preserving repetitions. -/
theorem opening_list_ext70 (left right : List QueryOpening8)
    (query_added : left.map QueryOpening8.query = right.map QueryOpening8.query)
    (c1_added : left.map QueryOpening8.c1 = right.map QueryOpening8.c1)
    (c2_added : left.map QueryOpening8.c2 = right.map QueryOpening8.c2)
    (folded_added : left.map QueryOpening8.folded = right.map QueryOpening8.folded) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all only [List.map_nil,List.map_cons,List.cons_ne_nil,List.nil_eq]
  | cons a tail ih =>
    cases right with
    | nil => simp only [List.map_cons,List.map_nil,List.cons_ne_nil] at query_added
    | cons b rest =>
      simp only [List.map_cons,List.cons.injEq] at query_added c1_added c2_added folded_added
      have head : a = b := by
        cases a; cases b
        simp_all only [QueryOpening8.mk.injEq]
      exact congrArg₂ List.cons head (ih rest query_added.2 c1_added.2 c2_added.2 folded_added.2)

theorem native_stage_material_salt_readers70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (guard_added : sourcePublicCheck s0.publicInput = true) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (pub : Publication)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target) pub) :
    ∀ (second : Bool) (idx : Nat), idx < 2^18 →
      nativeReader62 (nativeHistory68 s0 store x u) k (saltsBlock36s second) (2*idx+1) =
        if second then stage_added.ready.c2Salt idx else stage_added.ready.c1Salt idx := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨source⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s0.publicInput stage_added.ready stage_added.accepted
  intro second idx bound
  obtain ⟨b,member,shape⟩ := prelude_salt_member70 H k (attemptData7 (backbone21 s).data k target) s0.publicInput
    guard_added stage_added.ready source second idx bound
  have member' : (((k,saltsBlock36s second,2*idx+1),b),if second then stage_added.ready.c2Salt idx else stage_added.ready.c1Salt idx) ∈
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1 := by
    rw [labelled_prelude_identity70]
    exact member
  exact (native_prelude_read70 s0 store x u k target precheck_added reached_added _ member').2

#print axioms folded_event_payload70
#print axioms opening_list_ext70
#print axioms native_stage_material_salt_readers70
end PTOP.AspisPrivacyCertificate62
