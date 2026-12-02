import AspisPrivacyCertificate63_70bh
import AspisPrivacyCertificate63_70bk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeArithmetic27P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- General publication supplies its actual source C1 root, its published
value, and nonselection of EVERY native physical read attached to that root.
The stage, reached prelude and publication-root equality are all discharged
internally; only public validity/width, Good and publication remain. -/
theorem native_published_c1_root_safe70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∃ p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))),
      p.level = 18 ∧ p.source.tree = .c1 ∧ p.source.source.attempt = k.val ∧
      nativeHash68 s0 store x u (forestPointAddress36s p) = pub.roots.1 ∧
      ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a → a.1.2 = forestPointAddress36s p →
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,⟨stage_added⟩⟩ := native_published_stage63 s store H k.val pub published_added
  obtain ⟨source_added⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k.val target)
    s.publicInput stage_added.ready stage_added.accepted
  let f := sourceC1Forest36s s store (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
    guard_added precheck_added k.val target reached_added stage_added.ready source_added stage_added.accepted
  let p : ForestPoint36s H s store (sourceWhole35 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store))) := ⟨f,18,le_rfl,0,by simp [PModel.width]⟩
  have root_value_added : H (forestPointAddress36s p) = pub.roots.1 :=
    source_c1_root_value70 s store (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
      guard_added precheck_added k.val target reached_added pub stage_added source_added
  refine ⟨p,rfl,rfl,rfl,root_value_added,?_⟩
  intro i a read_added address_added
  exact native_published_root_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    k pub published_added i a read_added p address_added rfl root_value_added

#print axioms native_published_c1_root_safe70
end PTOP.AspisPrivacyCertificate62
