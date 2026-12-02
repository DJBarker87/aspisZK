import AspisPrivacyCertificate63_70by

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- EVERY C1 path current/sibling producer, including its root, is
unselected at a reached publishing stage. Original source forest bounds,
right-child exclusions and root attachments are supplied internally. -/
theorem native_c1_path_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (target : Store) (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k.val target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) pub)
    (q : Nat) (query_added : q ∈ stage_added.received.queries) (l idx : Nat) (level_added : l ≤ 18)
    (coordinate_added : idx = q/2^l ∨ (l < 18 ∧ idx = siblingIndex8 (q/2^l)))
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (address_added : a.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u)
      (input (nonceId (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target).coins.1)
        stage_added.ready) .c1 l idx) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have bound_added := (queries_bound49 H s k.val target pub stage_added q query_added).1
  have index_added : idx < PModel.width 18 l := by
    rcases coordinate_added with rfl | ⟨lt_added,rfl⟩
    · by_cases root_added : l = 18
      · subst l
        simpa only [PModel.width,Nat.sub_self,Nat.pow_zero] using
          (show q/2^18 < 1 by omega)
      · exact (query_parent_boundsX q l bound_added (by omega)).1
    · exact sib_lt49 q l lt_added bound_added
  obtain ⟨source_added⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k.val target)
    s.publicInput stage_added.ready stage_added.accepted
  let f := sourceC1Forest36s s store (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
    guard_added precheck_added k.val target reached_added stage_added.ready source_added stage_added.accepted
  let p : ForestPoint36s H s store (sourceWhole35 s store (cut38 store) (fun t => u (.inl t))
      (fun _ => x (anchor57 s0 store))) := ⟨f,l,level_added,idx,index_added⟩
  have forest_address_added : a.1.2 = forestPointAddress36s p := address_added.trans
    (native_tree_address36s s.publicInput H f.input f.tree f.forest 18 f.tag f.payload f.salt l level_added idx index_added)
  by_cases root_added : l = 18
  · have zero_added : idx = 0 := by
      simp only [root_added,PModel.width,Nat.sub_self,Nat.pow_zero] at index_added
      omega
    apply native_published_root_unselected70 s0 store publish0 x u guard_added c2width_added good_added
      k pub published_added i a read_added p forest_address_added root_added
    change H (forestAddress35 H f.forest l idx) = pub.roots.1
    rw [root_added,zero_added]
    exact source_c1_root_value70 s store (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
      guard_added precheck_added k.val target reached_added pub stage_added source_added
  · by_cases odd_added : idx % 2 = 1
    · exact native_nonleft_forest_unselected70 s0 store publish0 x u guard_added c2width_added good_added
        i a read_added p forest_address_added (Or.inl odd_added)
    · have left_added : idx = 2*((q/2^l)/2) := by
        rcases coordinate_added with same_added | ⟨_,same_added⟩
        · omega
        · simp only [siblingIndex8] at same_added
          split_ifs at same_added <;> omega
      rw [left_added] at address_added
      exact native_c1_left_path_unselected70 s0 store publish0 x u guard_added c2width_added good_added
        k target precheck_added reached_added pub published_added stage_added q query_added l (by omega) i a read_added address_added

#print axioms native_c1_path_unselected70
end PTOP.AspisPrivacyCertificate62
