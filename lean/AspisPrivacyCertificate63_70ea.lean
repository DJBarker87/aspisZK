import AspisPrivacyCertificate63_70dz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- Every binding-shaped native physical read is unselected at Good.
The original source domain is supplied from that actual read. -/
theorem native_binding_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (kind : Kind35) (kind_added : kind = .precommit ∨ kind = .binding)
    (shape_added : Shape35 s0.publicInput.pubBytes.length kind a.1.2) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have whole_added : wholeKind35 kind = some .binding := by
    rcases kind_added with rfl | rfl <;> rfl
  have domain_added := native_classified_domain70 s0 store x u a (List.mem_of_getElem? read_added)
    kind .binding shape_added whole_added
  let p : BindingPoint70 H s store (sourceWhole35 s store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))) :=
    ⟨a.1.2,kind,kind_added,shape_added,domain_added⟩
  exact native_binding_point_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    i a read_added p rfl

/-- The original prelude site determines the two binding kinds. -/
theorem prelude_head_kind70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store)
    (site_added : (preludePointSite36s p).2 = .precommit ∨ (preludePointSite36s p).2 = .poolBinding) :
    preludePointKind36s p = .precommit ∨ preludePointKind36s p = .binding := by
  cases p <;> simp_all only [preludePointSite36s,preludePointKind36s,reduceCtorEq,or_self,or_true,true_or]

/-- The literal replay head slots have their original binding byte kinds.
No source domain, constructor, shape or producer premise is retained. -/
theorem native_head_shape70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (a : (Occurrence33 × Bytes) × State) (member_added : a ∈ nativeHistory68 s0 store x u)
    (head_added : a.1.1.2 = (.precommit,0) ∨ a.1.1.2 = (.sourceBinding,1)) :
    ∃ kind, (kind = .precommit ∨ kind = .binding) ∧ Shape35 s0.publicInput.pubBytes.length kind a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store a member_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,site_added,address_added⟩ := labelled_prelude_point36s H s store a.1.1.1 target reached_added a prelude_added
    have heads_added : (preludePointSite36s p).2 = .precommit ∨ (preludePointSite36s p).2 = .poolBinding := by
      rw [site_added]
      rcases head_added with head_added | head_added
      · left; change site33 a.1.1.2.1 a.1.1.2.2 = _; rw [show a.1.1.2.1 = .precommit from congrArg Prod.fst head_added]; rfl
      · right; change site33 a.1.1.2.1 a.1.1.2.2 = _
        rw [show a.1.1.2.1 = .sourceBinding from congrArg Prod.fst head_added,
          show a.1.1.2.2 = 1 from congrArg Prod.snd head_added]; rfl
    refine ⟨preludePointKind36s p,prelude_head_kind70 p heads_added,?_⟩
    have shape_added := prelude_point_shape36s H s store guard_added p
    rwa [address_added] at shape_added
  · have blocks_added := labelled_after_block36s H s a.1.1.1 target a after_added
    rcases head_added with head_added | head_added
    all_goals
      have block_added := congrArg Prod.fst head_added
      rw [block_added] at blocks_added
      simp only [reduceCtorEq,or_self] at blocks_added

/-- Both literal replay head coordinates are unselected at Good, including
all actual physical occurrences. Original shape/domain suppliers are internal. -/
theorem native_head_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (head_added : a.1.1.2 = (.precommit,0) ∨ a.1.1.2 = (.sourceBinding,1)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  obtain ⟨kind,kind_added,shape_added⟩ := native_head_shape70 s0 store x u guard_added a
    (List.mem_of_getElem? read_added) head_added
  exact native_binding_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    i a read_added kind kind_added shape_added

#print axioms native_binding_unselected70
#print axioms prelude_head_kind70
#print axioms native_head_shape70
#print axioms native_head_unselected70
end PTOP.AspisPrivacyCertificate62
