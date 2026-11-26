import AspisPrivacyCertificate63_69in
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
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
/-- Literal salt decoding retains the original forest attempt, tree and
index even when the forest's binding/seed are arbitrary. Only its original
nonce attachment and the local address equation are used. -/
theorem prelude_forest_salt_site69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (guard_added : sourcePublicCheck s.publicInput = true)
    (f : NativeForest36s H s store domain) (index : Nat) (bound_added : index < 2^32)
    (p : PreludePoint36s H s store)
    (address_added : (preludePointFrame36s p).address = forestSaltAddress35 f.forest index) :
    preludePointSite36s p = (f.source.attempt,.salt (treeNumber36s f.tree) index) := by
  have width_added := (public_guard35 s.publicInput guard_added).1
  have shape_added := extra_shape35 s.publicInput guard_added
    (.salt f.forest.binding f.forest.nonce f.forest.tag index f.forest.saltSeed) trivial
  have same_kind_added : preludePointKind36s p = .salt := by
    have left_added := kindOf_eq35 _ _ _ width_added (prelude_point_shape36s H s store guard_added p)
    have right_added := kindOf_eq35 _ _ _ width_added shape_added
    rw [address_added] at left_added
    exact left_added.symm.trans right_added
  cases p <;> simp only [preludePointKind36s,reduceCtorEq] at same_kind_added
  case salt entry tree j jb =>
    have operands_added := salt_inputs35 _ _ _ _ _ _ (treeTag36s tree) f.forest.tag j index jb bound_added address_added
    have attempts_added := source_entry_key36s H s store entry f.source (operands_added.2.1.trans f.nonce)
    have trees_added := tree_tag_injective36s (operands_added.2.2.1.trans f.tag)
    simp only [preludePointSite36s,attempts_added,trees_added,operands_added.2.2.2.1]

/-- Every ACTUAL native salt operand has its original predecessor label.
All family classification and coin-free-kind exclusions are supplied. -/
theorem native_forest_salt_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (f : NativeForest36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma))
    (index : Nat) (bound_added : index < 2^32)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (address_added : e.1.2 = forestSaltAddress35 f.forest index) :
    callSite36s e.1.1 = (f.source.attempt,.salt (treeNumber36s f.tree) index) := by
  let H := sourceHash35 s store cut tape sigma
  have width_added := (public_guard35 s.publicInput guard_added).1
  have salt_shape_added := extra_shape35 s.publicInput guard_added
    (.salt f.forest.binding f.forest.nonce f.forest.tag index f.forest.saltSeed) trivial
  have exclude_added (kind : Kind35) (b : Bytes) (shape_added : Shape35 s.publicInput.pubBytes.length kind b)
      (free_added : kindCoinRole65 kind = none) (same_added : b = forestSaltAddress35 f.forest index) : False := by
    have left_added := kindOf_eq35 _ _ _ width_added shape_added
    have right_added := kindOf_eq35 _ _ _ width_added salt_shape_added
    rw [same_added] at left_added
    have kind_added : kind = .salt := left_added.symm.trans right_added
    rw [kind_added] at free_added
    cases free_added
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,ps,pa⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    exact ps.symm.trans (prelude_forest_salt_site69 guard_added f index bound_added p (pa.trans address_added))
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,_,pa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      exact False.elim (exclude_added _ _ (prefix_point_shape36s H s store _ p) (prefix_coin_free69 p) (pa.trans address_added))
    · obtain ⟨p,_,pa⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      exact False.elim (exclude_added _ _ (arith_point_shape36s H s store p)
        (raw_coin_free69 _ p.phase (semantic_coin_free69 p.z.row)) (pa.trans address_added))
    · obtain ⟨p,ps,pa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      cases p with
      | salt p => exact ps.symm.trans (prelude_forest_salt_site69 guard_added f index bound_added p (pa.trans address_added))
      | start p => exact False.elim (exclude_added _ _ (opening_start_shape35 _ _ _) rfl (pa.trans address_added))
      | tree p => exact False.elim (exclude_added _ _ (forest_point_shape36s H s store _ p) (forest_coin_free69 p) (pa.trans address_added))
      | tail p =>
        exact False.elim (exclude_added _ _ (opening_tail_shape36s H s store _ p)
          (opening_tail_coin_free69 p) (pa.trans address_added))
#print axioms prelude_forest_salt_site69
#print axioms native_forest_salt_site69
end PTOP.AspisPrivacyCertificate62
