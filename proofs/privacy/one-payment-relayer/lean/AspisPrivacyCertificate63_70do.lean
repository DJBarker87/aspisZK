import AspisPrivacyCertificate63_70eb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback49cP PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Every published original salt has its literal odd native reader,
byte shape and bounded physical read. All salt-slot attachments and
nonselection are supplied internally; only the displayed native validity,
Good and publication hypotheses remain. -/
theorem native_published_c2_salt_slots70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∃ d : PModel.Input,
      pub.openings.map (openingProjection70 .c2) =
        pub.queries.map (nativeOpening70 s0.publicInput (nativeHash68 s0 store x u) d .c2) ∧
      ∀ q ∈ pub.queries,
        nativeReader62 (nativeHistory68 s0 store x u) k.val .c2Salts (2*q+1) = d.salt q ∧
        ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
          (nativeHistory68 s0 store x u)[i.val]? = some a →
          a.1.1 = (k.val,.c2Salts,2*q+1) →
          Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,⟨stage_added⟩⟩ := native_published_stage63 s store H k.val pub published_added
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k.val target).coins.1)
    stage_added.ready stage_added.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  have projection_added : pub.openings.map (openingProjection70 .c2) =
      pub.queries.map (nativeOpening70 s0.publicInput H d .c2) := by
    change pub.openings.map (fun o => openingProjection70 .c2 o) =
      pub.queries.map (fun q => nativeOpening70 s0.publicInput H d .c2 q)
    simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,
      treeBackend36s,treeTag36s,reduceCtorEq,ite_false,s,H,d,(withCoins_public50 s0 (jointCoins62 u)).1] using
      stage_c2_openings70 H s k.val target pub stage_added
  have safe_added (q : Nat) (query_added : q ∈ pub.queries)
      (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
      (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
      (shape_added : Shape35 s0.publicInput.pubBytes.length .salt a.1.2)
      (value_added : a.2 = d.salt q) :
      Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
    have received_added := query_added
    rw [pub_queries47 H s k.val target pub stage_added] at received_added
    have bound_added := (queries_bound49 H s k.val target pub stage_added q received_added).1
    have index_added : openingPosition70 .c2 q < PModel.width 18 0 := by
      simpa only [openingPosition70,reduceCtorEq,ite_false,PModel.width,Nat.sub_zero] using bound_added
    have width_added : (d.payload (openingPosition70 .c2 q)).length = if TreeFlavour36s.c2 = .c1 then 480 else 128 := by
      change ((backbone21 s).encodeC2 (restrictReady stage_added.ready) stage_added.sem.helper q).length = 128
      exact c2width_added (restrictReady stage_added.ready) stage_added.sem.helper q
    obtain ⟨⟨j,slot_added⟩,_⟩ := native_stage_c2_coordinate70 s0 store x u k.val target precheck_added
      reached_added pub stage_added 0 q (by omega) (by simpa only [PModel.width,Nat.sub_zero] using bound_added)
    apply native_published_tree_salt70 s0 store publish0 x u guard_added c2width_added good_added
      k pub published_added d .c2 projection_added q query_added index_added width_added j _
      i a read_added shape_added value_added
    simpa only [treeCoordinate70,openingPosition70,reduceCtorEq,ite_false,PModel.offset,Nat.zero_add,
      treeBackend36s,s,H,d,(withCoins_public50 s0 (jointCoins62 u)).1] using slot_added
  refine ⟨d,projection_added,?_⟩
  intro q query_added
  have received_added := query_added
  rw [pub_queries47 H s k.val target pub stage_added] at received_added
  have bound_added := (queries_bound49 H s k.val target pub stage_added q received_added).1
  obtain ⟨source_added⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k.val target)
    s.publicInput stage_added.ready stage_added.accepted
  obtain ⟨b,member_added,shape_added⟩ := prelude_salt_member70 H k.val
    (attemptData7 (backbone21 s).data k.val target) s.publicInput guard_added
    stage_added.ready source_added true q bound_added
  have original_added : (((k.val,.c2Salts,2*q+1),b),d.salt q) ∈
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k.val target)).1 := by
    have salt_value_added : d.salt q = stage_added.ready.c2Salt q := by
      exact c2_input_salt70 _ _ _ _ q
    rw [labelled_prelude_identity70,salt_value_added]
    simpa only [saltsBlock36s,Bool.false_eq_true,ite_false,ite_true] using member_added
  obtain ⟨⟨j,indexed_added⟩,reader_added⟩ := native_prelude_read70 s0 store x u k.val target
    precheck_added reached_added _ original_added
  refine ⟨reader_added,?_⟩
  intro i a read_added label_added
  have same_added : a = (((k.val,.c2Salts,2*q+1),b),d.salt q) :=
    label_eq_of_nodup62 (fun e => e.1.1) _
      (eval_roles_nodup33 _ _ (guarded_range33 s store).2)
      a _ (List.mem_of_getElem? read_added) (List.mem_of_getElem? indexed_added) label_added
  apply safe_added q query_added i a read_added
  · simpa only [same_added,s,(withCoins_public50 s0 (jointCoins62 u)).1] using shape_added
  · exact congrArg Prod.snd same_added

#print axioms native_published_c2_salt_slots70
end PTOP.AspisPrivacyCertificate62
