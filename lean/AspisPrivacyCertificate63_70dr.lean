import AspisPrivacyCertificate63_70dq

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

/-- Native folded publishing salt readers and nonselection, with the
original folded input, payloads, saltFrame answers and ordered opening
projection kept together. Every local salt read/shape/value attachment is
supplied internally; no stability or cross-run equality premise is added. -/
theorem native_published_folded_salt_slots70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State),
      (∀ idx, d.payload idx = (foldedPayload5 (backbone21 s0).arith5 word idx).1) ∧
      (∀ idx, idx < 2^18 → d.salt idx = answer (nativeHash68 s0 store x u)
        (saltFrame (nativeHash68 s0 store x u) ctx seed 0x72 idx)) ∧
      pub.openings.map (openingProjection70 .folded) =
        pub.queries.map (nativeOpening70 s0.publicInput (nativeHash68 s0 store x u) d .folded) ∧
      ∀ q ∈ pub.queries,
        nativeReader62 (nativeHistory68 s0 store x u) k.val .opening (10+(2*(q/4)+1)) = d.salt (q/4) ∧
        ∀ (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State),
          (nativeHistory68 s0 store x u)[i.val]? = some a →
          a.1.1 = (k.val,.opening,10+(2*(q/4)+1)) →
          Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,⟨stage_added⟩⟩ := native_published_stage63 s store H k.val pub published_added
  obtain ⟨d,word,ctx,seed,tree_added,payload_added,salt_added,coordinates_added,salt_slots_added⟩ :=
    native_stage_folded_salt_coordinates70 s0 store x u k.val target precheck_added reached_added pub stage_added
  have projection_added : pub.openings.map (openingProjection70 .folded) =
      pub.queries.map (nativeOpening70 s0.publicInput H d .folded) := by
    change pub.openings.map (fun o => openingProjection70 .folded o) =
      pub.queries.map (fun q => nativeOpening70 s0.publicInput H d .folded q)
    simpa only [openingProjection70,nativeOpening70,publicationTree70,openingPosition70,
      treeBackend36s,treeTag36s,ite_true,s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using
      (stage_folded_openings70 H s k.val target pub stage_added d tree_added).2
  have safe_added (q : Nat) (query_added : q ∈ pub.queries)
      (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
      (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
      (shape_added : Shape35 s0.publicInput.pubBytes.length .salt a.1.2)
      (value_added : a.2 = d.salt (q/4)) :
      Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
    have received_added := query_added
    rw [pub_queries47 H s k.val target pub stage_added] at received_added
    have bound_added := (queries_bound49 H s k.val target pub stage_added q received_added).1
    have index_added : openingPosition70 .folded q < PModel.width 18 0 := by
      change q/4 < 2^(18-0)
      have : q/4 ≤ q := Nat.div_le_self _ _
      omega
    have width_added : (d.payload (openingPosition70 .folded q)).length = if TreeFlavour36s.folded = .c1 then 480 else 128 := by
      change (d.payload (q/4)).length = 128
      rw [payload_added]
      exact (foldedPayload5 (backbone21 s).arith5 word (q/4)).property
    obtain ⟨⟨j,slot_added⟩,_⟩ := coordinates_added 0 (q/4) (by omega) index_added
    apply native_published_tree_salt70 s0 store publish0 x u guard_added c2width_added good_added
      k pub published_added d .folded projection_added q query_added index_added width_added j _
      i a read_added shape_added value_added
    simpa only [treeCoordinate70,openingPosition70,ite_true,PModel.offset,Nat.zero_add,
      treeBackend36s,s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using slot_added
  refine ⟨d,word,ctx,seed,?_,salt_added,projection_added,?_⟩
  · exact payload_added
  · intro q query_added
    have received_added := query_added
    rw [pub_queries47 H s k.val target pub stage_added] at received_added
    have bound_added := (queries_bound49 H s k.val target pub stage_added q received_added).1
    have index_added : q/4 < 2^18 := lt_of_le_of_lt (Nat.div_le_self q 4) bound_added
    obtain ⟨⟨j,indexed_added⟩,reader_added⟩ := salt_slots_added (q/4) index_added
    refine ⟨reader_added,?_⟩
    intro i a read_added label_added
    have same_added : a = (((k.val,.opening,10+(2*(q/4)+1)),(saltFrame H ctx seed 0x72 (q/4)).address),d.salt (q/4)) :=
      label_eq_of_nodup62 (fun e => e.1.1) _
        (eval_roles_nodup33 _ _ (guarded_range33 s store).2)
        a _ (List.mem_of_getElem? read_added) (List.mem_of_getElem? indexed_added) label_added
    apply safe_added q query_added i a read_added
    · rw [same_added]
      exact extra_shape35 s0.publicInput guard_added
        (.salt (answer H (bindingFrame ctx)) ctx.nonce 0x72 (q/4) seed) trivial
    · exact congrArg Prod.snd same_added

#print axioms native_published_folded_salt_slots70
end PTOP.AspisPrivacyCertificate62
