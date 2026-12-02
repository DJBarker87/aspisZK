import AspisPrivacyCertificate63_70cp

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- A native publishing run supplies one ORIGINAL folded input, its
actual root, exact ordered q/4 openings, all bounded readers, original
payload/salt attachments and nonselection of every path producer.
No stability or cross-run publication equality is assumed. -/
theorem native_published_folded_path_safe70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
      pub.roots.2.2 = PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d 18 0 ∧
      pub.openings.map (fun o => o.folded) = pub.queries.map (fun q =>
        TreeOpening8.mk .folded (q/4) ⟨0x72,d.payload (q/4),d.salt (q/4),
          PModel.leafWord s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d (q/4)⟩
          ((List.range 18).map fun l => PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d l
            (siblingIndex8 ((q/4)/2^l)))) ∧
      (∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        nativeReader62 (nativeHistory68 s0 store x u) k.val .opening (10+2*2^18+(PModel.offset 18 l+idx)) =
          PModel.foldRow s0.publicInput (foldedHash6 (nativeHash68 s0 store x u)) d l idx) ∧
      ∀ q ∈ pub.queries, ∀ l idx, l ≤ 18 →
        (idx = (q/4)/2^l ∨ (l < 18 ∧ idx = siblingIndex8 ((q/4)/2^l))) →
        ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a →
        a.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d .folded l idx →
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨precheck_added,target,reached_added,⟨stage_added⟩⟩ := native_published_stage63 s store H k.val pub published_added
  obtain ⟨d,word,ctx,seed,tree_added,payload_added,salt_added,coordinates_added⟩ :=
    native_stage_folded_coordinates70 s0 store x u k.val target precheck_added reached_added pub stage_added
  obtain ⟨root_added,openings_added⟩ := stage_folded_openings70 H s k.val target pub stage_added d tree_added
  have width_added (idx : Nat) : (d.payload idx).length = 128 := by
    rw [payload_added idx]
    exact (foldedPayload5 (backbone21 s).arith5 word idx).property
  refine ⟨d,word,ctx,seed,?_,salt_added,?_,?_,?_,?_⟩
  · exact payload_added
  · simpa only [s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using root_added
  · simpa only [s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using openings_added
  · intro l idx lb ib
    simpa only [s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using (coordinates_added l idx lb ib).2
  · intro q query_added l idx lb coordinate_added i a read_added address_added
    rw [pub_queries47 H s k.val target pub stage_added] at query_added
    apply native_folded_path_unselected70 s0 store publish0 x u guard_added c2width_added good_added
      k target pub published_added stage_added d tree_added width_added
      (fun l idx lb ib => ?_) q query_added l idx lb coordinate_added i a read_added address_added
    simpa only [s,H,(withCoins_public50 s0 (jointCoins62 u)).1] using coordinates_added l idx lb ib

#print axioms native_published_folded_path_safe70
end PTOP.AspisPrivacyCertificate62
