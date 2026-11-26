import AspisPrivacyCertificate63_70dc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate56aP PTOP.ComposeFactor38P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- Raw native salt answers in the window of a public ORIGINAL leaf are
unselected. The source forest and salt-address binding are supplied from
actual native read classification, the original operand lemma and Good.
ADDED read/site/shape/window/public facts identify the local readback use. -/
theorem native_original_public_leaf_salt70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (tree : TreeFlavour36s) (k idx : Nat) (index_added : idx < PModel.width 18 0)
    (leaf : (Occurrence33 × Bytes) × State)
    (leaf_read_added : leaf ∈ nativeHistory68 s0 store x u)
    (leaf_site_added : callSite36s leaf.1.1 = (k,treeSite33 (treeNumber36s tree) idx))
    (leaf_kind : Kind35) (leaf_shape_added : Shape35 s0.publicInput.pubBytes.length leaf_kind leaf.1.2)
    (leaf_class_added : classOf36s leaf_kind = 1)
    (leaf_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) leaf.1.2)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (salt_shape_added : Shape35 s0.publicInput.pubBytes.length .salt a.1.2)
    (window_added : a.2 ∈ windows56 s0.publicInput.pubBytes.length leaf.1.2) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨q,q_address,q_site⟩ := source_tree_read_point70 s store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added c2width_added
      leaf leaf_read_added leaf_kind leaf_shape_added leaf_class_added
  have keys_added := forest_site_keys70 H s store _ q tree k 0 idx index_added
    (by simpa only [PModel.offset,Nat.zero_add] using q_site.trans leaf_site_added)
  let p : SaltPoint70 H s store (sourceWhole35 s store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))) :=
    ⟨q.source,q.index,by simpa only [keys_added.2.2.1] using q.indexBound⟩
  have operand_added := forest_operand70 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added q
  have value_added : a.2 = H (saltPointAddress70 p) := by
    have operand_window_added := operand_added.2
    rw [show s.publicInput = s0.publicInput from (withCoins_public50 s0 (jointCoins62 u)).1] at operand_window_added
    rw [← q_address,operand_window_added,List.mem_singleton] at window_added
    simpa only [forestOperandAddress70,keys_added.2.2.1,saltPointAddress70,p] using window_added
  have address_added := native_classified_value_key70 s0 store publish0 x u guard_added good_added a
    (List.mem_of_getElem? read_added) .salt .salt salt_shape_added rfl (saltPointAddress70 p)
    (p.source.reads.1 p.index p.indexBound) value_added
  apply native_public_leaf_salt_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    i a read_added p address_added leaf leaf_read_added _ leaf_public_added
  exact q_site.symm.trans (by simp only [forestPointSite36s,keys_added.2.2.1,PModel.offset,Nat.zero_add,p])

/-- The three literal leaf reads of each published opening occur in the
complete ordered replay. No deduplication or path-root reconstruction is used. -/
theorem query_leaf_replay70 (x : AspisRR.Public) (pub : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc tr : Block33 → Nat → State)
    (o : QueryOpening8) (opening_added : o ∈ pub.openings) :
    (saltedLeafAddress o.c1.leaf.tag o.c1.leaf.payload o.c1.leaf.salt,o.c1.leaf.digest) ∈
      replayLogX x pub variant pv nonce tc tr ∧
    (saltedLeafAddress o.c2.leaf.tag o.c2.leaf.payload o.c2.leaf.salt,o.c2.leaf.digest) ∈
      replayLogX x pub variant pv nonce tc tr ∧
    (saltedLeafAddress o.folded.leaf.tag o.folded.leaf.payload o.folded.leaf.salt,o.folded.leaf.digest) ∈
      replayLogX x pub variant pv nonce tc tr := by
  constructor
  · apply queryPath_replay70 x pub variant pv nonce tc tr o opening_added
    exact Or.inl List.mem_cons_self
  · constructor
    · apply queryPath_replay70 x pub variant pv nonce tc tr o opening_added
      exact Or.inr (Or.inl List.mem_cons_self)
    · apply queryPath_replay70 x pub variant pv nonce tc tr o opening_added
      exact Or.inr (Or.inr List.mem_cons_self)

#print axioms native_original_public_leaf_salt70
#print axioms query_leaf_replay70
end PTOP.AspisPrivacyCertificate62
