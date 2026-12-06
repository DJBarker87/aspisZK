import AspisPrivacyCertificate63_70iu
import AspisPrivacyCertificate63_70j

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33 sim62

/-- Generic producer attachment for the single payload step. Any two original
slots in one chain block align, using one of the 115 already aligned chain
sites. No producer family, root value, address equality, or whole-block answer
equality is assumed. The displayed slots remain local source attachments. -/
theorem native_publishing_producer_alignment70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (targetU targetV : Store)
    (reachedU_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val targetU)
    (reachedV_added : Reached35 (nativeHash68 s0 store x v)
      (withCoins50 s0 (jointCoins62 v)) 8 0 store k.val targetV)
    (t : Fin 115) (block : Block33)
    (block_added : (transcriptCoordinateX t.val).1 = block)
    (ordinal : Nat) (a b : Bytes × State)
    (slotU_added : (nativeAfterBlock36s (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) k.val targetU block)[ordinal]? = some a)
    (slotV_added : (nativeAfterBlock36s (nativeHash68 s0 store x v)
      (withCoins50 s0 (jointCoins62 v)) k.val targetV block)[ordinal]? = some b) :
    ∃ i : Fin 28423216,
      (nativeHistory68 s0 store x u)[i.val]? = some (((k.val,block,ordinal),a.1),a.2) ∧
      (nativeHistory68 s0 store x v)[i.val]? = some (((k.val,block,ordinal),b.1),b.2) := by
  obtain ⟨i,pa,pb,ia,ib,ca,cb⟩ := native_publishing_chain_alignment70 s0 store publish0 x u v
    guard_added c2width_added goodU_added goodV_added class_added k pubU pubV
    publishedU_added publishedV_added overlap_added t
  obtain ⟨tu,ru,slotsU⟩ := native_published_chain_coordinate70 s0 store x u k pubU publishedU_added
  obtain ⟨tv,rv,slotsV⟩ := native_published_chain_coordinate70 s0 store x v k pubV publishedV_added
  have uniqueTarget (w : J57 → State) (p q : Store)
      (rp : Reached35 (nativeHash68 s0 store x w) (withCoins50 s0 (jointCoins62 w)) 8 0 store k.val p)
      (rq : Reached35 (nativeHash68 s0 store x w) (withCoins50 s0 (jointCoins62 w)) 8 0 store k.val q) : p = q := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 _ _ 8 0 store k.val p rp
    obtain ⟨n,hn,sn⟩ := reached_threaded35 _ _ 8 0 store k.val q rq
    have mn : m = n := by omega
    rw [mn] at sm
    exact sm.trans sn.symm
  rw [uniqueTarget u tu targetU ru reachedU_added] at slotsU
  rw [uniqueTarget v tv targetV rv reachedV_added] at slotsV
  obtain ⟨_,qa,_,_,sa,_⟩ := slotsU t
  obtain ⟨_,qb,_,_,sb,_⟩ := slotsV t
  rw [block_added] at sa sb
  have casesBlock : block = .prefixTranscript ∨ block = .arithmetic ∨ block = .opening := by
    cases hb : block <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | simp only [hb,nativeAfterBlock36s,List.getElem?_nil,reduceCtorEq] at slotU_added
  have precheck := (native_published_stage63 (withCoins50 s0 (jointCoins62 u)) store
    (nativeHash68 s0 store x u) k.val pubU publishedU_added).1
  obtain ⟨beforeU,afterU,segmentU⟩ := native_after_block_segment70 s0 store x u k.val targetU precheck reachedU_added block casesBlock
  obtain ⟨beforeV,afterV,segmentV⟩ := native_after_block_segment70 s0 store x v k.val targetV precheck reachedV_added block casesBlock
  have labelU : pa.1.1 = (k.val,block,(transcriptCoordinateX t.val).2) := ca.trans (Prod.ext rfl (Prod.ext block_added rfl))
  have labelV : pb.1.1 = (k.val,block,(transcriptCoordinateX t.val).2) := cb.trans (Prod.ext rfl (Prod.ext block_added rfl))
  obtain ⟨_,index,ha,hb⟩ := chain_marked_alignment70
    (nativeHistory68 s0 store x u) (nativeHistory68 s0 store x v) beforeU afterU beforeV afterV
    k.val block _ _ segmentU segmentV
    (eval_roles_nodup33 _ _ (guarded_range33 (withCoins50 s0 (jointCoins62 u)) store).2)
    (eval_roles_nodup33 _ _ (guarded_range33 (withCoins50 s0 (jointCoins62 v)) store).2)
    i.val (transcriptCoordinateX t.val).2 pa pb ia ib labelU labelV
    (qa.1.2,qa.2) (qb.1.2,qb.2) sa sb ordinal a b slotU_added slotV_added
  have bound := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 (native_history_length69 s0 store x u)
  exact ⟨⟨index,bound⟩,ha,hb⟩

#print axioms native_publishing_producer_alignment70
end PTOP.AspisPrivacyCertificate62
