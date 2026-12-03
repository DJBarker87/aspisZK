import RplB2cClosure
import RplB2cOracleCore

/-! Raw-oracle transport states its premise at the actual below-root receipts.
It does not assume that prior programmed points are absent without a premise. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open HonestCall HonestCall.Rev2
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3

theorem execute_task_receipt (K : Bytes → State) (tasks : List Task) (before : TreeReader)
    (a : Task) (ha : a ∈ tasks) : ∃ e ∈ (execute K tasks before).2, e.1 = a := by
  induction tasks generalizing before with
  | nil => cases ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨e,he,eq⟩ := ih _ ha
      exact ⟨e,List.mem_cons_of_mem _ he,eq⟩

theorem opened_leaf_receipt (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX)
    (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) :
    (leafAddress (opening q t),K (leafAddress (opening q t))) ∈ aux K before pub t := by
  let task := Task.leaf (treeSlot t 0 (opening q t).position) (opening q t).leaf.tag
    (opening q t).leaf.payload (opening q t).leaf.salt
  have taskmem : task ∈ treeTasks pub := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩⟩
  obtain ⟨e,he,ht⟩ := execute_task_receipt K (treeTasks pub) before task taskmem
  have ha : e.2.1 = leafAddress (opening q t) := by
    rw [receipt_final_address K (treeTasks pub) (treeTasks_ordered pub bounded) before e he,ht]
    rfl
  have val := execute_consistent K (treeTasks pub) before e he
  have pair : e.2 = (leafAddress (opening q t),K (leafAddress (opening q t))) :=
    Prod.ext ha (by rw [val,ha])
  rw [← pair]
  apply receipt_in_aux K before pub t e he
  refine ⟨0,(opening q t).position,by change 0 < 18; omega,?_,?_⟩
  · simpa [PModel.width] using bounded t _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  · rw [ht]; rfl

theorem own_below_logged (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (t : Fin 3) : ∀ p ∈ own (execute K (treeTasks pub) before).1 pub t,
    ∀ a ∈ (p.reads node K).tail, (a,K a) ∈ aux K before pub t := by
  intro p hp a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have hb := bounded t _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  change (opening q t).position < 2^18 at hb
  have all := path_below_all node K (leafAddress (opening q t))
    (fun m => labels (execute K (treeTasks pub) before).1 t m (sibling ((opening q t).position/2^m)))
    (opening q t).position 17
  simp only [Nat.reduceAdd,Nat.mod_eq_of_lt hb] at all
  obtain ⟨n,hn,eq⟩ := all a ha
  rw [eq]
  cases n with
  | zero => exact opened_leaf_receipt K before pub bounded q hq t
  | succ n =>
    rw [own_chain_node K before pub bounded coherent q hq t n (by omega)]
    have receipt := node_receipt K before pub bounded t n ((opening q t).position/2^(n+1))
      (by change n+1 < 18; omega) (by
        simp only [occupied,decide_eq_true_eq]
        exact ⟨(opening q t).position,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩)
    have val := aux_consistent K before pub t _ receipt
    rw [← val]
    exact receipt

theorem own_raw_agreement (K H : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (t : Fin 3) (raw : ∀ av ∈ aux K before pub t, av.2 = H av.1) :
    ∀ p ∈ own (execute K (treeTasks pub) before).1 pub t,
    ∀ a ∈ (p.reads node K).tail, H a = K a := by
  intro p hp a ha
  exact (raw (a,K a) (own_below_logged K before pub bounded coherent t p hp a ha)).symm

theorem provider_below_reads_raw (K H : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (t : Fin 3) (raw : ∀ av ∈ aux K before pub t, av.2 = H av.1) :
    ProviderBelowReads H (own (execute K (treeTasks pub) before).1 pub t) (aux K before pub t) := by
  intro av hav
  obtain ⟨p,hp,ha⟩ := provider_below_reads K before pub bounded coherent t av hav
  have eq := opening_top_congr node K H p (own_raw_agreement K H before pub bounded coherent t raw p hp)
  exact ⟨p,hp,eq.2.symm ▸ ha⟩

theorem provider_closing_raw (K H : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication)
    (bounded : ∀ t j, j ∈ positions pub t → j < 2^treeHeightX) (coherent : LeafCoherent pub)
    (t : Fin 3) (raw : ∀ av ∈ aux K before pub t, av.2 = H av.1) :
    let after := (execute K (treeTasks pub) before).1
    ProviderClosingPoint H (rootPatch after t) (labels after t 18 0)
      (subtree after pub t 0) (subtree after pub t 1) (own after pub t) := by
  refine ⟨rootPatch_subtrees _ pub t,?_⟩
  intro p hp
  have eq := opening_top_congr node K H p (own_raw_agreement K H before pub bounded coherent t raw p hp)
  exact eq.1.trans ((provider_closing K before pub bounded coherent t).2 p hp)

theorem aux_raw_of_unpatched (H : Bytes → State) (s : OracleState Bytes State)
    (before : TreeReader) (pub : PVSim.Causal.Publication) (t : Fin 3)
    (unpatched : ∀ av ∈ aux (effective s.patches H) before pub t, findPatch s.patches av.1 = none) :
    ∀ av ∈ aux (effective s.patches H) before pub t, av.2 = H av.1 := by
  intro av hav
  rw [aux_consistent (effective s.patches H) before pub t av hav,effective,unpatched av hav]

#print axioms execute_task_receipt
#print axioms opened_leaf_receipt
#print axioms own_below_logged
#print axioms own_raw_agreement
#print axioms provider_below_reads_raw
#print axioms provider_closing_raw
#print axioms aux_raw_of_unpatched
end ManySpend.Rpl.B2c
