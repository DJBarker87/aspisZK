import PreparedCoins
import AcceptedLog
import TreeSuffix
import FinalPositions
import StdSemantics
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_verify f5w24_one_tx
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential

def TaggedPrefix (H : Bytes → Block) (x : Bytes) (ks : List Bytes) :=
  ∃ init rows rest tail last vals,
    ks = (init :: rows) ++ rest ∧ rows.length = 81 ∧
    SemanticWindow H x (init :: rows) tail last vals ∧
    ∀ claims stops (script : Script ks.reverse.length),
      (∀ i < 27, (script (stageOf i).1 (stageOf i).2).pos.val = 1 + 3*i) →
      (List.range' 0 27).foldlM (step (history H ks) script x claims stops) (value (H init)) =
        some (value last)

theorem tagged_prefix {H : Bytes → Block} {b s p g ks} (phases : PrepPhases H b s p g ks)
    (post : List Bytes) : TaggedPrefix H (bytes b.val) (ks ++ post) := by
  obtain ⟨initial,vals,tail,last,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,win,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,order⟩ := phases
  have window := win
  obtain ⟨init,rows,_,rfl,size,chain,_⟩ := win
  have eq : ∃ tail, ks ++ post = (init :: rows) ++ tail := by
    rw [order,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,e⟩ := eq
  refine ⟨init,rows,rest,tail,last,vals,e,size,window,?_⟩
  intro claims stops script pos
  exact chain.steps claims stops _ [init] rest e script (fun r _ lt => pos r lt)

set_option maxRecDepth 4096 in
theorem accepted_phases (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ps : List Parts)
    (ev : Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      pub slices b s) ps (.ok (.Ok ()))) :
    let ks := ps.map keyBytes
    TaggedPrefix H (bytes b.val) ks ∧
    ∃ p g msg claim rhs geo cert w root lines pre mid x y,
      let trees := callsOf (Observed.merged_tree_pair_f5 b x (rootAt p 0) (rootAt p 1) s) H ++
        callsOf (Observed.merged_tree_f5 b y root 2#usize s) H
      ks = pre ++ mid ++ trees ∧ PrepPhases H b s p g pre ∧ PreparedCoins p g ∧
      Sampled H ks b p.queries lines ∧ Relations b p g msg claim rhs geo cert w root ∧
      merged_merkle_f5 sha b p root s = Result.ok (.Ok ()) ∧
      (CanonG p.claim → CanonG rhs →
        FinalEvidence H p msg claim rhs geo cert s w mid ∧
        ∃ claims z, claims = encPair claim ++ encPair rhs ∧ wordsOK claims 80 ∧
          readG claims 0 = absG claim ∧ readG claims 1 = absG rhs ∧
          ∀ (stops : Stops) (script : Script ks.reverse.length),
          (script .finalBatch 0).pos.val = pre.length →
          (∀ j < 6, (script .finalRounds j).pos.val = pre.length + 3 + 3*j) →
          (List.range' 49 7).foldlM (step (history H ks) script (bytes b.val) claims stops)
            (value p.state) = some z) := by
  intro ks
  obtain ⟨run,_,_⟩ := (verifier_execution H h pub slices b s _ _).mp ⟨ps,ev,rfl⟩
  have valid := verifier_format pub slices b s run
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,order,prep,sampled,rel,trees,ce,fin⟩ :=
    accepted_log H h pub slices b s ps ev
  have phases := prep_phases H h pub slices b s _ g p pre len prep
  have coins := prepared_coins h phases len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨x,y,_,first,last,_⟩ := opening_permutation p.queries
  rw [tree_suffix H h s b p root x y first last trees] at order
  refine ⟨?_,p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,x,y,order,phases,coins,
    sampled,rel,trees,?_⟩
  · unfold ks
    rw [order,List.append_assoc]
    exact tagged_prefix phases _
  intro cp cr
  obtain ⟨_,_,_,_,final⟩ := fin cp coins.2.2.1 cr
  obtain ⟨_,_,_,cc,_⟩ := two_folds valid rel cp coins.2.2.1
  exact ⟨final,final_positions final cc cr _ ce _ _ _ order⟩

#print axioms tagged_prefix
#print axioms accepted_phases
#print axioms f5w24_one_tx.verify_unobserved_with_slices
end
end V2.Refine
