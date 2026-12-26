import QueryJoin
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run

theorem tree_suffix (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (p : PreparedF5W24) (r : Block) (x y : RowKeys)
    (first : merged_keys_f5 p.queries = Result.ok x)
    (last : merged_merkle_f5_loop (openRange 0#usize) x = Result.ok y)
    (run : merged_merkle_f5 sha b p r s = Result.ok (.Ok ())) :
    callsOf (Observed.merged_merkle_f5 b p r s) H =
      callsOf (Observed.merged_tree_pair_f5 b x (rootAt p 0) (rootAt p 1) s) H ++
      callsOf (Observed.merged_tree_f5 b y r 2#usize s) H := by
  obtain ⟨a,c⟩ := merge_success s b p r x y first last run
  have ev : Returns H (Observed.merged_merkle_f5 b p r s) (.Ok ())
      (callsOf (Observed.merged_merkle_f5 b p r s) H) :=
    ⟨(Observed.back_merged_merkle_f5 _ _ _ _).trans run,rfl⟩
  generalize callsOf (Observed.merged_merkle_f5 b p r s) H = all at ev ⊢
  unfold Observed.merged_merkle_f5 at ev
  unfold openRange at last
  simp only [first,root_at p 0#usize (by simp),root_at p 1#usize (by simp),
    UScalar.ofNatCore_val_eq,QUERIES,last,returns_ok] at ev
  obtain ⟨v,ks,ev1,ev2,eq⟩ := (returns_bind h).mp ev
  rw [Observed.back_merged_tree_pair_f5,a,Result.ok.injEq] at ev1
  subst v
  simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok] at ev2
  exact eq.trans (congrArg (_ ++ ·) ev2.2.symm)

def OpeningMerges (t : Trace) (b : Slice U8) (p : PreparedF5W24) (r : Block)
    (lines : Fin 21 → Line₁) (perm : Rows) :=
  let u := fun j => (line (lines (perm j))).val
  let v := fun j => (lines (perm j)).1.val
  ∃ l m n, Merge t u (leafA true b ∘ perm) (value (rootAt p 0)) l ∧
    Merge t u (leafB b ∘ perm) (value (rootAt p 1)) m ∧
    Merge t v (leafA false b ∘ perm) (value r) n ∧
    area (bytes b.val) 32440 347 (siblings u l) ∧
    area (bytes b.val) 43544 347 (siblings u m) ∧ area (bytes b.val) 54648 307 (siblings v n)

theorem accepted_openings (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ps : List Parts)
    (ev : Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      pub slices b s) ps (.ok (.Ok ()))) :
    ∃ p r lines x y prior,
      let actual := callsOf (Observed.merged_tree_pair_f5 b x (rootAt p 0) (rootAt p 1) s) H ++
        callsOf (Observed.merged_tree_f5 b y r 2#usize s) H
      ps.map keyBytes = prior ++ actual ∧ Sampled H (ps.map keyBytes) b p.queries lines ∧
      merged_keys_f5 p.queries = Result.ok x ∧
      merged_merkle_f5_loop (openRange 0#usize) x = Result.ok y ∧
      ∃ (perm : Rows), ∃ slots folded xs ys ks ts,
        Report H true slots xs (rootAt p 0) (rootAt p 1) ks (.Ok ()) ∧
        Report H false folded ys r r ts (.Ok ()) ∧
        OpeningMerges (history H (prior ++ merkleCalls (leafA true b ∘ perm)
          (leafB b ∘ perm) (leafA false b ∘ perm) ks ts)) b p r lines perm := by
  obtain ⟨run,_,log⟩ := (verifier_execution H h pub slices b s _ _).mp ⟨ps,ev,rfl⟩
  have valid := verifier_format pub slices b s run
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,r,_,prep,fin,trees,order⟩ :=
    verifier_segments H h pub slices b s _ ⟨(Observed.back_verify_unobserved_with_slices _ _ _ _).trans run,log⟩
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨x,y,_,first,last,_⟩ := opening_permutation p.queries
  rw [tree_suffix H h s b p r x y first last trees] at order
  have ord := order.trans (List.append_assoc _ _ _)
  obtain ⟨lines,good⟩ : ∃ lines, Sampled H (ps.map keyBytes) b p.queries lines := by
    rw [ord]
    exact sampled H h pub slices b s _ _ p _ _ valid ⟨prep,rfl⟩
  obtain ⟨perm,slots,folded,xs,ys,ks,ts,a,c,m⟩ :=
    merged_openings H h s b (by omega) p r lines good.1 trees
  refine ⟨p,r,lines,x,y,_,order,good,first,last,perm,slots,folded,xs,ys,ks,ts,a,c,?_⟩
  rw [history,List.reverse_append,List.map_append]
  exact m _ []

#print axioms tree_suffix
#print axioms accepted_openings
end
end V2.Refine
