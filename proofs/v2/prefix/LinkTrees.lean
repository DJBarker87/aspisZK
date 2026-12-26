import LinkSteps

noncomputable section
namespace V2.Campaign.Links
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Redirect
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation "B" => V2.Refine.Block
variable {H : Bytes → B} {z : Exchange.Trace} {pub : Bytes} {a b c : B} {ks ls : List Bytes}


theorem branchKey (x y : Digest) : Linked z pub (Exchange.branch x y) :=
  .merkle (.inr ⟨x,y,rfl⟩)

theorem side (i : U32) (x y : Digest) : Linked z pub (sideKey i x y) := by
  unfold sideKey
  split <;> exact branchKey _ _

theorem layer {d nodes xs k r} (h : Sweep H d nodes xs k ks r) : All z pub ks := by
  induction h with
  | finish | short => simp [All]
  | @step x xs ys k l u v keys r hp _ ih =>
    have pair : Linked z pub u ∧ Linked z pub v := by
      cases hp
      · exact ⟨branchKey _ _,branchKey _ _⟩
      · exact ⟨side _ _ _,side _ _ _⟩
    apply join _ ih
    cases d <;> simp [All,Refine.calls,pair]

theorem parents {d nodes xs x y r} (h : Report H d nodes xs x y ks r) : All z pub ks := by
  have aux {n k l result} (tr : Traverse H d nodes n xs k l result) : All z pub l := by
    clear h
    induction tr with
    | endTree => simp [All]
    | short step => exact layer step
    | next step _ ih => exact join (layer step) ih
  rcases h with ⟨tr,_⟩ | ⟨_,_,tr,_⟩ <;> exact aux tr

theorem trees {proof : Slice U8} {p : PreparedF5W24} {s root}
    (len : 64472 ≤ proof.val.length)
    (lines : Fin 21 → Line₁) (queries : ∀ j, (at21 p.queries j).val = (line (lines j)).val)
    (ok : merged_merkle_f5 (Fwd8Param.V2.Refine.sha H) proof p root s = Result.ok (.Ok ())) :
    All z pub (Fwd8Param.V2.Refine.callsOf H
      (Fwd8Param.V2.Refine.Observed.merged_merkle_f5 H proof p root s) H) := by
  obtain ⟨perm,_,_,_,_,_,_,first,last,eq,_⟩ :=
    Fwd8Param.V2.Refine.exact_openings H (param_sha H) s proof len p root lines queries ok []
  rw [eq]
  have valid := opening_valid (bytes proof.val) (by rw [bytes_length]; omega)
  refine join (join (join ?_ (parents first)) ?_) (parents last)
  · intro k hk
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact .merkle (.inl (valid (perm j)).1)
    · exact .merkle (.inl (valid (perm j)).2.1)
  · intro k hk
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hk
    exact .merkle (.inl (valid (perm j)).2.2)

#print axioms trees
end V2.Campaign.Links
