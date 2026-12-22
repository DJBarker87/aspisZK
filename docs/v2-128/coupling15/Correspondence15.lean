import Journal15
noncomputable section
namespace V2.Coupling.Fifteen.Pool
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine Settlement History Fourteen
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open V2.Campaign.Meter
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)

private theorem separate {a b : Reads} (all : supplied (a ++ b)) :
    supplied a ∧ supplied b := List.forall_mem_append.mp all

include sha spec
theorem lostCall {rs : Reads} (bad : Aborted rs) (io : supplied rs) :
    ∃ i, recorded H i = keysOf rs := by
  cases bad with
  | begin => exact ⟨.outer .empty (by simp [runs,split]),rfl⟩
  | delivery a => exact ⟨.outer (.carrier (keyBytes a.1)) (by simp [runs,split]),rfl⟩
  | marker a b =>
    exact ⟨.outer (.marker (keyBytes a.1) (keyBytes b.1)) (by simp [runs,split]),rfl⟩
  | inside a b p => exact ⟨.paused (keyBytes a.1) (keyBytes b.1) p,rfl⟩
  | after a b c l post t short =>
    have sub : supplied l := fun r m => io r
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
    obtain ⟨hit,eq⟩ := success H sha spec t sub
    have live : Settlement.actual c ≠ .div := by rw [hit]; exact ok_not_div
    have e : keysOf (a :: b :: (l ++ post)) =
        keyBytes a.1 :: keyBytes b.1 :: (Settlement.keys H c ++ keysOf post) := by
      rw [← eq]
      simp only [keysOf,List.map_cons,List.map_append]
    rw [e]
    generalize en : keysOf post = ks
    have hn : ks.length ≤ 2 := by simpa [← en,keysOf]
    match ks with
    | [] => exact ⟨.outer (.verifier (keyBytes a.1) (keyBytes b.1) c)
        (by simpa [runs,split] using live),by simp [History.recorded,History.inputs,History.split]⟩
    | [d] => exact ⟨.outer (.adapter (keyBytes a.1) (keyBytes b.1) c d)
        (by simpa [runs,split] using live),by simp [History.recorded,History.inputs,History.split]⟩
    | [d,f] => exact ⟨.outer (.returned (keyBytes a.1) (keyBytes b.1) c d f)
        (by simpa [runs,split] using live),by simp [History.recorded,History.inputs,History.split]⟩
    | _::_::_::_ => simp at hn

theorem lostCalls (xs : List Reads) (bad : ∀ l ∈ xs, Aborted l) (io : supplied xs.flatten) :
    ∃ ts, ts.length = xs.length ∧ poolBytes H ts = keysOf xs.flatten := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at bad
    rw [List.flatten_cons] at io
    obtain ⟨a,b⟩ := separate io
    obtain ⟨i,eq⟩ := lostCall H sha spec bad.1 a
    obtain ⟨ts,n,rest⟩ := ih bad.2 b
    refine ⟨i::ts,by simp [n],?_⟩
    unfold poolBytes at *
    rw [List.flatMap_cons,eq,rest,List.flatten_cons]
    simp only [keysOf,List.map_append]

variable {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  {rb : PoolRefBytes24} {s t : Funds5P.State} {es : List Funds10.Event} {rs : Reads} {m : ℕ}

theorem correspondence (run : Rows p sys v cb cl s t es rs m) (io : supplied rs) :
    ∃ xs ts, Recorded p sys v cb cl s t xs ∧ Expand H xs ts ∧
      xs.flatMap effects = es ∧ ts.length = m ∧ poolBytes H ts = keysOf rs := by
  induction run with
  | nil => exact ⟨[],[],.nil _,.nil,rfl,rfl,rfl⟩
  | spend a step _ ih =>
    obtain ⟨left,right⟩ := separate io
    obtain ⟨xs,ts,r,h,e,n,k⟩ := ih right
    obtain ⟨ok,eq,_⟩ := complete H sha spec a left
    have live : Settlement.actual (inner a.c) ≠ .div := by
      rw [show Settlement.actual (inner a.c) = .ok (.Ok ()) from ok.2.1]
      exact ok_not_div
    refine ⟨_,_,.root (keyBytes a.a.1) (keyBytes a.b.1) (keyBytes a.d.1) (keyBytes a.f.1)
      step r,.spend ok (by simpa [runs,split] using live) h,?_,by simp [n],?_⟩
    · simp only [List.flatMap_cons,effects,e,List.singleton_append]
    · unfold poolBytes at *
      rw [List.flatMap_cons,k]
      rw [show ∀ x y, keysOf (x ++ y) = keysOf x ++ keysOf y by
        intros; simp only [keysOf,List.map_append],eq]
      simp [History.recorded,History.inputs,History.split]
  | other empty step _ ih =>
    obtain ⟨xs,ts,r,h,e,n,k⟩ := ih io
    exact ⟨_,_,.root [] [] [] [] step r,.other empty h,
      by simp only [List.flatMap_cons,effects,e,List.singleton_append],n,k⟩
  | fees step own _ ih =>
    obtain ⟨xs,ts,r,h,e,n,k⟩ := ih io
    exact ⟨_,_,.fees step own r,.fees h,e,n,k⟩
  | rollback ys failed step own _ ih =>
    obtain ⟨left,right⟩ := separate io
    obtain ⟨xs,ts,r,h,e,n,k⟩ := ih right
    obtain ⟨us,num,eq⟩ := lostCalls H sha spec ys failed left
    refine ⟨_,_,.rollback us step own r,.rollback us h,e,by rw [List.length_append,n,num],?_⟩
    unfold poolBytes at *
    rw [List.flatMap_append,eq,k]
    simp only [keysOf,List.map_append]

theorem replayRows (run : Rows p sys v cb cl s t es rs m) (io : supplied rs)
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl) (z : Trace) (ok : Consistent (block ∘ H) z) :
    FundsW24 p v s t es ∧ ∃ xs ts, Recorded p sys v cb cl s t xs ∧
      Expand H xs ts ∧ xs.flatMap effects = es ∧ (xs.flatMap lost).Sublist ts ∧
      attempts xs = m ∧ replay H ts z = log rs ++ z ∧
      Consistent (block ∘ H) (log rs ++ z) ∧ (log rs ++ z).length ≤ z.length + 1373*m := by
  obtain ⟨xs,ts,r,h,e,n,k⟩ := correspondence H sha spec run io
  obtain ⟨funds,eq,con,cost⟩ := journal H sha spec sdk run io z ok
  obtain ⟨cnt,sub⟩ := account H h
  exact ⟨funds,xs,ts,r,h,e,sub,cnt.symm.trans n,by
    rw [(countHistory H sha ts z ok).1,eq,← k]; rfl,con,cost⟩
#print axioms lostCall
#print axioms lostCalls
#print axioms correspondence
#print axioms replayRows
end V2.Coupling.Fifteen.Pool
