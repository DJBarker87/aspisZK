import ClockRows
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {ks : List Bytes} {j : Script ks.reverse.length} {seen : List Coord}
    {c : ℕ} {d : Digest} {log : List (Fin ks.reverse.length)} {H : Bytes → Block}


theorem read_again {a b : Script Q} {x claims : Bytes} {s : Stops} {rs : List ℕ}
    (same : ∀ p ∈ rs.map stageOf, input t (a p.1 p.2).pos = input t (b p.1 p.2).pos) :
    rs.foldlM (step t a x claims s) d = rs.foldlM (step t b x claims s) d := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    have eq : step t a x claims s d r = step t b x claims s d r := by
      simp only [Sequential.step,same (stageOf r) (by simp)]
    rw [List.foldlM_cons,List.foldlM_cons,eq]
    exact congrArg (fun f => step t b x claims s d r >>= f)
      (funext fun _ => ih (fun p hp => same p (by simp [hp])))

theorem start_clock {data root : Bytes} (sz : data.length = 2037) (sr : root.length = 32)
    (read : input (history H ks) (j .copy 0).pos = header ++ data ++ root)
    (hit : (history H ks).lookup (header ++ data ++ root) = some d) :
    ∃ l, Progress e (history H ks) j [(.copy,0)] 1 d l ∧ l.length = 1 := by
  obtain ⟨free,parsed⟩ := parse_initial data root sz sr
  obtain ⟨a,prod,inp,out⟩ := original_producer (e := e) hit free
  have ke := (congrArg parse inp).trans parsed
  change key (history H ks) a = _ at ke
  refine ⟨[a],⟨.push a .nil prod ?_ (by decide) ?_,by simp [out],?_⟩,rfl⟩
  · rw [ke]; rfl
  · intro i k _ lab
    simp only [ke,label,decide_eq_true_eq] at lab
    rw [← lab.1,← lab.2]; decide
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨le_rfl,⟨a,0,digest (header ++ data ++ root) (header.length + 2037),[]⟩,?_,inp.trans read.symm⟩
    simp only [findSlot,ke,inp,and_self,↓reduceIte]

theorem recorded_parse {x claims data : Bytes} {s : Stops} {z : Digest}
    (ok : parseProof (history H ks) j x claims s data = some z) :
    ∃ l : List (Fin ks.reverse.length), ∃ recd : Recorded (history H ks) e l,
      l.length ≤ 91 ∧
      (∀ p ∈ (.copy,0)::rows.map stageOf,
        input (history H ks) (script recd p.1 p.2).pos = input (history H ks) (j p.1 p.2).pos) ∧
      parseProof (history H ks) (script recd) x claims s data = some z := by
  simp only [parseProof,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,gu,v,gv,init,hit,run⟩ := ok
  have valid : data.length = 2037 ∧ format x := by
    by_contra bad
    simp [guard,bad] at gu
  have sr : (slice x 16 32).length = 32 := by simp [slice,valid.2.1]
  have read : input (history H ks) (j .copy 0).pos = header ++ data ++ slice x 16 32 := by
    by_contra bad
    simp only [guard,bad,↓reduceIte] at gv
    contradiction
  obtain ⟨l,start,len⟩ := start_clock (e := e) (j := j) valid.1 sr read hit
  have good : ∀ p ∈ ([(.copy,0)] : List Coord), Visible p := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    unfold Visible
    decide
  obtain ⟨out,loc,time,bound⟩ := clock_rows start good clock_order run
  rw [len,clock_budget] at bound
  have complete : ∀ i k, k < arity i → (findSlot (history H ks) i k out).isSome := by
    intro i k hk
    obtain ⟨a,eq,_⟩ := loc _ (clock_coverage i k hk)
    rw [eq]; rfl
  let recd : Recorded (history H ks) e out := ⟨time,by omega,complete⟩
  have same (p : Coord) (mem : p ∈ (.copy,0)::rows.map stageOf) :
      input (history H ks) (script recd p.1 p.2).pos = input (history H ks) (j p.1 p.2).pos := by
    obtain ⟨a,eq,h⟩ := loc p mem
    rw [script,eq]; exact h
  refine ⟨out,recd,bound,same,?_⟩
  have first : input (history H ks) (script recd .copy 0).pos = header ++ data ++ slice x 16 32 :=
    (same (.copy,0) (by simp)).trans read
  simp only [parseProof,Option.bind_eq_bind,Option.bind_eq_some_iff]
  exact ⟨u,gu,v,by rw [first]; rw [read] at gv; exact gv,init,hit,
    (read_again (fun p hp => same p (List.mem_cons_of_mem _ hp))).trans run⟩

#print axioms read_again
#print axioms start_clock
#print axioms recorded_parse
end
end V2.Refine
