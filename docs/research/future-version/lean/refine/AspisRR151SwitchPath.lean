import AspisRR151Switch

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151.Switch
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev J := Fin 5 ⊕ Unit
abbrev Sample := (j : J) → Alphabet A A (Fin 5) Unit j
abbrev X := I → A

def e : (X × Sample) ≃ Round149.Space I A Unit A 5 where
  toFun z := ((fun _ => z.2 (.inr ())),z.1,fun j => z.2 (.inl j))
  invFun z := (z.2.1,fun j => match j with | .inl j => z.2.2 j | .inr c => z.1 c)
  left_inv z := by apply Prod.ext; rfl; funext j; cases j <;> rfl
  right_inv z := by rfl

def ci (_ : X) (u : Sample) : Unit → A := fun _ => u (.inr ())
def ti (_ : X) (u : Sample) : Nat → A := Round141.extend 0 (fun j => u (.inl j))
def g (_ : X) (u : Sample) : Bool := decide (u (.inl 0) = (0:A))
def actual (_ : X) (u : Sample) : Finset J :=
  {.inr (), if u (.inl 0) = (0:A) then .inl 0 else if q (u (.inl 0)) then .inl 1 else .inl 2}
def ext (_ : X) (stop : Bool) (u : Sample) : Finset J :=
  {.inr (), if stop then .inl 0 else if q (u (.inl 0)) then .inl 1 else .inl 2}
def coins (_ : X) (_ : Sample) : Set Unit := {()}
def slots (_ : X) (u : Sample) : Set Nat :=
  {if u (.inl 0) = (0:A) then 0 else if q (u (.inl 0)) then 1 else 2}

def wa : I → List A
  | .inr (.inr (_,s)) => [s]
  | _ => []
def wk : I → List A
  | .inl s => [s]
  | .inr (.inl (_,s)) => [s]
  | _ => []
def windows (j : J) : I → List (Alphabet A A (Fin 5) Unit j) :=
  match j with | .inl _ => wa | .inr _ => wk

theorem extension_stable (x : X) (l : Bool) : Stable (ext x l) := by
  intro u j hj a
  cases l
  · have ne : (.inl 0 : J) ≠ j := by
      cases hq : q (u (.inl 0)) <;> simp [ext,hq] at hj
      all_goals rcases hj with rfl | rfl <;> decide
    simp [ext,Function.update_of_ne ne]
  · rfl

theorem extension_agrees (x : X) (u : Sample) : ext x (g x u) u = actual x u := by
  by_cases h : u (.inl 0) = (0:A) <;> simp [ext,g,actual,h]

theorem actual_sizes (x : X) (u : Sample) : leftCount (actual x u) = 1 ∧ rightCount (actual x u) = 1 := by
  by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
    norm_num [actual,h,hq,leftCount,rightCount]
  all_goals decide

theorem count (x : X) : (Round150.classes (g x)).card ≤ 2 :=
  (Finset.card_le_univ _).trans (by decide)

theorem split (x : X) (u v : Sample) (rest : ∀ j, j ∉ actual x u → v j = u j) :
    Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v) := by
  constructor
  · intro j hj; cases j; simp [coins] at hj
  · intro j hj
    match j with
    | 0 =>
      have ne : (.inl 0 : J) ∉ actual x u := by
        by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
          simpa [actual,slots,h,hq] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | 1 =>
      have ne : (.inl 1 : J) ∉ actual x u := by
        by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
          simpa [actual,slots,h,hq] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | 2 =>
      have ne : (.inl 2 : J) ∉ actual x u := by
        by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
          simpa [actual,slots,h,hq] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | 3 =>
      have ne : (.inl 3 : J) ∉ actual x u := by
        by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
          simpa [actual,slots,h,hq] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | 4 =>
      have ne : (.inl 4 : J) ∉ actual x u := by
        by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
          simpa [actual,slots,h,hq] using hj
      simpa [ti,Round141.extend] using (rest _ ne).symm
    | j+5 => simp [ti,Round141.extend,Nat.add_comm]

theorem shape_formula (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round150.pathShape S H u (honest c) =
      if u 0 = 0 then (1,[Round146.Mode.renew]) else
        (5,[.renew,.renew,.renew,.renew,.renew]) := by
  simp only [Round150.pathShape,run_formula]
  by_cases h : u 0 = 0 <;> simp [h,trace,honest,S]

theorem address_only : AddressOnly coins slots ci ti g S (fun x => x) honest := by
  constructor
  · intro x u v hg rest _ _
    have guard : (u (.inl 0) = (0:A) ↔ v (.inl 0) = (0:A)) := by simpa [g] using hg
    by_cases h : u (.inl 0) = (0:A)
    · have hv := guard.mp h
      refine ⟨by simp [run_formula,ti,Round141.extend,h,hv],?_,?_,?_⟩
      · simp [shape_formula,ti,Round141.extend,h,hv]
      · simp [run_formula,ti,Round141.extend,S,h,hv] <;> repeat' constructor
      · intro j hj
        cases j
        · simp [slots,h] at hj
        · simp [run_formula,ti,Round141.extend,h,hv]
    · have hv : v (.inl 0) ≠ (0:A) := fun hh => h (guard.mpr hh)
      have h0 : u (.inl 0) = v (.inl 0) := by
        simpa [ti,Round141.extend] using rest.2 0 (by cases hq₀ : q (u (.inl 0)) <;> simp [slots,h,hq₀])
      have h3 : u (.inl 3) = v (.inl 3) := by
        simpa [ti,Round141.extend] using rest.2 3 (by cases hq₀ : q (u (.inl 0)) <;> simp [slots,h,hq₀])
      have h4 : u (.inl 4) = v (.inl 4) := by
        simpa [ti,Round141.extend] using rest.2 4 (by cases hq₀ : q (u (.inl 0)) <;> simp [slots,h,hq₀])
      cases hq : q (u (.inl 0))
      · have h1 : u (.inl 1) = v (.inl 1) := by
          simpa [ti,Round141.extend] using rest.2 1 (by simp [slots,h,hq])
        refine ⟨by simp [run_formula,ti,Round141.extend,h,hv,← h0,hq,← h1,← h3],?_,?_,?_⟩
        · simp [shape_formula,ti,Round141.extend,h,hv]
        · simp [run_formula,ti,Round141.extend,S,h,hv] <;> repeat' constructor
        · intro j hj
          match j with
          | 0 => simpa [run_formula,ti,Round141.extend,h,hv] using h0
          | 1 => simpa [run_formula,ti,Round141.extend,h,hv] using h1
          | 2 => simp [slots,h,hq] at hj
          | 3 => simpa [run_formula,ti,Round141.extend,h,hv] using h3
          | 4 => simpa [run_formula,ti,Round141.extend,h,hv] using h4
          | j+5 => simp [run_formula,ti,Round141.extend,h,hv]
      · have h2 : u (.inl 2) = v (.inl 2) := by
          simpa [ti,Round141.extend] using rest.2 2 (by simp [slots,h,hq])
        refine ⟨by simp [run_formula,ti,Round141.extend,h,hv,← h0,hq,← h2,← h4],?_,?_,?_⟩
        · simp [shape_formula,ti,Round141.extend,h,hv]
        · simp [run_formula,ti,Round141.extend,S,h,hv] <;> repeat' constructor
        · intro j hj
          match j with
          | 0 => simpa [run_formula,ti,Round141.extend,h,hv] using h0
          | 1 => simp [slots,h,hq] at hj
          | 2 => simpa [run_formula,ti,Round141.extend,h,hv] using h2
          | 3 => simpa [run_formula,ti,Round141.extend,h,hv] using h3
          | 4 => simpa [run_formula,ti,Round141.extend,h,hv] using h4
          | j+5 => simp [run_formula,ti,Round141.extend,h,hv]
  · intro x u j hj
    by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
      simp [slots,h,hq] at hj <;> subst j <;>
      simp [trace,honest,ci,ti,Round141.extend,S,h,source,saltSource,leaf,put]

theorem window_map (x : X) (u : Sample) (i : I)
    (hi : Round139.Hidden S det (run S x (ti x u) (honest (ci x u))).2
      (Round139.freshCache S (run S x (ti x u) (honest (ci x u))).1) i) :
    ∃ j ∈ actual x u, u j ∈ windows j i := by
  have read : ∃ a, (i,a) ∈ (run S x (ti x u) (honest (ci x u))).1 := by
    apply (cache_domain _ i).mp
    simpa [Round139.freshCache,S] using hi.2.1
  obtain ⟨a,read⟩ := read
  by_cases h : u (.inl 0) = (0:A)
  · simp only [run_formula,ti,Round141.extend,ci] at read
    simp [h] at read
    obtain ⟨rfl,_⟩ := read
    exact ⟨.inr (),by simp [actual],by simp [windows,wk,source]⟩
  · simp [run_formula,ti,Round141.extend,ci,h] at read
    rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨.inr (),by simp [actual],by simp [windows,wk,source]⟩
    · exact ⟨.inr (),by simp [actual],by simp [windows,wk,saltSource]⟩
    · exact ⟨.inr (),by simp [actual],by simp [windows,wk,saltSource]⟩
    · cases hq : q (u (.inl 0))
      · simpa [run_formula,ti,Round141.extend,h,hq,det] using hi.2.2
      · exact ⟨.inl 1,by simp [actual,h,hq],by simp [windows,wa,leaf]⟩
    · cases hq : q (u (.inl 0))
      · exact ⟨.inl 2,by simp [actual,h,hq],by simp [windows,wa,leaf]⟩
      · simpa [run_formula,ti,Round141.extend,h,hq,det] using hi.2.2

theorem budget (x : X) (u : Sample) (j : J) :
    ((eval (Round139.programmed det (run S x (ti x u) (honest (ci x u))).2 x)
      (post (run S x (ti x u) (honest (ci x u))).2 (eval x pre).2)).1.flatMap
        (fun r => windows j r.1)).length ≤ widths 1 0 j := by
  by_cases h : u (.inl 0) = (0:A) <;> cases j <;>
    simp [run_formula,ti,Round141.extend,h,post,pre,eval,windows,wa,wk,leaf,widths]

theorem joint_satisfier : PathCertificate S (0:A) 5 2 pre honest post det e (fun x => x)
    g actual ext coins slots windows (widths 1 0) := by
  refine ⟨bounded,valid,coverage,(fun _ _ => rfl),count,extension_stable,extension_agrees,
    split,address_only,window_map,budget,?_⟩
  intro j; cases j <;> norm_num [widths,Alphabet,alphabetFinite]

theorem bound_instance : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) ≤ 2/3 := by
  have b := composed_hidden_two_kind_bound S (0:A) 5 2 1 1 1 0 pre honest post det e
    (fun x => x) g actual ext coins slots windows joint_satisfier
    (fun x u => (actual_sizes x u).1.le) (fun x u => (actual_sizes x u).2.le)
    (by norm_num) (by norm_num) emptyAnswers emptyAnswers emptyCoins emptyCoins addressing
  norm_num at b ⊢
  exact b

#print axioms e
#print axioms extension_stable
#print axioms extension_agrees
#print axioms actual_sizes
#print axioms count
#print axioms split
#print axioms address_only
#print axioms window_map
#print axioms budget
#print axioms joint_satisfier
#print axioms bound_instance
end AspisRR.Round151.Switch
