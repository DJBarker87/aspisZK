import AspisRR141WindowGuessing

/-! Joint example: the same two sources / salted leaves / parent / root and
opening shape as Round140, now with seeded sources. An eight-element alphabet
keeps B=3, W=1 non-vacuous. Coins and answers have literally the SAME type;
no encoding between alphabets is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141.Seeded
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139 AspisRR.Round141
attribute [local instance] Classical.propDecidable
abbrev A := Fin 8
abbrev I := (Fin 2 × A) ⊕ (A ⊕ (A × A))
abbrev Pi := A × A × A

def source (tag : Fin 2) (seed : A) : I := .inl (tag,seed)
def leaf (label : A) : I := .inr (.inl label)
def parent (a b : A) : I := .inr (.inr (a,b))
def shared : I → Prop := fun _ => False
def H : I → A := fun _ => 0

def honest (c : Unit → A) : Program I A Pi :=
  .ask (source 0 (c ())) (fun l0 => .ask (source 1 (c ())) (fun l1 =>
    .ask (leaf l0) (fun a => .ask (leaf l1) (fun b =>
      .ask (parent a b) (fun root => .done (l0,a,root))))))

def run (seed : A) (u : Nat → A) := fresh shared H u (honest (fun _ => seed)) 0

theorem run_formula (s : A) (u : Nat → A) :
    run s u = ([(source 0 s,u 0),(source 1 s,u 1),(leaf (u 0),u 2),
      (leaf (u 1),u 3),(parent (u 2) (u 3),u 4)],(u 0,u 2,u 4)) := by
  simp [run,honest,fresh,shared]

def det (pi : Pi) (i : I) : Option A := if i = leaf pi.1 then some pi.2.1 else none

def slots : Set Nat := {1,3}
def coins : Set Unit := Set.univ

theorem address_only : AddressOnly coins slots shared H honest := by
  intro c d u v h
  have h0 := h.2 0 (by simp [slots])
  have h2 := h.2 2 (by simp [slots])
  have h4 := h.2 4 (by simp [slots])
  refine ⟨?_,?_,?_,?_⟩
  · simp [honest,fresh,shared,h0,h2,h4]
  · simp [honest,fresh,shared]
  · rfl
  · intro j hj
    have hj1 : j ≠ 1 := by intro h; subst j; simp [slots] at hj
    have hj3 : j ≠ 3 := by intro h; subst j; simp [slots] at hj
    simp only [honest,fresh,shared,ite_false]
    match j with
    | 0 => simp [h0]
    | 1 => contradiction
    | 2 => simp [h2]
    | 3 => contradiction
    | 4 => simp [h4]
    | n+5 => simp

theorem coverage (s : A) : Coverage shared det (honest (fun _ => s)) H := by
  intro u
  change (∀ i a, det (run s u).2 i = some a → ¬shared i ∧ (i,a) ∈ (run s u).1) ∧ _
  have f : ∀ i a, det (run s u).2 i = some a → ¬shared i ∧ (i,a) ∈ (run s u).1 := by
    intro i a hd
    simp only [det,run_formula] at hd
    split_ifs at hd with hi
    · have ha := Option.some.inj hd
      subst i
      subst a
      simp [run_formula,shared]
  refine ⟨f,?_⟩
  intro i
  change ((det (run s u).2 i).isSome ↔ ∃ a, det (run s u).2 i = some a ∧ (i,a) ∈ (run s u).1)
  constructor
  · intro hs
    cases hd : det (run s u).2 i with
    | none => simp [hd] at hs
    | some a => exact ⟨a,hd,(f i a hd).2⟩
  · rintro ⟨a,hd,_⟩
    simp [hd]

/-- Windows in the abstract address constructor; each is one alphabet value.
The parent has two windows. Tags do not contain secret values. -/
def windows : I → List A
  | .inl (_,s) => [s]
  | .inr (.inl l) => [l]
  | .inr (.inr (a,b)) => [a,b]

/-- Rest = the three public/noncarrier answers. Block = seed, hidden label,
nonpublished leaf answer. Every coordinate is sampled once independently. -/
def tape (rest : Fin 3 → A) (v : Fin 3 → A) (j : Nat) : A :=
  if j = 0 then rest 0 else if j = 1 then v 1 else
  if j = 2 then rest 1 else if j = 3 then v 2 else
  if j = 4 then rest 2 else 0

theorem rest_product (rest : Fin 3 → A) (v w : Fin 3 → A) :
    SameRest coins slots (fun _ : Unit => v 0) (fun _ : Unit => w 0)
      (tape rest v) (tape rest w) := by
  constructor
  · simp [coins]
  · intro j hj
    have h1 : j ≠ 1 := by intro h; subst j; simp [slots] at hj
    have h3 : j ≠ 3 := by intro h; subst j; simp [slots] at hj
    simp [tape,h1,h3]

def hidden (rest : Fin 3 → A) (v : Fin 3 → A) : I → Prop :=
  Hidden shared det (run (v 0) (tape rest v)).2
    (freshCache shared (run (v 0) (tape rest v)).1)

/-- Whole-Hidden window map, including BOTH sources, not just leaf reads. -/
theorem window_map (rest : Fin 3 → A) (v : Fin 3 → A) (i : I)
    (hi : hidden rest v i) : ∃ k, v k ∈ windows i := by
  obtain ⟨_,hc,hd⟩ := hi
  simp only [run_formula] at hc hd
  simp only [det] at hd
  have ne : i ≠ leaf ((tape rest v) 0) := by
    intro h
    simp [h] at hd
  simp only [freshCache,shared,ite_false,cache,List.foldl_cons,List.foldl_nil,put] at hc
  split_ifs at hc with hp hl1 hs1 hs0
  · subst i
    exact ⟨2,by simp [windows,parent,tape]⟩
  · subst i
    exact ⟨1,by simp [windows,leaf,tape]⟩
  · subst i
    exact ⟨0,by simp [windows,source]⟩
  · subst i
    exact ⟨0,by simp [windows,source]⟩
  · exact False.elim (hc rfl)

/-- A one-window guessing suffix, with its full oracle answer retained. -/
def suffix (_ : Pi) : Program I A A := .ask (source 0 0) (fun a => .done a)

theorem blind (rest : Fin 3 → A) (v w : Fin 3 → A) :
    eval (programmed det (run (v 0) (tape rest v)).2 H)
      (suffix (run (v 0) (tape rest v)).2) =
    eval (programmed det (run (w 0) (tape rest w)).2 H)
      (suffix (run (w 0) (tape rest w)).2) :=
  programmed_blind coins slots shared H honest det suffix address_only
    _ _ _ _ (rest_product rest v w)

/-- Source reads are Hidden even when the leaves Alias. -/
theorem source_hidden (s : A) (u : Nat → A) :
    Hidden shared det (run s u).2 (freshCache shared (run s u).1) (source 0 s) := by
  simp [Hidden,shared,det,run_formula,freshCache,cache,put,source,leaf,parent]

/-- The old colliding tape still has Alias, independently of its seed. -/
def collisionTape (l : A) (j : Nat) : A := if j = 1 then l else if j = 3 then 1 else 0

theorem collision_is_alias (s : A) : Alias shared (run s (collisionTape 0)).1 := by
  simp [Alias,shared,run_formula,collisionTape,source,leaf,parent]

/-- The programmed opening ALWAYS equals the published value, including on
collision. Thus Round140.causal_joint_masses is about a different oracle. -/
theorem programmed_opening (s : A) (u : Nat → A) :
    programmed det (run s u).2 H (leaf (u 0)) = u 2 := by
  simp [programmed,det,run_formula]

/-- The two joint masses in the programmed replacement are both ZERO. -/
theorem repaired_joint_masses :
    (∀ s u, programmed det (run s u).2 H (leaf (run s u).2.1) = (run s u).2.2.1) ∧
    (∀ l : A, mean (fun s : A =>
      if programmed det (run s (collisionTape l)).2 H
        (leaf (run s (collisionTape l)).2.1) ≠ (run s (collisionTape l)).2.2.1
      then (1:ℚ) else 0) = 0) := by
  have point : ∀ s u, programmed det (run s u).2 H
      (leaf (run s u).2.1) = (run s u).2.2.1 := by
    intro s u
    simpa only [run_formula] using programmed_opening s u
  exact ⟨point,fun l => by simp [point,mean_const]⟩

#print axioms run_formula
#print axioms address_only
#print axioms coverage
#print axioms rest_product
#print axioms window_map
#print axioms blind
#print axioms source_hidden
#print axioms collision_is_alias
#print axioms programmed_opening
#print axioms repaired_joint_masses
end AspisRR.Round141.Seeded
