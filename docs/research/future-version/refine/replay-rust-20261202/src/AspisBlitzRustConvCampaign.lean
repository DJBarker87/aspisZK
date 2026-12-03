import AspisBlitzRustCampW2SharedLog

/-! First disagreement on the MODEL path, with a zero-query syntax filter.
No Rust completeness claim is a premise of these experiment identities. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConv
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2
attribute [local instance] Classical.propDecidable

variable {I A C : Type}

/-- S=true means reject locally. S has no oracle argument or effects. -/
def filtered (S : C → Bool) (V : C → Program I A Bool) (c : C) : Program I A Bool :=
  if S c then .done false else V c

theorem filtered_reads (S : C → Bool) (V : C → Program I A Bool)
    (H : I → A) (c : C) :
    (eval H (filtered S V c)).1.length ≤ (eval H (V c)).1.length := by
  cases hs : S c <;> simp [filtered, hs, eval]

/-- Direct verdict feedback. The Rust bit need not be reified as a Program.
Only adversary oracle reads enter own; verifier reads are private. -/
def direct (R : C → Bool) (adv : Adversary I A C) (H : I → A) :
    Nat → Log I A → List (C × Bool) → List (C × Bool)
  | 0, _, _ => []
  | n+1, own, hist =>
    let a := eval H (adv own hist)
    (a.2,R a.2) :: direct R adv H n (own ++ a.1) (hist ++ [(a.2,R a.2)])

/-- If views differ, a disagreeing submission is on the model path, before
any subsequent difference in the adversary's choices. Rejects are retained. -/
theorem views_eq_or_model_disagreement (V : C → Program I A Bool)
    (R : C → Bool) (adv : Adversary I A C) (H : I → A)
    (n : Nat) (own : Log I A) (hist : List (C × Bool)) :
    direct R adv H n own hist = interaction V id adv H n own hist ∨
      ∃ c b, (c,b) ∈ interaction V id adv H n own hist ∧ R c ≠ b := by
  induction n generalizing own hist with
  | zero => exact Or.inl rfl
  | succ n ih =>
    let a := eval H (adv own hist)
    let b := (eval H (V a.2)).2
    by_cases he : R a.2 = b
    · rcases ih (own ++ a.1) (hist ++ [(a.2,b)]) with same | ⟨c,v,mem,ne⟩
      · left
        change (a.2,R a.2) :: _ = (a.2,b) :: _
        rw [he]
        exact congrArg (List.cons (a.2,b)) same
      · right
        exact ⟨c,v,List.mem_cons_of_mem (a.2,b) mem,ne⟩
    · right
      exact ⟨a.2,b,List.mem_cons_self,he⟩

/-- Precise price of a converse: a disagreement needs an ACCEPTED forward
Bad or an ACCEPTED reverse Bad'. No union over bare Bad is necessary. -/
theorem filtered_disagreement (S : C → Bool) (model rust : C → Bool)
    (bad bad' : C → Prop)
    (rejects : ∀ c, S c = true → rust c = false)
    (forward : ∀ c, rust c = true → ¬ bad c → model c = true)
    (reverse : ∀ c, S c = false → model c = true → ¬ bad' c → rust c = true)
    (c : C) (ne : rust c ≠ (if S c then false else model c)) :
    (rust c = true ∧ bad c) ∨ (S c = false ∧ model c = true ∧ bad' c) := by
  cases hs : S c with
  | true => exact False.elim (ne (by simp [hs, rejects c hs]))
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false] at ne
    cases hr : rust c <;> cases hm : model c
    · exact False.elim (ne (hr.trans hm.symm))
    · right
      refine ⟨rfl,rfl,?_⟩
      by_contra hb
      have h := reverse c hs hm hb
      simp [hr] at h
    · left
      refine ⟨rfl,?_⟩
      by_contra hb
      have h := forward c hr hb
      simp [hm] at h
    · exact False.elim (ne (hr.trans hm.symm))

/-- A first disagreement is charged to a recorded MODEL prefix. This consumes
local coverage, not a Rust program/read bound or a campaign inequality. -/
theorem views_eq_or_prefix_collision
    (V : C → Program Bytes State Bool) (S : C → Bool) (R : C → Bool)
    (adv : Adversary Bytes State C) (H : Bytes → State) (k N : Nat) (iv : State)
    (covered : ∀ r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2,
      R r.context ≠ r.reply → BinCombinedMerkleCollision.Coll iv N (r.log, ())) :
    direct R adv H k [] [] = interaction (filtered S V) id adv H k [] [] ∨
      prefixCollision iv N (eval H (simulate (filtered S V) id adv k [] [] [])).2 := by
  rcases views_eq_or_model_disagreement (filtered S V) R adv H k [] [] with same | hit
  · exact Or.inl same
  · right
    obtain ⟨c,b,mem,ne⟩ := hit
    rw [← simulation_view (filtered S V) id adv H k [] [] []] at mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    have hc : r.context = c := congrArg Prod.fst eq
    have hb : r.reply = b := congrArg Prod.snd eq
    exact ⟨r,hr,covered r hr (by simpa only [hc,hb] using ne)⟩

/-- Transport of any event depending on the complete visible interaction.
This does NOT identify two separately defined transcript-cut extractors. -/
theorem campaign_event_containment
    (V : C → Program Bytes State Bool) (S : C → Bool) (R : C → Bool)
    (adv : Adversary Bytes State C) (H : Bytes → State) (k N : Nat) (iv : State)
    (covered : ∀ r ∈ (eval H (simulate (filtered S V) id adv k [] [] [])).2,
      R r.context ≠ r.reply → BinCombinedMerkleCollision.Coll iv N (r.log, ()))
    (event : List (C × Bool) → Prop) (hit : event (direct R adv H k [] [])) :
    event (interaction (filtered S V) id adv H k [] []) ∨
      BinCombinedMerkleCollision.Coll iv N
        (eval H (simulate (filtered S V) id adv k [] [] [])) := by
  rcases views_eq_or_prefix_collision V S R adv H k N iv covered with same | bad
  · exact Or.inl (same ▸ hit)
  · exact Or.inr (prefix_collision_in_full (filtered S V) id adv H k N iv bad)

#check filtered_reads
#print axioms filtered_reads
#check views_eq_or_model_disagreement
#print axioms views_eq_or_model_disagreement
#check filtered_disagreement
#print axioms filtered_disagreement
#check views_eq_or_prefix_collision
#print axioms views_eq_or_prefix_collision
#check campaign_event_containment
#print axioms campaign_event_containment
end AspisBlitzRustConv
