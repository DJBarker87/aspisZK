import F2MorningSharedRootInventory
import MultiSeed

/-! Support transfer for exact dependent draws. Zero-weight entries
retain their list-support membership, as in the existing proof guards. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1200

noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open AspisRR.Table
open V1Close PTOP PTOP.LinkModel PTOP.ComposeReadback50P PTOP.ComposeChallenge40P
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.ComposeFactor33P PTOP.ComposeReplayX
open PVSim.Causal AspisV8R19.SourceDuplexStep

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ Fintype.card supportT publicJoint publicTCReader publicIssued

theorem law_mem_bind_iff {A B : Type} (L : Law A) (f : A → Law B) (b : B) :
    b ∈ (bind L f).weights.map Prod.fst ↔
      ∃ a, a ∈ L.weights.map Prod.fst ∧ b ∈ (f a).weights.map Prod.fst := by
  constructor
  · intro h
    obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
  · rintro ⟨a, ha, hb⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map.mpr ⟨(y.1, x.2 * y.2),
      List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩, rfl⟩

theorem law_mem_push_iff {A B : Type} (L : Law A) (f : A → B) (b : B) :
    b ∈ (push L f).weights.map Prod.fst ↔
      ∃ a, a ∈ L.weights.map Prod.fst ∧ f a = b := by
  constructor
  · intro h
    obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨(f x.1, x.2), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

theorem law_mem_tape_iff {A : Type} (L : Law A) :
    ∀ (n : Nat) (t : Fin n → A),
      t ∈ (tapeLaw L n).weights.map Prod.fst ↔ ∀ i, t i ∈ L.weights.map Prod.fst := by
  intro n
  induction n with
  | zero =>
    intro t
    have he : t = Fin.elim0 := funext fun i => Fin.elim0 i
    subst t
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; simp only [tapeLaw, point, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  | succ n ih =>
    intro t
    rw [tapeLaw, law_mem_bind_iff]
    constructor
    · rintro ⟨a, ha, hTail⟩
      obtain ⟨tail, ht, rfl⟩ := (law_mem_push_iff _ _ _).mp hTail
      refine Fin.cases ?_ (fun i => ?_)
      · simpa only [Fin.cons_zero] using ha
      · simpa only [Fin.cons_succ] using (ih tail).mp ht i
    · intro h
      refine ⟨t 0, h 0, (law_mem_push_iff _ _ _).mpr ⟨Fin.tail t, (ih _).mpr (fun i => h i.succ), ?_⟩⟩
      exact Fin.cons_self_tail t

theorem law_mem_pi_of_coordinates :
    ∀ n (A : Fin n → Type) (L : ∀ i, Law (A i)) (t : ∀ i, A i),
      (∀ i, t i ∈ (L i).weights.map Prod.fst) → t ∈ (ManySpend.Multi.piLaw n A L).weights.map Prod.fst := by
  intro n
  induction n with
  | zero =>
    intro A L t h
    have he : t = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    subst t
    simp only [ManySpend.Multi.piLaw, point, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  | succ n ih =>
    intro A L t h
    rw [ManySpend.Multi.piLaw, law_mem_bind_iff]
    refine ⟨t 0, h 0, (law_mem_push_iff _ _ _).mpr
      ⟨fun i => t i.succ, ih _ _ _ (fun i => h i.succ), ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem law_mem_uniform {A : Type} [Fintype A] [Nonempty A] (a : A) :
    a ∈ (uniformLaw A).weights.map Prod.fst := by
  rw [uniformLaw, ofWeights, List.map_map]
  exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

theorem rootAttempt_mem_original (p : RowParams pivot F E) (a : RootAttempt p) :
    a ∈ (publicSeedLaw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint).weights.map
      Prod.fst := by
  rw [← rootAttemptGiven_factored p, law_mem_bind_iff]
  refine ⟨a.tc, law_mem_uniform (A := RootTC) a.tc, ?_⟩
  rw [rootAttemptGiven, law_mem_bind_iff]
  refine ⟨a.tr, law_mem_uniform a.tr, ?_⟩
  rw [law_mem_bind_iff]
  refine ⟨a.joint, law_mem_uniform a.joint, ?_⟩
  rw [law_mem_push_iff]
  let _ : Nonempty (FieldSeed pivot p.g p.base p.words p.tower p.ext p.terminal p.queryPoint p.foldPoint a.tc) := ⟨a.fields⟩

  exact ⟨a.fields, law_mem_uniform a.fields, by cases a; rfl⟩

theorem rootTape_mem_original (p : RowParams pivot F E) (t : RowTape p) :
    t ∈ (publicTapeLaw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint).weights.map
      Prod.fst := by
  rw [publicTapeLaw, law_mem_tape_iff]
  intro i
  exact rootAttempt_mem_original p (t i)

#print axioms law_mem_tape_iff
#print axioms law_mem_pi_of_coordinates
#print axioms rootTape_mem_original
end AspisE2E.F2Morning
