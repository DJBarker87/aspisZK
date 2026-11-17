import AspisRR69AcceptedPositions
import AspisRR32ReuseSchedule

/-! Deterministic carrier transport only; no sampler law or historical cap. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round70
open AspisR1 AspisRR.RootCoverage
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Nat.choose

abbrev Raw := Fin 262144

def checked (kind : Nat) (u : Raw) : Nat :=
  if kind = 2 then u.val / 4 else u.val

def pullback (kind : Nat) (opened : Finset Nat) : Finset Raw :=
  Finset.univ.filter fun u => checked kind u ∈ opened

def choice (q : Fin 22 → Raw) : Finset Raw := Finset.univ.image q

theorem index_exact (q : Fin 22 → Raw) (kind : Nat) (pos : Fin 22) :
    OraclePortSelectedDraft.index q kind pos.val = checked kind (q pos) := by
  simp [OraclePortSelectedDraft.index,checked,Nat.mod_eq_of_lt pos.isLt]

theorem queries_injective (tr : RawCutTranscriptRun.ErasedPrefix)
    (q : Fin 22 → Raw) (h : OraclePortSelectedDraft.queries tr = some q) :
    Function.Injective q := by
  unfold OraclePortSelectedDraft.queries at h
  cases he : tr.rounds[31]? with
  | none => simp [he] at h
  | some mc =>
    rcases mc with ⟨m,c⟩
    rw [he] at h
    change (match c.1 with
      | .queries (.ok xs) => LiteralQueryRead.decode xs
      | _ => none) = some q at h
    cases hc : c.1 <;> rw [hc] at h
    all_goals try contradiction
    case queries result =>
      cases result with
      | error e => contradiction
      | ok xs => exact (LiteralQueryRead.decode_success xs q h).2

theorem choice_legal (q : Fin 22 → Raw) (hq : Function.Injective q) :
    choice q ∈ choices 22 := by
  simp [choices,choice,Finset.mem_powersetCard,Finset.card_image_of_injective _ hq]

theorem subset_exact (q : Fin 22 → Raw) (kind : Nat) (opened : Finset Nat) :
    choice q ⊆ pullback kind opened ↔
      ∀ pos : Fin 22, OraclePortSelectedDraft.index q kind pos.val ∈ opened := by
  simp [choice,pullback,Finset.image_subset_iff,index_exact]

theorem folded_exact (opened : Finset Nat) (u : Raw) :
    u ∈ pullback 2 opened ↔ u.val ∈ CampaignAccounting.foldedPullback opened := by
  simp only [pullback,Finset.mem_filter,Finset.mem_univ,true_and,checked,ite_true,
    CampaignAccounting.foldedPullback,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
  constructor
  · intro h
    exact ⟨u.val/4,h,u.val%4,by omega,by omega⟩
  · rintro ⟨x,hx,r,hr,eq⟩
    have : u.val/4 = x := by omega
    simpa [this] using hx

/-- Duplicated checked parents are retained, never declared distinct. -/
theorem folded_duplicates (u v : Raw) :
    checked 2 u = checked 2 v ↔ u.val/4 = v.val/4 := by rfl

theorem pullback_card (kind : Nat) (opened : Finset Nat) :
    (pullback kind opened).card ≤ if kind = 2 then opened.card * 4 else opened.card := by
  have inj : Function.Injective (fun u : Raw => u.val) := Fin.val_injective
  have card : ((pullback kind opened).image (fun u => u.val)).card =
      (pullback kind opened).card := Finset.card_image_of_injective _ inj
  rw [← card]
  split_ifs with h
  · subst kind
    exact (Finset.card_le_card (by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact (folded_exact opened u).mp hu)).trans
        (CampaignAccounting.foldedPullback_card opened)
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    simpa [pullback,checked,h] using hu

/-- Exact finite counting envelope on raw challenges, including folded fibres. -/
theorem counting (kind : Nat) (opened : Finset Nat) :
    ((covered 22 (pullback kind opened)).card : ℚ) /
        (choices (Pos := Raw) 22).card =
      (Nat.choose (pullback kind opened).card 22 : ℚ) / Nat.choose 262144 22 := by
  have h := reused_root_coverage 22 (pullback kind opened)
  rw [Fintype.card_fin] at h
  exact h

/-- Obligation 5's exact output becomes coverage of the RAW 22-choice.
The injectivity premise here is derived from Candidate below. -/
theorem covered_exact (z : Round56.Observation) (q : Fin 22 → Raw)
    (kind : Nat) (id : Repaired.CommitmentId) (hq : Function.Injective q) :
    Round69.Covered' z q kind id ↔
      choice q ∈ covered 22 (pullback kind
        (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) := by
  rw [Round69.kernel_covered_iff]
  have legal := choice_legal q hq
  simp only [legal,true_and,subset_exact,Round69.Covered',Round69.available_exact]

/-- The SAME accepted candidate supplies the strict decoder rule, without a
new distinctness, freshness, uniformity or folded-parent premise. -/
theorem candidate_transport (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Raw) (kind k : Nat)
    (v : VisitTrace.Invocation PVSim.Round23.Provenance.SRun) (id : Repaired.CommitmentId)
    (candidate : Round56.Candidate D z p q kind k v) :
    choice q ∈ choices 22 ∧
      (Round69.Covered' z q kind id ↔
        choice q ∈ covered 22 (pullback kind
          (Round69.openedPositions z.2.2.2 z.2.2.2.length id))) := by
  have hq := queries_injective _ q candidate.2.1
  exact ⟨choice_legal q hq,covered_exact z q kind id hq⟩

#print axioms index_exact
#print axioms queries_injective
#print axioms choice_legal
#print axioms subset_exact
#print axioms folded_exact
#print axioms folded_duplicates
#print axioms pullback_card
#print axioms counting
#print axioms covered_exact
#print axioms candidate_transport
end AspisRR.Round70
end
