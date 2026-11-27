import AspisRR202Inject

/-! Round 202, item 1 (second part): the alias events on the oracles of round 199's case
split.

`TreeAlias tape C K` is the event, on the canonical blocks of the run of `genN` at the oracle
`K`, that the tree log of some honest call has a repeated address, or that two different
calls read the same tree address.
* `treeAlias_in_collision`: with global salt injectivity of `K` (`SaltsInj`) and the consumer's
  first-read budget, `TreeAlias` implies round 56's `Collision` of the run.
* `saltsInj_of_vals`: a vector of answers at the derivation addresses that is injective
  (round 199's `Function.Injective (tauEquiv n tau).2`) is `SaltsInj`; `treeAlias_Kst` is the
  statement on the staged oracle of the injective branch.
* `treeAlias_Ktau`: on the pre-sampled oracle `Ktau H tau` with distinct seeds there is no
  injectivity premise: the non-injective branch is round 199's `salt_noninj_collision`, the
  injective branch is `treeAlias_in_collision`.
* `staged_collision_le`: the injective-branch staged mass of `Collision` is at most the
  whole collision mass of the experiment (round 198's `average_mass_staged`).
No term is added to the charging table. No restriction on what the adversary submits or
queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round202
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
attribute [local instance] Classical.propDecidable

/-- An in-tree alias, or an address read in the tree logs of two different calls. -/
def TreeAlias {n : Nat} (tape : Nat → State) (C : CampN n) (K : Bytes → State) : Prop :=
  (∃ S CL v, Blk.call S CL v ∈ cb tape K C ∧
    ¬ ((Round163Core.indexedLog (saltsN tape v.history)
      (baseN v.history.replies.length) K 18 0).map Prod.fst).Nodup) ∨
  (∃ S CL v S' CL' v', Blk.call S CL v ∈ cb tape K C ∧ Blk.call S' CL' v' ∈ cb tape K C ∧
    v.history.replies.length ≠ v'.history.replies.length ∧ ∃ x : Bytes,
    x ∈ (Round163Core.indexedLog (saltsN tape v.history)
      (baseN v.history.replies.length) K 18 0).map Prod.fst ∧
    x ∈ (Round163Core.indexedLog (saltsN tape v'.history)
      (baseN v'.history.replies.length) K 18 0).map Prod.fst)

theorem treeAlias_in_collision {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval K (erase (genN tape C D))).1 ≤ Q)
    (hinj : SaltsInj n tape K) (h : TreeAlias tape C K) :
    Round56.Collision iv Q (run K (genN tape C D)) := by
  rcases h with ⟨S, CL, v, mem, dup⟩ | ⟨S, CL, v, S', CL', v', mem, mem', hne, x, hx, hx'⟩
  · exact alias_in_collision_global tape C D K iv Q budget hinj S CL v mem dup
  · exact cross_alias_in_collision tape C D K iv Q budget hinj S CL v mem S' CL' v' mem' hne x hx hx'

/-- Injective answers at the derivation addresses make the oracle `SaltsInj`. -/
theorem saltsInj_of_vals {n : Nat} (τ : Fin n → Coord)
    (inj : Function.Injective (tauEquiv n τ).2) (t : Nat → State) (K : Bytes → State)
    (hv : ∀ (a : Fin n) (p : Fin KK), K (deriveN t a p) = (τ a).2 p) : SaltsInj n t K := by
  intro a b p q ha hb hp hq e
  have e1 := hv ⟨a, ha⟩ ⟨p, hp⟩
  have e2 := hv ⟨b, hb⟩ ⟨q, hq⟩
  have e3 : (τ ⟨a, ha⟩).2 ⟨p, hp⟩ = (τ ⟨b, hb⟩).2 ⟨q, hq⟩ := by
    rw [← e1, ← e2]; exact e
  have e4 : finProdFinEquiv ((⟨a, ha⟩ : Fin n), (⟨p, hp⟩ : Fin KK)) =
      finProdFinEquiv ((⟨b, hb⟩ : Fin n), (⟨q, hq⟩ : Fin KK)) :=
    inj (by rw [vals_eq, vals_eq]; exact e3)
  have e5 := finProdFinEquiv.injective e4
  obtain ⟨h1, h2⟩ := Prod.mk.inj e5
  exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

/-- On the staged oracle of the injective branch, an alias lies inside `Collision`. -/
theorem treeAlias_Kst {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (H : Bytes → State)
    (budget : firstReads emptyTable
      (eval (Kst τ labels H) (erase (genN (tapeOf τ) C D))).1 ≤ Q)
    (h : TreeAlias (tapeOf τ) C (Kst τ labels H)) :
    Round56.Collision iv Q (run (Kst τ labels H) (genN (tapeOf τ) C D)) :=
  treeAlias_in_collision (tapeOf τ) C D (Kst τ labels H) iv Q budget
    (saltsInj_of_vals τ inj _ _ (fun a p => Kst_derivation τ hg inj labels H a p)) h

/-- On the pre-sampled oracle with distinct seeds there is no injectivity premise: the
non-injective branch is round 199's `salt_noninj_collision`. -/
theorem treeAlias_Ktau {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (H : Bytes → State)
    (budget : firstReads emptyTable
      (eval (Ktau H τ) (erase (genN (tapeOf τ) C D))).1 ≤ Q)
    (h : TreeAlias (tapeOf τ) C (Ktau H τ)) :
    Round56.Collision iv Q (run (Ktau H τ) (genN (tapeOf τ) C D)) := by
  by_cases inj : Function.Injective (tauEquiv n τ).2
  · exact treeAlias_in_collision (tapeOf τ) C D (Ktau H τ) iv Q budget
      (saltsInj_of_vals τ inj _ _ (fun a p => Ktau_at H τ hg a p)) h
  · exact salt_noninj_collision C D iv Q H τ hg inj budget

/-- The staged mass of `Collision` on the injective branch is at most the whole collision
mass of the experiment. -/
theorem staged_collision_le {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if Round56.Collision iv Q r.2 then (1 : ℚ) else 0))
      else 0) ≤
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round56.Collision iv Q) else 0) := by
  rw [average_mass_staged C D (Round56.Collision iv Q)]
  apply FS.mean_mono
  intro τ
  have lb : ∀ (tab : Table Bytes State),
      0 ≤ lazyMean (Round104.materialize (genN (tapeOf τ) C D)) tab
        (fun r => if Round56.Collision iv Q r.2 then (1 : ℚ) else 0) :=
    fun tab => (AspisRR.LazyContext.bounds _ _ _
      (fun r => by constructor <;> split <;> norm_num)).1
  have lbm : 0 ≤ mean (fun labels : Fin (Bc n) → State =>
      lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
        (fun r => if Round56.Collision iv Q r.2 then (1 : ℚ) else 0)) := by
    apply FS.mean_nonneg
    intro labels
    exact lb _
  by_cases hg : GoodTape n (tapeOf τ)
  · by_cases hi : Function.Injective (tauEquiv n τ).2
    · simp only [hg, hi, and_self, if_true]
      exact le_refl _
    · simp only [hg, hi, and_false, if_false, if_true]
      exact lb _
  · simp only [hg, false_and, if_false]
    exact le_refl _

#print axioms treeAlias_in_collision
#print axioms saltsInj_of_vals
#print axioms treeAlias_Kst
#print axioms treeAlias_Ktau
#print axioms staged_collision_le
end AspisRR.Round202
end
