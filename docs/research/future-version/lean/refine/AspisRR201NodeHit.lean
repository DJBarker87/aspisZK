import AspisRR200NodeHit
import AspisRR201Chain

/-! Round 201, item 2: transport of the `NodeHit` bound of round 200 from the carrier
`L x FullTree tree` to `PartialTree.Samples` with installed leaves, and the structure of the
failure of `PartialFresh`.

* `nodeInputsP a t tree s`: the internal node addresses of the tree under a sample `s` of
  `PartialTree.Samples a t tree`, the addresses that occur in `PartialTree.log`.
* `nodeInputsP_proj`: on the projection `projS` of a `FullTree` sample (round 186), they are
  `nodeInputsG`, when the installed table agrees with the leaf values `lv` on the leaves.
* `nodeHit_partial`: for a family `inst : L -> Table` of installed tables (one per value of
  the labels `l : L`) that agree with `lv l` on the leaves, and a fixed list `vw` of at most
  `Q` addresses, the mass over `l` and over the independent cells of the partial sample of
  "some address of `vw` is an internal node address of the tree" is at most
  `Q * 262143 / 2^256`. The bound is an AVERAGE over `l`: for one fixed installed table it is
  false (an installed leaf value can equal the suffix of an address of `vw`); the labels of the
  hidden leaves are the sampled coordinates, as on round 197's carrier.
* `not_fresh_cases`: if `PartialFresh installed cur L` fails, some entry of `L` either
  contradicts its installed value, or has a non-installed address that is already a key of
  `cur` or is the address of an earlier entry of `L`. The last case is the alias inside the
  tree's own log; the middle case with `cur` the cache of the view is the cache hit that
  `NodeHit` (nodes), `TouchLab` and `average_outside` (leaves) charge.
No restriction on the program or the queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round201
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Node addresses under a partial sample. -/
def nodeInputsP (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → PartialTree.Samples a t tree → List Bytes
  | .leaf _, _ => []
  | .node l r, s => nodeInputsP a t l s.1 ++ nodeInputsP a t r s.2.1 ++
      [Fixed.nodeAddress (PartialTree.root a t l s.1) (PartialTree.root a t r s.2.1)]

theorem nodeInputsP_proj (a : Nat → Bytes) (t : Table Bytes State) (lv : Nat → State → State) :
    ∀ (tree : Round176.HashTree) (_ : ∀ p ∈ tree.leaves, ∀ x : State, (t (a p)).getD x = lv p x)
      (x : FullTree tree),
      nodeInputsP a t tree (projS a t tree x) = Round200.nodeInputsG lv tree x
  | .leaf _, _, _ => rfl
  | .node l r, hl, x => by
    have hl1 : ∀ p ∈ l.leaves, ∀ x : State, (t (a p)).getD x = lv p x :=
      fun p hp => hl p (List.mem_append_left _ hp)
    have hr1 : ∀ p ∈ r.leaves, ∀ x : State, (t (a p)).getD x = lv p x :=
      fun p hp => hl p (List.mem_append_right _ hp)
    simp only [nodeInputsP, Round200.nodeInputsG, projS, nodeInputsP_proj a t lv l hl1 x.1,
      nodeInputsP_proj a t lv r hr1 x.2.1, root_proj a t lv l hl1 x.1, root_proj a t lv r hr1 x.2.1]

theorem nodeHit_partial {L : Type} [Fintype L] [Nonempty L] (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2))
    (a : Nat → Bytes) (inst : L → Table Bytes State) (tree : Round176.HashTree)
    (hinst : ∀ l, ∀ p ∈ tree.leaves, ∀ x : State, ((inst l) (a p)).getD x = lv l p x)
    (hi : internal tree = 262143) (vw : List Bytes) (Q : Nat) (cap : vw.length ≤ Q) :
    mean (fun l : L => mean (fun s : PartialTree.Samples a (inst l) tree =>
      if ∃ x ∈ vw, x ∈ nodeInputsP a (inst l) tree s then (1 : ℚ) else 0)) ≤
      (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
  have step : ∀ l : L, mean (fun s : PartialTree.Samples a (inst l) tree =>
      if ∃ x ∈ vw, x ∈ nodeInputsP a (inst l) tree s then (1 : ℚ) else 0) =
      mean (fun x : FullTree tree =>
        if ∃ y ∈ vw, y ∈ Round200.nodeInputsG (lv l) tree x then (1 : ℚ) else 0) := by
    intro l
    rw [← mean_proj a (inst l) tree]
    apply mean_congr
    intro x
    rw [nodeInputsP_proj a (inst l) (lv l) tree (hinst l) x]
  have e : mean (fun l : L => mean (fun s : PartialTree.Samples a (inst l) tree =>
      if ∃ x ∈ vw, x ∈ nodeInputsP a (inst l) tree s then (1 : ℚ) else 0)) =
      mean (fun q : L × FullTree tree =>
        if ∃ x ∈ vw, x ∈ Round200.nodeInputsG (lv q.1) tree q.2 then (1 : ℚ) else 0) := by
    rw [mean_prod (fun (l : L) (x : FullTree tree) =>
      if ∃ y ∈ vw, y ∈ Round200.nodeInputsG (lv l) tree x then (1 : ℚ) else 0)]
    apply mean_congr
    intro l
    exact step l
  rw [e]
  exact Round200.nodeHit_call lv hl tree hi vw Q cap

/-- The structure of a failure of `PartialFresh`. -/
theorem not_fresh_cases {I A : Type} [DecidableEq I] (installed : Table I A) :
    ∀ (L : List (I × A)) (cur : Table I A), ¬ PartialFresh installed cur L →
      ∃ (L1 : List (I × A)) (e : I × A) (L2 : List (I × A)), L = L1 ++ e :: L2 ∧
        ((∃ w, installed e.1 = some w ∧ e.2 ≠ w) ∨
         (installed e.1 = none ∧ (cur e.1 ≠ none ∨ e.1 ∈ L1.map Prod.fst)))
  | [], cur, h => absurd trivial h
  | (i, v) :: rest, cur, h => by
    by_cases ok : (match installed i with
        | some value => v = value
        | none => cur i = none)
    · have h2 : ¬ PartialFresh installed (put cur i v) rest := fun hr => h ⟨ok, hr⟩
      obtain ⟨L1, e, L2, hL, hc⟩ := not_fresh_cases installed rest (put cur i v) h2
      refine ⟨(i, v) :: L1, e, L2, by simp [hL], ?_⟩
      rcases hc with hc | ⟨hn, hc⟩
      · exact Or.inl hc
      · refine Or.inr ⟨hn, ?_⟩
        rcases hc with hc | hc
        · by_cases hei : e.1 = i
          · exact Or.inr (by simp [hei])
          · left
            intro hnone
            apply hc
            simp only [put, if_neg hei]
            exact hnone
        · exact Or.inr (List.mem_cons_of_mem _ hc)
    · refine ⟨[], (i, v), rest, rfl, ?_⟩
      cases hI : installed i with
      | some w =>
        left
        refine ⟨w, rfl, ?_⟩
        intro hv
        apply ok
        simp only [hI]
        exact hv
      | none =>
        right
        refine ⟨rfl, Or.inl ?_⟩
        intro hnone
        apply ok
        simp only [hI]
        exact hnone

#print axioms nodeInputsP_proj
#print axioms nodeHit_partial
#print axioms not_fresh_cases
end AspisRR.Round201
end
