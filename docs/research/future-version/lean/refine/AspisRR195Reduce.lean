import AspisRR195Blocks

/-! Round 195, item 2 (structural part, second half): the reduction of
`Round80.Outside2` for the `N`-call experiment, for EVERY oracle `K` (complete
oracle), tape, campaign and decoder. If `Outside2` holds on `run K (genN tape C D)`
then for some call `m < n` and some leaf position `pos < 2^18` the leaf address
`LA (K (deriveN tape m pos))` is the address of an adversary-origin entry of the
view before call `m`. The leaf address of a call depends only on its salt, and
the salt of position `pos` of call `m` is the oracle's answer at the derivation
address `deriveN tape m pos`. The sampler-origin arm is empty (round 192's width
argument) and an adversary entry after call `m` is not the first read of call
`m`'s leaf (the honest call reads it first). No probability is bounded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round192 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

/-- The address of a salted leaf of the honest calls: it depends on the salt only. -/
def LA (s : State) : Bytes := [16, Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes s

theorem indexedAddress_LA (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    Round163Core.indexedAddress σ b i = LA (σ b i) :=
  Round176.indexed_address_frame σ b i

theorem LA_suffix (s : State) : AspisRR.Round123.seedSuffix (LA s) = bytes s := by
  have hl : (LA s).length - 32 = ([16, Round84.treeTag .C1] ++ List.replicate 480 0).length := by
    simp only [LA, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      bytes_length]
  unfold AspisRR.Round123.seedSuffix
  rw [hl]
  exact List.drop_left

theorem before_pre : ∀ (pre post : List Blk) (S CL : List (Bytes × State)) (v : Invocation SRun),
    before (pre.filter Blk.isCall).length (pre ++ Blk.call S CL v :: post) = pre := by
  intro pre post S CL v
  induction pre with
  | nil => simp [before]
  | cons b pre ih =>
    cases b with
    | adv L =>
      simp only [List.filter_cons, Blk.isCall, Bool.false_eq_true, ite_false, List.cons_append,
        before]
      rw [ih]
    | call S' CL' v' =>
      simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons, List.cons_append,
        before]
      rw [ih]

theorem mem_advEntries (v : List (Bytes × State) × List VisitTrace.Origin) (i : Nat)
    (e : Bytes × State) (h1 : v.1[i]? = some e) (h2 : v.2[i]? = some VisitTrace.Origin.adversary) :
    e.1 ∈ advEntries v := by
  unfold advEntries
  apply List.mem_map.mpr
  refine ⟨(e, VisitTrace.Origin.adversary), ?_, rfl⟩
  apply List.mem_filter.mpr
  refine ⟨?_, by simp⟩
  exact List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩⟩

/-- Every saved leaf of a visit is the leaf of the block of one call `m`. -/
theorem saved_block {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run K (genN tape C D)).2.2.2 t l) :
    ∃ (V : List (Bytes × State)) (pre post : List Blk) (S CL : List (Bytes × State))
      (v0 : Invocation SRun),
      (run K (genN tape C D)).1 = (cb tape K C).flatMap Blk.log ++ V ∧
      (run K (genN tape C D)).2.2.1 =
        (cb tape K C).flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
      cb tape K C = pre ++ Blk.call S CL v0 :: post ∧ (pre.filter Blk.isCall).length < n ∧
      CL = Round163Core.jointLog (saltsN tape v0.history) (baseN (pre.filter Blk.isCall).length)
        18 K Round155.fixedPublic ∧
      S = (eval K (sampleN tape (pre.filter Blk.isCall).length 0)).1 ∧
      l = Round173.callLeaf (saltsN tape v0.history) (baseN (pre.filter Blk.isCall).length)
        K 18 l.position ∧ l.position < 2 ^ 18 := by
  obtain ⟨V, lg, og, vis, cnt, g⟩ := genN_canon tape C D K
  obtain ⟨v, mem, sv⟩ := saved
  rw [vis] at mem
  obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pre, post, S, CL, eq⟩ := mem_vis_split (cb tape K C) v0 mem0
  have g' := g
  have cnt' := cnt
  rw [eq] at g' cnt'
  obtain ⟨hS, _, hr, hc, hCL, _⟩ := good_split tape K pre post S CL v0 0 g'
  simp only [Nat.zero_add] at hS hr hc hCL
  have lt : (pre.filter Blk.isCall).length < n := by
    rw [← cnt']; simp [List.filter_append, List.filter_cons, Blk.isCall]
  have sv' : Round49.Saved (Round163Core.jointRun (saltsN tape v0.history)
      (baseN (pre.filter Blk.isCall).length) 18 K Round155.fixedPublic) t l := by
    have e : (Round97.extendCall V v0).call = v0.call := rfl
    simp only [e, hc, callRecN] at sv
    exact sv
  have facts := Round163Core.joint_saved_meta _ _ K 18 _ t l sv'
  exact ⟨V, pre, post, S, CL, v0, lg, og, eq, lt, hCL, hS,
    Round173.joint_saved_exact _ _ K 18 _ t l sv', facts.2.2.2⟩

#print axioms indexedAddress_LA
#print axioms LA_suffix
#print axioms before_pre
#print axioms mem_advEntries
#print axioms saved_block
end AspisRR.Round195
end
