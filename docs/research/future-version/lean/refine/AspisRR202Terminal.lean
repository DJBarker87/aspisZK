import AspisRR202Inject
import AspisRR174Terminal

/-! Round 202, item 2 (terminal arm, pointwise and in mass): the charged terminal event of
the `N`-call run reaches a read that supplies a hidden leaf label.

On any oracle `K` whose answer at the leaf address of call `a`, hidden position `p >= 2`, is
the sampled label `labels (hiddenN n a p)`, if `Round170.chargedTerminal D iv Q` holds of the
run of `genN`, then some terminal read supplies one of the labels
(`charged_terminal_first_bad_N`). No collision-freedom, injectivity or submitted-byte premise
is used: a saved leaf of position 0 or 1 is a visible leaf of its call, so its label is
known and cannot be the unseen label of the terminal window.
`charged_terminal_domination_N` is the unnormalized domination on the staged experiment of
round 198: the mass of `chargedTerminal`, averaged over the tapes with distinct seeds, is at
most the injective-branch staged mean of the first-bad indicator; the non-injective branch
contributes zero because it lies inside `Collision`, which `chargedTerminal` excludes.
This is the `N`-call form of round 174's `charged_terminal_domination`. It does not connect
the first-bad indicator to the fresh chain or to `kernel_XN`. No restriction on what the
adversary submits or queries. -/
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

/-- Some terminal read supplies one of the labels. -/
def terminalFirstBadN {m : Nat} (labels : Fin m → State) (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) : Prop :=
  ∃ input answer, (input, answer) ∈ (Round64.terminal D z).1 ∧
    ∃ j, Round56.SuppliedLabel input (labels j)

theorem agrees_foldl (H : Bytes → State) :
    ∀ (L : List (Bytes × State)) (t : Table Bytes State), TableAgrees H t →
      (∀ e ∈ L, e.2 = H e.1) →
      TableAgrees H (L.foldl (fun tab av => put tab av.1 av.2) t) := by
  intro L
  induction L with
  | nil => intro t ag _; exact ag
  | cons e L ih =>
    intro t ag he
    simp only [List.foldl_cons]
    apply ih
    · have := agrees_put H t ag e.1
      rw [he e (List.mem_cons_self ..)]
      exact this
    · exact fun e' he' => he e' (List.mem_cons_of_mem _ he')

/-- Every history at an honest call of the canonical blocks agrees with the oracle. -/
theorem canon_agree (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), TableAgrees K h.table →
      ∀ (S CL : List (Bytes × State)) (v : Invocation SRun),
      Blk.call S CL v ∈ canonBlocks tape K k C h → TableAgrees K v.history.table := by
  intro n C
  induction C with
  | submit P =>
    intro k h ag S CL v mem
    simp only [canonBlocks, List.mem_singleton] at mem
    exact Blk.noConfusion mem
  | ask a f ih =>
    intro k h ag S CL v mem
    simp only [canonBlocks, List.mem_cons] at mem
    rcases mem with e | mem
    · cases e
    · exact ih (K a) k _ (agrees_put K h.table ag a) S CL v mem
  | call f ih =>
    intro k h ag S CL v mem
    simp only [canonBlocks, List.mem_cons] at mem
    rcases mem with e | mem
    · injection e with e1 e2 e3
      rw [e3]
      show TableAgrees K (stepHx (stepP tape K k) h).table
      simp only [stepHx]
      exact agrees_foldl K _ _ ag (fun e he => Round102.eval_entry K (sampleN tape k 0) e he)
    · refine ih _ _ _ ?_ S CL v mem
      show TableAgrees K (stepH' (stepHx (stepP tape K k) h)
        (stepC tape K (stepHx (stepP tape K k) h))).table
      simp only [stepH']
      refine agrees_foldl K _ _ ?_ (fun e he =>
        Round102.eval_entry K (callCodeN tape 0 Round155.fixedPublic
          (stepHx (stepP tape K k) h)) e he)
      simp only [stepHx]
      exact agrees_foldl K _ _ ag (fun e he => Round102.eval_entry K (sampleN tape k 0) e he)

/-- The first two leaves of a call are visible. -/
theorem visible_of_call (tape : Nat → State) (K : Bytes → State) (m : Nat)
    (v0 : Invocation SRun) (hpub : v0.publicInput = Round155.fixedPublic)
    (hc : v0.call = callRecN tape K v0.history m) (agree : TableAgrees K v0.history.table)
    (l : Leaf) (hl : l = Round173.callLeaf (saltsN tape v0.history) (baseN m) K 18 l.position)
    (pos : l.position < 2) : Round56.Visible v0 l := by
  obtain ⟨pub, hist, cl, aft⟩ := v0
  change pub = Round155.fixedPublic at hpub
  change cl = callRecN tape K hist m at hc
  change TableAgrees K hist.table at agree
  change l = Round173.callLeaf (saltsN tape hist) (baseN m) K 18 l.position at hl
  subst hpub
  subst hc
  have two : l.position = 0 ∨ l.position = 1 := by omega
  refine (Round173.joint_visible (saltsN tape hist) (baseN m) K 17 Round155.fixedPublic hist agree
    (some (Round155.proofInput Round155.fixedPublic
      (Round163Core.indexedValue (saltsN tape hist) (baseN m) K 18 0))) aft l).mpr ?_
  rcases two with h0 | h0
  · left
    exact hl.trans (by rw [h0])
  · right
    exact hl.trans (by rw [h0])

/-- The charged terminal event reaches a read supplying a hidden leaf label. -/
theorem charged_terminal_first_bad_N {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (iv : State) (Q : Nat)
    (labels : Fin (Bc n) → State)
    (hlab : ∀ (a : Fin n) (p : Fin KK) (h : 2 ≤ p.val),
      K (LA (K (deriveN tape a p))) = labels (AspisRR.Round197.hiddenN n a p h))
    (charged : Round170.chargedTerminal D iv Q (run K (genN tape C D))) :
    terminalFirstBadN labels D (run K (genN tape C D)) := by
  obtain ⟨parsed, q, kind, k, v, id, t, candidate, _, preimage⟩ := charged.1
  obtain ⟨event, l, input, answer, read, hi, logged, window, unseen⟩ :=
    Round132.preimage_terminal_window D _ parsed q kind k v id t candidate preimage
  have saved : Round67.HonestSave (run K (genN tape C D)).2.2.2 t l := by
    refine ⟨v, List.mem_of_getElem? candidate.2.2.2.1, ?_⟩
    obtain ⟨fallback, pole, commit, origin, hit, _⟩ := read
    exact ⟨fallback, pole, commit, origin, List.mem_of_getElem? hit⟩
  obtain ⟨V, pre, post, S, CL, v0, lg, og, eqb, lt, hCL, hS, hl, hpos⟩ :=
    saved_block tape C D K t l saved
  obtain ⟨V', lg', og', vis', cnt', g'⟩ := genN_canon tape C D K
  rw [eqb] at g'
  obtain ⟨_, hpub, hr, hc, _⟩ := good_split tape K pre post S CL v0 0 g'
  simp only [Nat.zero_add] at hr hc
  have hmem : Blk.call S CL v0 ∈ cb tape K C := by rw [eqb]; simp
  obtain ⟨_, sal⟩ := call_facts tape C D K S CL v0 hmem
  rw [hr] at sal
  generalize hm : (pre.filter Blk.isCall).length = m at *
  refine ⟨input, answer, logged, ?_⟩
  have lpos : l.position < 262144 := by norm_num at hpos; exact hpos
  by_cases h2 : 2 ≤ l.position
  · refine ⟨AspisRR.Round197.hiddenN n ⟨m, lt⟩ ⟨l.position, lpos⟩ h2, ?_⟩
    have lab : l.label = K (LA (K (deriveN tape m l.position))) := by
      conv_lhs => rw [hl]
      change K (Round163Core.indexedAddress (saltsN tape v0.history) (baseN m) l.position) = _
      rw [indexedAddress_LA, sal l.position lpos]
    have e := hlab ⟨m, lt⟩ ⟨l.position, lpos⟩ h2
    rw [← e, ← lab]
    exact window
  · exfalso
    apply unseen
    apply (Round132.mem_shownFor _ _ _).mpr
    have agree : TableAgrees K v0.history.table :=
      canon_agree tape K C 0 Round168.Fixed.initial (fun a w h => by cases h) S CL v0 hmem
    have vis : Round56.Visible v0 l :=
      visible_of_call tape K m v0 hpub hc agree l hl (by omega)
    refine (Round173.known_members _ _ _).mpr ⟨Round97.extendCall V' v0, ?_, l, vis, hi, rfl⟩
    rw [vis']
    apply List.mem_map.mpr
    refine ⟨v0, ?_, rfl⟩
    rw [eqb]
    simp [Blk.vis]

/-- Unnormalized domination on the staged experiment: the mass of `chargedTerminal`,
averaged over the tapes with distinct seeds, is at most the injective-branch staged mean of
the first-bad indicator. -/
theorem charged_terminal_domination_N {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      firstReads emptyTable (eval H (erase (genN (extTape t) C D))).1 ≤ Q) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round170.chargedTerminal D iv Q) else 0) ≤
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if terminalFirstBadN labels D r.2 then (1 : ℚ) else 0))
      else 0) := by
  rw [average_mass_staged C D (Round170.chargedTerminal D iv Q)]
  apply FS.mean_mono
  intro τ
  by_cases hg : GoodTape n (tapeOf τ)
  · by_cases hi : Function.Injective (tauEquiv n τ).2
    · simp only [hg, hi, and_self, if_true]
      apply FS.mean_mono
      intro labels
      apply Round164.table_score_mono
      intro H
      rw [Round104.materialize_eval]
      by_cases hit : Round170.chargedTerminal D iv Q (run (complete (stagedTau τ labels) H)
          (genN (tapeOf τ) C D))
      · rw [if_pos hit, if_pos]
        exact charged_terminal_first_bad_N (tapeOf τ) C D (Kst τ labels H) iv Q labels
          (fun a p h => by
            rw [Kst_derivation τ hg hi labels H a p]
            exact leaf_label_staged τ hg hi labels H a p h) hit
      · rw [if_neg hit]
        split <;> norm_num
    · simp only [hg, hi, and_false, if_true, if_false]
      have bud : ∀ H : Bytes → State,
          firstReads emptyTable (eval (Ktau H τ) (erase (genN (tapeOf τ) C D))).1 ≤ Q :=
        fun H => budget (fun j => (τ j).1) ((goodTape_extTape _).mp hg) (Ktau H τ)
      have z : lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
          (fun r => if Round170.chargedTerminal D iv Q r.2 then (1 : ℚ) else 0) ≤
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ) (fun _ => (0 : ℚ)) := by
        apply Round164.table_score_mono
        intro H
        have ce : complete (tabOf τ) H = Ktau H τ := rfl
        rw [ce, Round104.materialize_eval]
        have col := salt_noninj_collision C D iv Q H τ hg hi (bud H)
        have : ¬ Round170.chargedTerminal D iv Q (run (Ktau H τ) (genN (tapeOf τ) C D)) :=
          fun h => h.2 col
        rw [if_neg this]
      rw [FS.lazyMean_const] at z
      exact z
  · simp only [hg, false_and, if_false, le_refl]

#print axioms agrees_foldl
#print axioms canon_agree
#print axioms visible_of_call
#print axioms charged_terminal_first_bad_N
#print axioms charged_terminal_domination_N
end AspisRR.Round202
end
