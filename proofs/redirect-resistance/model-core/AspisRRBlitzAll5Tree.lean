import AspisRRBlitzAll5Head
import AspisRRBlitzB2cW3Height
import AspisRRBlitzB2cW3Depth
import AspisRRBlitzB2aW3Terminal

/-! Fifth integration (A, tree layer): exact single-top-node and depth-18 opening
structure of the merged multiproof verifier `merged separatedNode p q kind`.

Every accepted `merged` tree has a SINGLE depth-18 top node `a_top`:
1. Every node read below level 18 is the address of a `LeafHead16`-typed `Opening`
   of height `m + 1 ≤ 17` whose reads all lie in the verifier log.
2. Every one of the 22 queried positions `pos : Fin 22` has a `LeafHead16`-typed
   depth-18 `Opening` with `position = index q kind pos.val`, `address = a_top`,
   and all below-top reads in the verifier log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll5
open FS FS2 AspisR1 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzB2a AspisRR.BlitzB2aW3 AspisRR.Round77 AspisRR.Round222
open AspisRR.RoundKS14 AspisR1.OraclePortFrozenOrder AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortBatchDraft AspisOneTx
attribute [local instance] Classical.propDecidable

def LeafHead16 (a : Bytes) : Prop := a.head? = some 16

theorem saltedLeaf_head16 (a : Bytes) (h : SaltedLeaf a) : LeafHead16 a := by
  obtain ⟨tag, payload, salt, rfl⟩ := h
  rfl

theorem leafHead16_ne_node (a : Bytes) (h : LeafHead16 a) (l r : State) : a ≠ node l r := by
  intro e
  rw [e] at h
  simp [LeafHead16, node, AspisRR.RoundKS9.nodeC] at h

theorem leaf_head16 (p : Parsed) (kind pos : Nat) :
    LeafHead16 (leaf p kind pos) := by
  dsimp only [LeafHead16, leaf]
  split_ifs <;> rfl

theorem leafHead16_not_root (a : Bytes) (h : LeafHead16 a) : ¬ AspisRR.RealReuseKS.RootShape a := by
  rintro ⟨l, r, rfl⟩
  exact leafHead16_ne_node _ h l r rfl

private theorem separatedNode_eq_node (l r : State) :
    separatedNode (OracleDecisionMultiTree.children l r) = node l r := rfl

private theorem mod_pow_succ_even (idx d : Nat) (h : (idx / 2 ^ d) % 2 = 0) :
    idx % 2 ^ (d + 1) = idx % 2 ^ d := by
  have hd := Nat.div_add_mod idx (2 ^ d)
  have hd2 := Nat.div_add_mod (idx / 2 ^ d) 2
  have hmul : idx = 2 ^ (d + 1) * (idx / 2 ^ d / 2) + idx % 2 ^ d := by
    calc idx = 2 ^ d * (idx / 2 ^ d) + idx % 2 ^ d := hd.symm
      _ = 2 ^ d * (2 * (idx / 2 ^ d / 2) + 0) + idx % 2 ^ d := by rw [← h, hd2]
      _ = 2 ^ (d + 1) * (idx / 2 ^ d / 2) + idx % 2 ^ d := by rw [Nat.pow_succ]; ring
  have hlt : idx % 2 ^ d < 2 ^ (d + 1) :=
    lt_of_lt_of_le (Nat.mod_lt idx (Nat.two_pow_pos d)) (Nat.pow_le_pow_right (by omega) (by omega))
  conv_lhs => rw [hmul]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem mod_pow_succ_odd (idx d : Nat) (h : (idx / 2 ^ d) % 2 = 1) :
    idx % 2 ^ (d + 1) = 2 ^ d + idx % 2 ^ d := by
  have hd := Nat.div_add_mod idx (2 ^ d)
  have hd2 := Nat.div_add_mod (idx / 2 ^ d) 2
  have hmul : idx = 2 ^ (d + 1) * (idx / 2 ^ d / 2) + (2 ^ d + idx % 2 ^ d) := by
    calc idx = 2 ^ d * (idx / 2 ^ d) + idx % 2 ^ d := hd.symm
      _ = 2 ^ d * (2 * (idx / 2 ^ d / 2) + 1) + idx % 2 ^ d := by rw [← h, hd2]
      _ = 2 ^ (d + 1) * (idx / 2 ^ d / 2) + (2 ^ d + idx % 2 ^ d) := by rw [Nat.pow_succ]; ring
  have hlt : 2 ^ d + idx % 2 ^ d < 2 ^ (d + 1) := by
    have := Nat.mod_lt idx (Nat.two_pow_pos d)
    rw [Nat.pow_succ]; omega
  conv_lhs => rw [hmul]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem div_pow_succ (idx d : Nat) : idx / 2 ^ d / 2 = idx / 2 ^ (d + 1) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem mod_eq_self_of_div_zero (idx m : Nat) (hm : 0 < m) (h : idx / m = 0) :
    idx % m = idx :=
  Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt hm).mp h)

/-! ### 1. Opening invariants for `level` and `levels` -/

def LiveCovered (K : Bytes → State) (log : List Bytes) (d : Nat) (live : Live) : Prop :=
  ∀ e ∈ live, ∃ op : Opening Bytes State d,
    Opening.LeafTyped LeafHead16 op ∧
    op.digest node K = e.2 ∧
    ∀ a ∈ op.reads node K, a ∈ log

def PosCovered (K : Bytes → State) (log : List Bytes) (d : Nat) (live : Live) (idx : Nat) : Prop :=
  ∃ e ∈ live, e.1 = idx / 2 ^ d ∧
    ∃ op : Opening Bytes State d,
      Opening.LeafTyped LeafHead16 op ∧
      op.position = idx % 2 ^ d ∧
      op.digest node K = e.2 ∧
      ∀ a ∈ op.reads node K, a ∈ log

theorem liveCovered_mono (K : Bytes → State) (log₁ log₂ : List Bytes) (d : Nat) (live : Live)
    (hsub : ∀ a ∈ log₁, a ∈ log₂) (hc : LiveCovered K log₁ d live) :
    LiveCovered K log₂ d live := by
  intro e he
  obtain ⟨op, ht, hd, hr⟩ := hc e he
  exact ⟨op, ht, hd, fun a ha => hsub a (hr a ha)⟩

theorem posCovered_mono (K : Bytes → State) (log₁ log₂ : List Bytes) (d : Nat) (live : Live) (idx : Nat)
    (hsub : ∀ a ∈ log₁, a ∈ log₂) (hc : PosCovered K log₁ d live idx) :
    PosCovered K log₂ d live idx := by
  obtain ⟨e, he, hidx, op, ht, hp, hd, hr⟩ := hc
  exact ⟨e, he, hidx, op, ht, hp, hd, fun a ha => hsub a (hr a ha)⟩

private theorem level_eval_nil (K : Bytes → State) (fuel : Nat) (nodes : Bytes) :
    eval K (level separatedNode fuel [] nodes) = ([], some ([], nodes)) := by
  cases fuel <;> simp [level, eval]

private theorem level_cons_ne_nil (K : Bytes → State) (fuel : Nat) (e : Nat × State) (rest : Live)
    (nodes : Bytes) (nodes' : Bytes) (hfuel : (e :: rest).length ≤ fuel) :
    (eval K (level separatedNode fuel (e :: rest) nodes)).2 ≠ some ([], nodes') := by
  cases fuel with
  | zero => simp at hfuel
  | succ f =>
    rcases e with ⟨i, v⟩
    dsimp only [level]
    split_ifs
    · cases rest with
      | nil => simp at *
      | cons e2 rest' =>
        cases hsub : (eval K (level separatedNode f rest' nodes)).2 <;> simp [eval, eval_bind, hsub]
    all_goals
      split
      · simp [eval]
      · cases hsub : (eval K (level separatedNode f rest (List.drop 32 nodes))).2 <;>
          simp [eval, eval_bind, hsub]

private theorem level_step (K : Bytes → State) (log : List Bytes) (d : Nat) :
    ∀ (fuel : Nat) (live : Live) (nodes : Bytes),
      live.length ≤ fuel →
      LiveCovered K log d live →
      (∀ av ∈ (eval K (level separatedNode fuel live nodes)).1,
        ∃ op : Opening Bytes State (d + 1),
          Opening.LeafTyped LeafHead16 op ∧
          op.address node K = av.1 ∧
          ∀ a ∈ (op.reads node K).tail, a ∈ log) ∧
      (∀ live' nodes', (eval K (level separatedNode fuel live nodes)).2 = some (live', nodes') →
        let log' := log ++ (eval K (level separatedNode fuel live nodes)).1.map Prod.fst
        LiveCovered K log' (d + 1) live' ∧
        (∀ idx, PosCovered K log d live idx → PosCovered K log' (d + 1) live' idx) ∧
        (∀ r, live' = [(0, r)] →
          ∃ a_top, (eval K (level separatedNode fuel live nodes)).1 = [(a_top, r)] ∧
            ∀ idx, PosCovered K log d live idx →
              ∃ op : Opening Bytes State (d + 1),
                Opening.LeafTyped LeafHead16 op ∧
                op.position = idx ∧
                op.address node K = a_top ∧
                ∀ a ∈ (op.reads node K).tail, a ∈ log)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro live nodes hfuel _
    cases live with
    | nil =>
      simp only [level_eval_nil, List.not_mem_nil, false_implies, implies_true, true_and]
      intro live' nodes' h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨?_, ?_, ?_⟩
      · intro _ hx; cases hx
      · intro idx ⟨_, he, _⟩; cases he
      · intro r hr; cases hr
    | cons e rest =>
      simp at hfuel
  | succ fuel ih =>
    intro live nodes hfuel hcov
    cases live with
    | nil =>
      simp only [level_eval_nil, List.not_mem_nil, false_implies, implies_true, true_and]
      intro live' nodes' h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨?_, ?_, ?_⟩
      · intro _ hx; cases hx
      · intro idx ⟨_, he, _⟩; cases he
      · intro r hr; cases hr
    | cons e rest =>
      rcases e with ⟨i, v⟩
      obtain ⟨op1, ht1, hd1, hr1⟩ := hcov (i, v) List.mem_cons_self
      dsimp only [level]
      split_ifs with hpair hmod
      · -- Branch 1: sibling pair `(i, v)` and `(j, w)` in `live`
        cases rest with
        | nil => simp at hpair
        | cons e2 rest' =>
          rcases e2 with ⟨j, w⟩
          have hpij : i % 2 = 0 ∧ j = i + 1 :=
            @of_decide_eq_true (OraclePortFrozenOrder.paired i j) _ hpair
          have hcov' : LiveCovered K log d rest' := fun x hx =>
            hcov x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          have hfuel' : rest'.length ≤ fuel := by simp at hfuel; omega
          obtain ⟨ihReads, ihOut⟩ := ih rest' nodes hfuel' hcov'
          let a0 := node v w
          have heval : eval K (Program.ask (separatedNode (OracleDecisionMultiTree.children v w)) fun ans =>
              bind (level separatedNode fuel rest' nodes) fun out =>
                Program.done (Option.map (fun x => ((i / 2, ans) :: x.1, x.2)) out)) =
              ((a0, K a0) :: (eval K (level separatedNode fuel rest' nodes)).1,
               Option.map (fun x => ((i / 2, K a0) :: x.1, x.2))
                 (eval K (level separatedNode fuel rest' nodes)).2) := by
            simp [eval, eval_bind, a0, separatedNode_eq_node]
          simp only [List.head!_cons, List.drop_succ_cons, List.drop_zero]
          rw [heval]
          refine ⟨?_, ?_⟩
          · intro av hav
            rcases List.mem_cons.mp hav with rfl | hav
            · refine ⟨.left op1 w, ht1, ?_, hr1⟩
              simp [Opening.address, hd1, a0]
            · exact ihReads av hav
          · intro live' nodes' hsome
            cases hsub : (eval K (level separatedNode fuel rest' nodes)).2 with
            | none => simp [hsub] at hsome
            | some pair =>
              rcases pair with ⟨ltail, ntail⟩
              simp only [hsub, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
              obtain ⟨rfl, rfl⟩ := hsome
              obtain ⟨ihCov, ihPos, _⟩ := ihOut ltail ntail hsub
              have hsublog : ∀ a ∈ log ++ (eval K (level separatedNode fuel rest' nodes)).1.map Prod.fst,
                  a ∈ log ++ ((a0, K a0) :: (eval K (level separatedNode fuel rest' nodes)).1).map Prod.fst := by
                intro a ha
                rcases List.mem_append.mp ha with ha | ha
                · exact List.mem_append_left _ ha
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
              refine ⟨?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · refine ⟨.left op1 w, ht1, ?_, ?_⟩
                  · simp [Opening.digest, hd1, a0]
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact List.mem_append_right _ (by simp [hd1, a0])
                    · exact List.mem_append_left _ (hr1 a ha)
                · exact liveCovered_mono K _ _ _ _ hsublog ihCov x hx
              · intro idx hpos
                obtain ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hr0⟩ := hpos
                rcases List.mem_cons.mp he0 with rfl | he0
                · refine ⟨(i / 2, K a0), List.mem_cons_self, by dsimp only at hidx ⊢; rw [hidx, div_pow_succ],
                    .left op0 w, ht0, ?_, ?_, ?_⟩
                  · simp only [Opening.position, hp0]
                    exact (mod_pow_succ_even idx d (by omega)).symm
                  · simp [Opening.digest, hd0, a0]
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact List.mem_append_right _ (by simp [hd0, a0])
                    · exact List.mem_append_left _ (hr0 a ha)
                · rcases List.mem_cons.mp he0 with rfl | he0
                  · have hodd : (idx / 2 ^ d) % 2 = 1 := by omega
                    have hdiv : i / 2 = idx / 2 ^ (d + 1) := by
                      dsimp only at hidx; rw [← div_pow_succ, ← hidx]; omega
                    refine ⟨(i / 2, K a0), List.mem_cons_self, hdiv,
                      .right v op0, ht0, ?_, ?_, ?_⟩
                    · simp only [Opening.position, hp0]
                      exact (mod_pow_succ_odd idx d hodd).symm
                    · simp [Opening.digest, hd0, a0]
                    · intro a ha
                      rcases List.mem_cons.mp ha with rfl | ha
                      · exact List.mem_append_right _ (by simp [hd0, a0])
                      · exact List.mem_append_left _ (hr0 a ha)
                  · obtain ⟨e', he', hidx', op', ht', hp', hd', hr'⟩ :=
                      ihPos idx ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hr0⟩
                    exact ⟨e', List.mem_cons_of_mem _ he', hidx', op', ht', hp', hd',
                      fun a ha => hsublog a (hr' a ha)⟩
              · intro r hr
                obtain ⟨hhead, htail⟩ := List.cons.inj hr
                obtain ⟨hi0, hr0⟩ := Prod.mk.inj hhead
                subst ltail
                have hrestNil : rest' = [] := by
                  cases rest' with
                  | nil => rfl
                  | cons e3 rest'' => exact (level_cons_ne_nil K fuel e3 rest'' nodes ntail (by simpa using hfuel') hsub).elim
                subst rest'
                rw [level_eval_nil] at hsub ⊢
                refine ⟨a0, by simp [hr0], ?_⟩
                intro idx ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hrm0⟩
                rcases List.mem_cons.mp he0 with rfl | he0
                · have hdiv0 : idx / 2 ^ (d + 1) = 0 := by dsimp only at hidx; rw [← div_pow_succ, ← hidx, hi0]
                  refine ⟨.left op0 w, ht0, ?_, ?_, hrm0⟩
                  · simp only [Opening.position, hp0]
                    rw [← mod_pow_succ_even idx d (by omega),
                      mod_eq_self_of_div_zero idx (2 ^ (d + 1)) (Nat.two_pow_pos _) hdiv0]
                  · simp [Opening.address, hd0, a0]
                · rcases List.mem_cons.mp he0 with rfl | he0
                  · have hdiv0 : idx / 2 ^ (d + 1) = 0 := by
                      dsimp only at hidx; rw [← div_pow_succ, ← hidx]; omega
                    refine ⟨.right v op0, ht0, ?_, ?_, hrm0⟩
                    · simp only [Opening.position, hp0]
                      rw [← mod_pow_succ_odd idx d (by omega),
                        mod_eq_self_of_div_zero idx (2 ^ (d + 1)) (Nat.two_pow_pos _) hdiv0]
                    · simp [Opening.address, hd0, a0]
                  · cases he0
      · -- Branch 2: even `i`, sibling from `nodes`
        split
        · simp [eval]
        · rename_i s _
          have hcov' : LiveCovered K log d rest := fun x hx =>
            hcov x (List.mem_cons_of_mem _ hx)
          have hfuel' : rest.length ≤ fuel := by simp at hfuel; omega
          obtain ⟨ihReads, ihOut⟩ := ih rest (List.drop 32 nodes) hfuel' hcov'
          let a0 := node v s
          have heval : eval K (Program.ask (separatedNode (OracleDecisionMultiTree.children v s)) fun ans =>
              bind (level separatedNode fuel rest (List.drop 32 nodes)) fun out =>
                Program.done (Option.map (fun x => ((i / 2, ans) :: x.1, x.2)) out)) =
              ((a0, K a0) :: (eval K (level separatedNode fuel rest (List.drop 32 nodes))).1,
               Option.map (fun x => ((i / 2, K a0) :: x.1, x.2))
                 (eval K (level separatedNode fuel rest (List.drop 32 nodes))).2) := by
            simp [eval, eval_bind, a0, separatedNode_eq_node]
          rw [heval]
          refine ⟨?_, ?_⟩
          · intro av hav
            rcases List.mem_cons.mp hav with rfl | hav
            · refine ⟨.left op1 s, ht1, ?_, hr1⟩
              simp [Opening.address, hd1, a0]
            · exact ihReads av hav
          · intro live' nodes'' hsome
            cases hsub : (eval K (level separatedNode fuel rest (List.drop 32 nodes))).2 with
            | none => simp [hsub] at hsome
            | some pair =>
              rcases pair with ⟨ltail, ntail⟩
              simp only [hsub, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
              obtain ⟨rfl, rfl⟩ := hsome
              obtain ⟨ihCov, ihPos, _⟩ := ihOut ltail ntail hsub
              have hsublog : ∀ a ∈ log ++ (eval K (level separatedNode fuel rest (List.drop 32 nodes))).1.map Prod.fst,
                  a ∈ log ++ ((a0, K a0) :: (eval K (level separatedNode fuel rest (List.drop 32 nodes))).1).map Prod.fst := by
                intro a ha
                rcases List.mem_append.mp ha with ha | ha
                · exact List.mem_append_left _ ha
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
              refine ⟨?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · refine ⟨.left op1 s, ht1, ?_, ?_⟩
                  · simp [Opening.digest, hd1, a0]
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact List.mem_append_right _ (by simp [hd1, a0])
                    · exact List.mem_append_left _ (hr1 a ha)
                · exact liveCovered_mono K _ _ _ _ hsublog ihCov x hx
              · intro idx hpos
                obtain ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hr0⟩ := hpos
                rcases List.mem_cons.mp he0 with rfl | he0
                · refine ⟨(i / 2, K a0), List.mem_cons_self, by dsimp only at hidx ⊢; rw [hidx, div_pow_succ],
                    .left op0 s, ht0, ?_, ?_, ?_⟩
                  · simp only [Opening.position, hp0]
                    exact (mod_pow_succ_even idx d (by omega)).symm
                  · simp [Opening.digest, hd0, a0]
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact List.mem_append_right _ (by simp [hd0, a0])
                    · exact List.mem_append_left _ (hr0 a ha)
                · obtain ⟨e', he', hidx', op', ht', hp', hd', hr'⟩ :=
                    ihPos idx ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hr0⟩
                  exact ⟨e', List.mem_cons_of_mem _ he', hidx', op', ht', hp', hd',
                    fun a ha => hsublog a (hr' a ha)⟩
              · intro r hr
                obtain ⟨hhead, htail⟩ := List.cons.inj hr
                obtain ⟨hi0, hr0⟩ := Prod.mk.inj hhead
                subst ltail
                have hrestNil : rest = [] := by
                  cases rest with
                  | nil => rfl
                  | cons e3 rest'' => exact (level_cons_ne_nil K fuel e3 rest'' (List.drop 32 nodes) ntail (by simpa using hfuel') hsub).elim
                subst rest
                rw [level_eval_nil] at hsub ⊢
                refine ⟨a0, by simp [hr0], ?_⟩
                intro idx ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hrm0⟩
                rcases List.mem_cons.mp he0 with rfl | he0
                · have hdiv0 : idx / 2 ^ (d + 1) = 0 := by dsimp only at hidx; rw [← div_pow_succ, ← hidx, hi0]
                  refine ⟨.left op0 s, ht0, ?_, ?_, hrm0⟩
                  · simp only [Opening.position, hp0]
                    rw [← mod_pow_succ_even idx d (by omega),
                      mod_eq_self_of_div_zero idx (2 ^ (d + 1)) (Nat.two_pow_pos _) hdiv0]
                  · simp [Opening.address, hd0, a0]
                · cases he0
      · -- Branch 3: odd `i`, sibling from `nodes`
        split
        · simp [eval]
        · rename_i s _
          have hcov' : LiveCovered K log d rest := fun x hx =>
            hcov x (List.mem_cons_of_mem _ hx)
          have hfuel' : rest.length ≤ fuel := by simp at hfuel; omega
          obtain ⟨ihReads, ihOut⟩ := ih rest (List.drop 32 nodes) hfuel' hcov'
          let a0 := node s v
          have heval : eval K (Program.ask (separatedNode (OracleDecisionMultiTree.children s v)) fun ans =>
              bind (level separatedNode fuel rest (List.drop 32 nodes)) fun out =>
                Program.done (Option.map (fun x => ((i / 2, ans) :: x.1, x.2)) out)) =
              ((a0, K a0) :: (eval K (level separatedNode fuel rest (List.drop 32 nodes))).1,
               Option.map (fun x => ((i / 2, K a0) :: x.1, x.2))
                 (eval K (level separatedNode fuel rest (List.drop 32 nodes))).2) := by
            simp [eval, eval_bind, a0, separatedNode_eq_node]
          rw [heval]
          refine ⟨?_, ?_⟩
          · intro av hav
            rcases List.mem_cons.mp hav with rfl | hav
            · refine ⟨.right s op1, ht1, ?_, hr1⟩
              simp [Opening.address, hd1, a0]
            · exact ihReads av hav
          · intro live' nodes'' hsome
            cases hsub : (eval K (level separatedNode fuel rest (List.drop 32 nodes))).2 with
            | none => simp [hsub] at hsome
            | some pair =>
              rcases pair with ⟨ltail, ntail⟩
              simp only [hsub, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
              obtain ⟨rfl, rfl⟩ := hsome
              obtain ⟨ihCov, ihPos, _⟩ := ihOut ltail ntail hsub
              have hsublog : ∀ a ∈ log ++ (eval K (level separatedNode fuel rest (List.drop 32 nodes))).1.map Prod.fst,
                  a ∈ log ++ ((a0, K a0) :: (eval K (level separatedNode fuel rest (List.drop 32 nodes))).1).map Prod.fst := by
                intro a ha
                rcases List.mem_append.mp ha with ha | ha
                · exact List.mem_append_left _ ha
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
              refine ⟨?_, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · refine ⟨.right s op1, ht1, ?_, ?_⟩
                  · simp [Opening.digest, hd1, a0]
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact List.mem_append_right _ (by simp [hd1, a0])
                    · exact List.mem_append_left _ (hr1 a ha)
                · exact liveCovered_mono K _ _ _ _ hsublog ihCov x hx
              · intro idx hpos
                obtain ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hr0⟩ := hpos
                rcases List.mem_cons.mp he0 with rfl | he0
                · refine ⟨(i / 2, K a0), List.mem_cons_self, by dsimp only at hidx ⊢; rw [hidx, div_pow_succ],
                    .right s op0, ht0, ?_, ?_, ?_⟩
                  · simp only [Opening.position, hp0]
                    exact (mod_pow_succ_odd idx d (by omega)).symm
                  · simp [Opening.digest, hd0, a0]
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact List.mem_append_right _ (by simp [hd0, a0])
                    · exact List.mem_append_left _ (hr0 a ha)
                · obtain ⟨e', he', hidx', op', ht', hp', hd', hr'⟩ :=
                    ihPos idx ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hr0⟩
                  exact ⟨e', List.mem_cons_of_mem _ he', hidx', op', ht', hp', hd',
                    fun a ha => hsublog a (hr' a ha)⟩
              · intro r hr
                obtain ⟨hhead, htail⟩ := List.cons.inj hr
                obtain ⟨hi0, hr0⟩ := Prod.mk.inj hhead
                subst ltail
                have hrestNil : rest = [] := by
                  cases rest with
                  | nil => rfl
                  | cons e3 rest'' => exact (level_cons_ne_nil K fuel e3 rest'' (List.drop 32 nodes) ntail (by simpa using hfuel') hsub).elim
                subst rest
                rw [level_eval_nil] at hsub ⊢
                refine ⟨a0, by simp [hr0], ?_⟩
                intro idx ⟨e0, he0, hidx, op0, ht0, hp0, hd0, hrm0⟩
                rcases List.mem_cons.mp he0 with rfl | he0
                · have hdiv0 : idx / 2 ^ (d + 1) = 0 := by dsimp only at hidx; rw [← div_pow_succ, ← hidx, hi0]
                  refine ⟨.right s op0, ht0, ?_, ?_, hrm0⟩
                  · simp only [Opening.position, hp0]
                    rw [← mod_pow_succ_odd idx d (by omega),
                      mod_eq_self_of_div_zero idx (2 ^ (d + 1)) (Nat.two_pow_pos _) hdiv0]
                  · simp [Opening.address, hd0, a0]
                · cases he0

private theorem opening_cast {n m : Nat} (h : n = m) (K : Bytes → State)
    (op : Opening Bytes State n) :
    ∃ op' : Opening Bytes State m,
      (Opening.LeafTyped LeafHead16 op → Opening.LeafTyped LeafHead16 op') ∧
      op'.position = op.position ∧
      op'.address node K = op.address node K ∧
      op'.reads node K = op.reads node K := by
  subst h; exact ⟨op, id, rfl, rfl, rfl⟩

private theorem levels_step (K : Bytes → State) :
    ∀ (height d : Nat) (log : List Bytes) (live : Live) (nodes : Bytes) (r : State) (rem : Bytes),
      LiveCovered K log d live →
      (eval K (levels separatedNode (height + 1) live nodes)).2 = some ([(0, r)], rem) →
      ∃ a_top, a_top ∈ (eval K (levels separatedNode (height + 1) live nodes)).1.map Prod.fst ∧
        K a_top = r ∧
        (∀ av ∈ (eval K (levels separatedNode (height + 1) live nodes)).1,
          av.1 = a_top ∨
          ∃ m < height, ∃ op : Opening Bytes State (d + m + 1),
            Opening.LeafTyped LeafHead16 op ∧
            op.address node K = av.1 ∧
            ∀ a ∈ (op.reads node K).tail,
              a ∈ log ∨ a ∈ (eval K (levels separatedNode (height + 1) live nodes)).1.map Prod.fst) ∧
        (∀ idx, PosCovered K log d live idx →
          ∃ op : Opening Bytes State (d + height + 1),
            Opening.LeafTyped LeafHead16 op ∧
            op.position = idx ∧
            op.address node K = a_top ∧
            ∀ a ∈ (op.reads node K).tail,
              a ∈ log ∨ a ∈ (eval K (levels separatedNode (height + 1) live nodes)).1.map Prod.fst) := by
  intro height
  induction height with
  | zero =>
    intro d log live nodes r rem hcov hout
    have heq : eval K (levels separatedNode 1 live nodes) =
        eval K (level separatedNode live.length live nodes) := by
      dsimp only [levels]
      rw [eval_bind]
      cases h : (eval K (level separatedNode live.length live nodes)).2 with
      | none =>
        simp only [h, eval, List.append_nil]
        exact Prod.ext rfl h.symm
      | some pair =>
        simp only [h, eval, List.append_nil]
        exact Prod.ext rfl h.symm
    rw [heq] at hout ⊢
    obtain ⟨_, hOut⟩ := level_step K log d live.length live nodes (le_refl _) hcov
    obtain ⟨_, _, hSingle⟩ := hOut [(0, r)] rem hout
    obtain ⟨a_top, hreads, hopen⟩ := hSingle r rfl
    have hKtop : K a_top = r := by
      have hm : (a_top, r) ∈ (eval K (level separatedNode live.length live nodes)).1 := by
        rw [hreads]; exact List.mem_cons_self
      exact (FS.eval_consistent K _ (a_top, r) hm).symm
    refine ⟨a_top, by rw [hreads]; simp, hKtop, ?_, ?_⟩
    · intro av hav
      rw [hreads] at hav
      rcases List.mem_singleton.mp hav with rfl
      exact Or.inl rfl
    · intro idx hpos
      obtain ⟨op, ht, hp, ha, hr⟩ := hopen idx hpos
      exact ⟨op, ht, hp, ha, fun a ha' => Or.inl (hr a ha')⟩
  | succ h ih =>
    intro d log live nodes r rem hcov hout
    have hstep : eval K (levels separatedNode (h + 2) live nodes) =
        eval K (bind (level separatedNode live.length live nodes) fun out =>
          match out with
          | none => Program.done none
          | some (live', nodes') => levels separatedNode (h + 1) live' nodes') := rfl
    rw [hstep, eval_bind] at hout ⊢
    cases hlev : (eval K (level separatedNode live.length live nodes)).2 with
    | none => simp [hlev, eval] at hout
    | some pair =>
      rcases pair with ⟨live1, nodes1⟩
      simp only [hlev] at hout ⊢
      obtain ⟨hReads1, hOut1⟩ := level_step K log d live.length live nodes (le_refl _) hcov
      obtain ⟨hCov1, hPos1, _⟩ := hOut1 live1 nodes1 hlev
      let log1 := log ++ (eval K (level separatedNode live.length live nodes)).1.map Prod.fst
      obtain ⟨a_top, htopMem, hKtop, hNodes2, hOpen2⟩ := ih (d + 1) log1 live1 nodes1 r rem hCov1 hout
      have hlog1_sub : ∀ a, a ∈ log1 ∨ a ∈ (eval K (levels separatedNode (h + 1) live1 nodes1)).1.map Prod.fst →
          a ∈ log ∨ a ∈ ((eval K (level separatedNode live.length live nodes)).1 ++
            (eval K (levels separatedNode (h + 1) live1 nodes1)).1).map Prod.fst := by
        intro a ha
        rw [List.map_append]
        rcases ha with ha | ha
        · rcases List.mem_append.mp ha with ha | ha
          · exact Or.inl ha
          · exact Or.inr (List.mem_append_left _ ha)
        · exact Or.inr (List.mem_append_right _ ha)
      refine ⟨a_top, ?_, hKtop, ?_, ?_⟩
      · rw [List.map_append]
        exact List.mem_append_right _ htopMem
      · intro av hav
        rcases List.mem_append.mp hav with hav | hav
        · obtain ⟨op, ht, ha, hr⟩ := hReads1 av hav
          exact Or.inr ⟨0, Nat.zero_lt_succ h, op, ht, ha, fun a ha' => Or.inl (hr a ha')⟩
        · rcases hNodes2 av hav with hEq | ⟨m, hm, op, ht, ha, hr⟩
          · exact Or.inl hEq
          · obtain ⟨op', htc, _, hac, hrc⟩ := opening_cast (by omega : d + 1 + m + 1 = d + (m + 1) + 1) K op
            refine Or.inr ⟨m + 1, Nat.succ_lt_succ hm, op', htc ht, hac.trans ha, ?_⟩
            intro a ha'
            rw [hrc] at ha'
            exact hlog1_sub a (hr a ha')
      · intro idx hpos
        obtain ⟨op, ht, hp, ha, hr⟩ := hOpen2 idx (hPos1 idx hpos)
        obtain ⟨op', htc, hpc, hac, hrc⟩ := opening_cast (by omega : d + 1 + h + 1 = d + (h + 1) + 1) K op
        refine ⟨op', htc ht, hpc.trans hp, hac.trans ha, ?_⟩
        intro a ha'
        rw [hrc] at ha'
        exact hlog1_sub a (hr a ha')

/-! ### 2. `hashLeaves` and `merged` structure -/

private theorem hashLeaves_covered (K : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    ∀ (ps : List Nat) (rev : Live) (log0 : List Bytes),
      LiveCovered K log0 0 rev →
      ∀ live, (eval K (hashLeaves p q kind ps rev)).2 = some live →
        let log1 := log0 ++ (eval K (hashLeaves p q kind ps rev)).1.map Prod.fst
        LiveCovered K log1 0 live ∧
        (∀ idx, PosCovered K log0 0 rev idx → PosCovered K log1 0 live idx) ∧
        (∀ pos ∈ ps, PosCovered K log1 0 live (index q kind pos)) := by
  intro ps
  induction ps with
  | nil =>
    intro rev log0 hcov live hout
    simp only [hashLeaves, eval, Option.some.injEq] at hout ⊢
    subst live
    simp only [List.map_nil, List.append_nil]
    refine ⟨?_, ?_, fun _ h => by cases h⟩
    · intro e he
      exact hcov e (List.mem_reverse.mp he)
    · intro idx ⟨e, he, hidx, op, ht, hp, hd, hr⟩
      exact ⟨e, List.mem_reverse.mpr he, hidx, op, ht, hp, hd, hr⟩
  | cons pos rest ih =>
    intro rev log0 hcov live hout
    let a := leaf p kind pos
    have ha16 : LeafHead16 a := leaf_head16 p kind pos
    have hlogStep : ∀ (r : List (Bytes × State)),
        log0 ++ ((a, K a) :: r).map Prod.fst = (log0 ++ [a]) ++ r.map Prod.fst := by
      intro r; simp [List.append_assoc]
    have hcov0 : LiveCovered K (log0 ++ [a]) 0 rev :=
      liveCovered_mono K _ _ _ _ (fun x hx => List.mem_append_left _ hx) hcov
    have hpos0 : ∀ idx, PosCovered K log0 0 rev idx → PosCovered K (log0 ++ [a]) 0 rev idx :=
      fun idx h => posCovered_mono K _ _ _ _ idx (fun x hx => List.mem_append_left _ hx) h
    have hleafCov : LiveCovered K (log0 ++ [a]) 0 [(index q kind pos, K a)] := by
      intro e he
      rcases List.mem_singleton.mp he with rfl
      exact ⟨.leaf a, ha16, rfl, fun x hx =>
        List.mem_append_right _ (by simpa [Opening.reads] using hx)⟩
    have hleafPos : PosCovered K (log0 ++ [a]) 0 [(index q kind pos, K a)] (index q kind pos) :=
      ⟨(index q kind pos, K a), List.mem_cons_self, by simp,
        .leaf a, ha16, by simp [Opening.position, Nat.mod_one], rfl,
        fun x hx => List.mem_append_right _ (by simpa [Opening.reads] using hx)⟩
    cases rev with
    | nil =>
      simp only [hashLeaves, eval] at hout ⊢
      obtain ⟨hc, hp, hr⟩ := ih [(index q kind pos, K a)] (log0 ++ [a]) hleafCov live hout
      rw [hlogStep]
      refine ⟨hc, ?_, ?_⟩
      · intro idx ⟨_, he, _⟩; cases he
      · intro pos' hpos'
        rcases List.mem_cons.mp hpos' with rfl | hpos'
        · exact hp _ hleafPos
        · exact hr pos' hpos'
    | cons e tail =>
      simp only [hashLeaves, eval] at hout ⊢
      split at hout
      · split at hout
        · rename_i heq1 heq2
          obtain ⟨hc, hp, hr⟩ := ih (e :: tail) (log0 ++ [a]) hcov0 live hout
          simp only [heq1, heq2, ↓reduceIte]
          rw [← heq2, hlogStep]
          refine ⟨hc, fun idx h => hp idx (hpos0 idx h), ?_⟩
          intro pos' hpos'
          rcases List.mem_cons.mp hpos' with rfl | hpos'
          · apply hp
            exact ⟨e, List.mem_cons_self, by simp [heq1],
              .leaf a, ha16, by simp [Opening.position, Nat.mod_one], heq2,
              fun x hx => List.mem_append_right _ (by simpa [Opening.reads] using hx)⟩
          · exact hr pos' hpos'
        · simp [eval] at hout
      · rename_i hne
        have hcovNew : LiveCovered K (log0 ++ [a]) 0 ((index q kind pos, K a) :: e :: tail) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hleafCov _ List.mem_cons_self
          · exact hcov0 x hx
        obtain ⟨hc, hp, hr⟩ := ih ((index q kind pos, K a) :: e :: tail) (log0 ++ [a]) hcovNew live hout
        split
        · rename_i hcontra; exact (hne hcontra).elim
        · rw [hlogStep]
          refine ⟨hc, ?_, ?_⟩
          · intro idx h
            obtain ⟨e', he', rest_p⟩ := hpos0 idx h
            exact hp idx ⟨e', List.mem_cons_of_mem _ he', rest_p⟩
          · intro pos' hpos'
            rcases List.mem_cons.mp hpos' with rfl | hpos'
            · obtain ⟨e', he', rest_p⟩ := hleafPos
              rcases List.mem_singleton.mp he' with rfl
              exact hp _ ⟨_, List.mem_cons_self, rest_p⟩
            · exact hr pos' hpos'

theorem merged_structure (K : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (hok : (eval K (merged separatedNode p q kind)).2 = true) :
    ∃ a_top, a_top ∈ (eval K (merged separatedNode p q kind)).1.map Prod.fst ∧
      K a_top = committedRoot p kind ∧
      (∀ av ∈ (eval K (merged separatedNode p q kind)).1,
        LeafHead16 av.1 ∨ av.1 = a_top ∨
        ∃ m < 17, ∃ op : Opening Bytes State (m + 1),
          Opening.LeafTyped LeafHead16 op ∧
          op.address node K = av.1 ∧
          ∀ a ∈ (op.reads node K).tail, a ∈ (eval K (merged separatedNode p q kind)).1.map Prod.fst) ∧
      (∀ pos : Fin 22, ∃ op : Opening Bytes State 18,
        Opening.LeafTyped LeafHead16 op ∧
        op.position = index q kind pos.val ∧
        op.address node K = a_top ∧
        ∀ a ∈ (op.reads node K).tail, a ∈ (eval K (merged separatedNode p q kind)).1.map Prod.fst) := by
  unfold merged at hok ⊢
  rw [eval_bind] at hok ⊢
  cases hhl : (eval K (hashLeaves p q kind (sortedAll q kind) [])).2 with
  | none => simp [hhl, eval] at hok
  | some live0 =>
    simp only [hhl] at hok ⊢
    obtain ⟨hcov0, _, hpos0⟩ := hashLeaves_covered K p q kind (sortedAll q kind) [] []
      (fun _ h => by cases h) live0 hhl
    simp only [List.nil_append] at hcov0 hpos0
    unfold tail at hok ⊢
    dsimp only at hok ⊢
    split at hok
    · rename_i hwf
      simp only [hwf, ↓reduceIte]
      split at hok
      · rename_i hcap
        simp only [hcap, and_self, ↓reduceIte]
        unfold inPlace at hok ⊢
        split at hok
        · rename_i hinp
          simp only [hinp, and_self, ↓reduceIte]
          rw [eval_bind] at hok ⊢
          dsimp only [eval] at hok ⊢
          let nodes0 := List.take (32 * nodeCount 18 (List.map Prod.fst live0))
            (slice p.wire (mergedStart kind) (32 * mergedCapacity kind))
          cases hlev : (eval K (levels separatedNode 18 live0 nodes0)).2 with
          | none => simp [nodes0, hlev] at hok
          | some pair =>
            rcases pair with ⟨lfin, rfin⟩
            cases lfin with
            | nil => simp [nodes0, hlev] at hok
            | cons efin restfin =>
              cases restfin with
              | cons _ _ => simp [nodes0, hlev] at hok
              | nil =>
                rcases efin with ⟨ifin, dfin⟩
                change (match (eval K (levels separatedNode 18 live0 nodes0)).2 with
                  | some ([(i, d)], remaining) => decide (i = 0 ∧ d = committedRoot p kind ∧ remaining = [])
                  | _ => false) = true at hok
                rw [hlev] at hok
                simp only [decide_eq_true_eq] at hok
                obtain ⟨rfl, rfl, rfl⟩ := hok
                obtain ⟨a_top, htopMem, hKtop, hNodes, hOpen⟩ :=
                  levels_step K 17 0 ((eval K (hashLeaves p q kind (sortedAll q kind) [])).1.map Prod.fst)
                    live0 nodes0 (committedRoot p kind) [] hcov0 hlev
                have hlogEq : ((eval K (hashLeaves p q kind (sortedAll q kind) [])).1 ++
                    ((eval K (levels separatedNode 18 live0 nodes0)).1 ++ [])).map Prod.fst =
                    (eval K (hashLeaves p q kind (sortedAll q kind) [])).1.map Prod.fst ++
                    (eval K (levels separatedNode 18 live0 nodes0)).1.map Prod.fst := by
                  simp [List.map_append]
                refine ⟨a_top, ?_, hKtop, ?_, ?_⟩
                · rw [hlogEq]; exact List.mem_append_right _ htopMem
                · intro av hav
                  simp only [List.append_nil] at hav
                  rcases List.mem_append.mp hav with hav | hav
                  · obtain ⟨pos, _, he⟩ := AspisRR.RoundKS5.hashLeaves_addr K p q kind (sortedAll q kind) [] av hav
                    exact Or.inl (he ▸ leaf_head16 p kind pos)
                  · rcases hNodes av hav with hEq | ⟨m, hm, op, ht, ha, hr⟩
                    · exact Or.inr (Or.inl hEq)
                    · obtain ⟨op', htc, _, hac, hrc⟩ := opening_cast (by omega : 0 + m + 1 = m + 1) K op
                      refine Or.inr (Or.inr ⟨m, hm, op', htc ht, hac.trans ha, ?_⟩)
                      intro a ha'
                      rw [hrc] at ha'
                      rw [hlogEq]
                      rcases hr a ha' with h1 | h2
                      · exact List.mem_append_left _ h1
                      · exact List.mem_append_right _ h2
                · intro pos
                  have hmem : pos.val ∈ sortedAll q kind := by
                    simpa only [sortedAll, List.mem_mergeSort, List.mem_range] using pos.isLt
                  obtain ⟨op, ht, hp, ha, hr⟩ := hOpen (index q kind pos.val) (hpos0 pos.val hmem)
                  refine ⟨op, ht, hp, ha, ?_⟩
                  intro a ha'
                  rw [hlogEq]
                  rcases hr a ha' with h1 | h2
                  · exact List.mem_append_left _ h1
                  · exact List.mem_append_right _ h2
        · simp [eval] at hok
      · simp [eval] at hok
    · simp [eval] at hok

/-! ### 3. Lifting from an accepted `verifier` to one of the 3 `merged` trees -/

private theorem short_true_and_mem (K : Bytes → State)
    (ps : List (AspisV8R19.MemoizedProgramLaw.Program Bytes State Bool))
    (hok : (eval K (OraclePortShortCircuit.short ps)).2 = true) :
    (∀ pr ∈ ps, (eval K pr).2 = true) ∧
    (∀ av ∈ (eval K (OraclePortShortCircuit.short ps)).1,
      ∃ pr ∈ ps, av ∈ (eval K pr).1) ∧
    (∀ pr ∈ ps, ∀ av ∈ (eval K pr).1, av ∈ (eval K (OraclePortShortCircuit.short ps)).1) := by
  induction ps with
  | nil => simp [OraclePortShortCircuit.short, eval]
  | cons pr ps ih =>
    simp only [OraclePortShortCircuit.short, eval_bind] at hok ⊢
    cases hp : (eval K pr).2 with
    | false => simp [hp, eval] at hok
    | true =>
      simp only [hp] at hok ⊢
      obtain ⟨hAll, hMem, hSub⟩ := ih hok
      refine ⟨?_, ?_, ?_⟩
      · intro pr' hpr'
        rcases List.mem_cons.mp hpr' with rfl | hpr'
        · exact hp
        · exact hAll pr' hpr'
      · intro av hav
        rcases List.mem_append.mp hav with hav | hav
        · exact ⟨pr, List.mem_cons_self, hav⟩
        · obtain ⟨pr', hpr', hav'⟩ := hMem av hav
          exact ⟨pr', List.mem_cons_of_mem _ hpr', hav'⟩
      · intro pr' hpr' av hav
        rcases List.mem_cons.mp hpr' with rfl | hpr'
        · exact List.mem_append_left _ hav
        · exact List.mem_append_right _ (hSub pr' hpr' av hav)

theorem accepted_decision_root_tree (D : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (i : OraclePortStoredExperimentC4.Input) (hitAddr : Bytes)
    (accepted : (eval K (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (hitRead : hitAddr ∈ (verifierLog D K i).map Prod.fst)
    (notRow : hitAddr ∉ (rowsLog D K i).map Prod.fst) :
    ∃ p q, parseReachedS i.stored (AspisR33.Run.reached40 D (.done i) K) = some p ∧
      queries (take33 (AspisR33.Run.reached40 D (.done i) K)) = some q ∧
      ∃ kind < 3,
        hitAddr ∈ (eval K (merged separatedNode p q kind)).1.map Prod.fst ∧
        (eval K (merged separatedNode p q kind)).2 = true ∧
        ∀ av ∈ (eval K (merged separatedNode p q kind)).1, av.1 ∈ (verifierLog D K i).map Prod.fst := by
  unfold verifierLog at hitRead ⊢
  unfold AspisR33.HitMass.verifier at accepted hitRead ⊢
  rw [AspisR33.Decision.verifier_eval] at accepted hitRead ⊢
  dsimp only at accepted hitRead ⊢
  rw [show rowsLog D K i = VL D i.stored K i.statement i.proof 40 from
    rows_log_eq D i.stored K i.statement i.proof] at notRow
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hitRead
  rcases List.mem_append.mp hz with hrow | hdec
  · exact (notRow (List.mem_map.mpr ⟨z, hrow, rfl⟩)).elim
  · unfold AspisRR.RealKSBridge.dsep AspisRR.RoundKS14.decision at accepted hdec ⊢
    split at accepted
    · rename_i hguard
      simp only [hguard, and_self, ↓reduceIte] at hdec ⊢
      split at accepted
      · rename_i p q hp hq
        simp only [hp, hq] at hdec ⊢
        rw [eval_bind] at accepted hdec ⊢
        dsimp only [eval] at accepted hdec ⊢
        simp only [List.append_nil, Bool.and_eq_true] at accepted hdec ⊢
        obtain ⟨hAll, hMem, hSub⟩ := short_true_and_mem K _ accepted.1
        obtain ⟨pr, hpr, hzpr⟩ := hMem z hdec
        obtain ⟨kind, hkind, rfl⟩ := List.mem_map.mp hpr
        have hkind3 : kind < 3 := by
          change kind ∈ [0, 1, 2] at hkind
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkind
          omega
        refine ⟨p, q, hp, hq, kind, hkind3, List.mem_map.mpr ⟨z, hzpr, rfl⟩,
          hAll _ (List.mem_map.mpr ⟨kind, hkind, rfl⟩), ?_⟩
        intro av hav
        apply List.mem_map.mpr
        refine ⟨av, List.mem_append_right _ ?_, rfl⟩
        exact hSub _ (List.mem_map.mpr ⟨kind, hkind, rfl⟩) av hav
      · simp [eval] at accepted
    · simp [eval] at accepted

end AspisRR.BlitzAll5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.merged_structure
#print axioms AspisRR.BlitzAll5.merged_structure
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.accepted_decision_root_tree
#print axioms AspisRR.BlitzAll5.accepted_decision_root_tree
end
