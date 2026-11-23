import AspisRR211Inv

/-! Round 211, item 3 (the chain induction).

`chain_le_ref`: for a carrier point `x`, the root-only chain of round 209 (`chainF` with `midRY`, `updRY`,
`finR`, final score `fbV`), run from a start state with `k` trees to come on the forest of `x`, is at most
the mass, on the reference table, of the event 'some read of the reference run `refProg` is a danger
input of `x`', summed with the reference log so far (`rl`).
The proof is by induction on `k`. Each stage is compared oracle by oracle (`lazy_le_tables`):
if the reference stage reads a danger input the right side is 1; otherwise the two oracles agree on
the reads of the reference stage, the real stage is the reference stage with private entries inserted
(`midR_split`), every private entry and every tree entry is a danger input (`privE_dang`,
`tree_log_danger_staged`), and the invariant `ChainInv` is kept.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round211
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
attribute [local instance] Classical.propDecidable

/-- The root-only chain of round 209 on the staged table of `x`. -/
noncomputable def chainX {N : Nat} (x : XN N TT) (D : LiteralByteProtocol.Decoder) (k : Nat)
    (g : Fin k → FullTree TT) (y : YS) (cur : Table Bytes State) : ℚ :=
  chainF TT (stagedTau (tauX x) x.2.2.1) 0 (midRY (tapeOf (tauX x))) (addrY (tapeOf (tauX x)))
    updRY (finR (tapeOf (tauX x)) D (fbV x.2.2.1 D)) k g y cur

/-- The invariant of the induction. -/
noncomputable def ChainInv {N : Nat} (x : XN N TT) (k : Nat) (g : Fin k → FullTree TT) (y : YS)
    (cur cu : Table Bytes State) (rl : List (Bytes × State)) : Prop :=
  k ≤ N ∧ (∀ i : Fin k, ∃ h : N - k + i.val < N, g i = x.2.2.2 ⟨N - k + i.val, h⟩) ∧
  StInv x y.1 ∧ y.1.stages = k ∧
  Round178.Extends (stagedTau (tauX x) x.2.2.1) cur ∧
  (∀ a, ¬ DangerN TT x a → cur a = cu a) ∧
  InsRel (fun e => DangerN TT x e.1) rl y.2 ∧
  (∀ e ∈ rl, cu e.1 = some e.2)

theorem run_vs_fin (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (y : St) (hs : y.isStart) (h0 : y.stages = 0) :
    (eval K (runR tape D y)).2 = (eval K (finG D (toR y))).2 ∧
      InsRel (LeafSt tape K y) (eval K (finG D (toR y))).1 (eval K (runR tape D y)).1 := by
  cases y with
  | @fresh n C j xs hs' q h =>
    have hn : n = 0 := h0
    subst hn
    rw [runR_fresh_zero]
    exact ⟨rfl, InsRel.refl _ _⟩
  | ready f j xs hs' q hx => simp [St.isStart] at hs
  | @after n f j xs hs' q hx tr =>
    have hn : n = 0 := h0
    subst hn
    exact runR_after_zero tape D K f j xs hs' q hx tr

theorem root_stage (a : Nat → Bytes) (t : Table Bytes State) (f : FullTree TT) :
    PartialTree.root a t TT (projS a t TT f) = rootT f := rfl

theorem fin_bounds (tape : Nat → State) (D : LiteralByteProtocol.Decoder) {m : Nat}
    (labels : Fin m → State) :
    ∀ (y : YS) (c : Table Bytes State), 0 ≤ finR tape D (fbV labels D) y c ∧
      finR tape D (fbV labels D) y c ≤ 1 :=
  fun y c => AspisRR.LazyContext.bounds _ _ _ (fun r => fbV_bounds labels D _)

theorem chain_zero {N : Nat} (x : XN N TT) (D : LiteralByteProtocol.Decoder)
    (g : Fin 0 → FullTree TT) (y : YS) (cur cu : Table Bytes State) (rl : List (Bytes × State))
    (hI : ChainInv x 0 g y cur cu rl) :
    chainX x D 0 g y cur ≤ lazyMean (refProg (ρx x) D 0 (toR y.1)) cu
      (fun s => if ∃ e ∈ rl ++ s.1, DangerN TT x e.1 then (1 : ℚ) else 0) := by
  obtain ⟨hkN, hgf, hy, hst, ext, hag, hins, hrl⟩ := hI
  show lazyMean (runR (tapeOf (tauX x)) D y.1) cur
      (fun s => fbV x.2.2.1 D (y.2 ++ s.1, s.2)) ≤ lazyMean (finG D (toR y.1)) cu _
  refine lazy_le_tables _ _ cur cu _ _ (fun H => ?_)
  have hKK : ∀ a, ¬ DangerN TT x a → complete cur H a = complete cu H a := fun a ha => by
    simp only [complete, hag a ha]
  by_cases hd : ∃ e ∈ rl ++ (eval (complete cu H) (finG D (toR y.1))).1, DangerN TT x e.1
  · rw [if_pos hd]
    exact (fbV_bounds x.2.2.1 D _).2
  · rw [if_neg hd]
    have hsafe : ∀ q ∈ rl ++ (eval (complete cu H) (finG D (toR y.1))).1,
        ¬ DangerN TT x q.1 := fun q hq hdq => hd ⟨q, hq, hdq⟩
    have heq : eval (complete cur H) (finG D (toR y.1)) = eval (complete cu H) (finG D (toR y.1)) :=
      eval_agree_danger (DangerN TT x) _ _ _ hKK (fun e he => hsafe e (List.mem_append_right _ he))
    obtain ⟨hs2, hrel⟩ := run_vs_fin (tapeOf (tauX x)) D (complete cur H) y.1 hy.2.1 hst
    rw [heq] at hs2 hrel
    obtain ⟨P, hP⟩ := finG_tail D (complete cu H) (toR y.1)
    have hlab : ∀ (input : Bytes) (j : Fin (Bc N)),
        Round56.SuppliedLabel input (x.2.2.1 j) → DangerN TT x input :=
      fun input j hj => Or.inl ⟨j, hj⟩
    have hIns : InsRel (fun e => DangerN TT x e.1)
        (rl ++ (eval (complete cu H) (finG D (toR y.1))).1)
        (y.2 ++ (eval (complete cur H) (runR (tapeOf (tauX x)) D y.1)).1) :=
      hins.append (hrel.mono (fun e he => privE_dang x (complete cur H) y.1 hy e (Or.inr he)))
    have hcons : ∀ q ∈ rl ++ (eval (complete cu H) (finG D (toR y.1))).1,
        q.2 = complete cu H q.1 := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact (complete_cached cu H q.1 q.2 (hrl q hq)).symm
      · exact FS.eval_consistent _ _ q hq
    have hout : (eval (complete cur H) (runR (tapeOf (tauX x)) D y.1)).2 =
        ((eval (complete cu H) (finG D (toR y.1))).2.1,
          (eval (complete cu H) (finG D (toR y.1))).2.2) := by rw [hs2]
    unfold fbV
    rw [if_neg]
    rw [hout]
    exact terminal_transfer (DangerN TT x) x.2.2.1 hlab D _ _ (rl ++ P) (complete cu H) _ _
      hIns (by rw [List.append_assoc, ← hP]) hcons hsafe

set_option linter.constructorNameAsVariable false in
theorem step_B {N : Nat} (x : XN N TT) (D : LiteralByteProtocol.Decoder)
    (hg : GoodTape N (tapeOf (tauX x)))
    (inj : Function.Injective (tauEquiv N (tauX x)).2) (k : Nat)
    (ih : ∀ (g : Fin k → FullTree TT) (y : YS) (cur cu : Table Bytes State)
      (rl : List (Bytes × State)), ChainInv x k g y cur cu rl →
      chainX x D k g y cur ≤ lazyMean (refProg (ρx x) D k (toR y.1)) cu
        (fun s => if ∃ e ∈ rl ++ s.1, DangerN TT x e.1 then (1 : ℚ) else 0))
    (g : Fin (k + 1) → FullTree TT) (y : YS) (cur cu : Table Bytes State)
    (rl : List (Bytes × State))
    (hkN : k + 1 ≤ N)
    (hgf : ∀ i : Fin (k + 1), ∃ h : N - (k + 1) + i.val < N, g i = x.2.2.2 ⟨N - (k + 1) + i.val, h⟩)
    (hy : StInv x y.1) (hst : y.1.stages = k + 1)
    (ext : Round178.Extends (stagedTau (tauX x) x.2.2.1) cur)
    (hag : ∀ a, ¬ DangerN TT x a → cur a = cu a)
    (hins : InsRel (fun e => DangerN TT x e.1) rl y.2)
    (hrl : ∀ e ∈ rl, cu e.1 = some e.2)
    (m : View Bytes State St) (m' : View Bytes State StR) (Kp : Bytes → State)
    (a : Nat → Bytes) (ha_def : a = addrS (tapeOf (tauX x)) m.2)
    (hm1 : toR m.2 = m'.2)
    (hIns1 : InsRel (fun e => DangerN TT x e.1) m'.1 m.1)
    (hrdy : ∃ (f : Reply → CampN k) (j : Nat) (xs hs' : List Public) (q : Nat) (hx : History),
      m.2 = St.ready f j xs hs' q hx ∧ hx.replies.length = j ∧ j + k + 1 = N ∧
      ∃ hj : j < N, ∀ i : Fin KK, hx.table (deriveN (tapeOf (tauX x)) j i.val) =
        some (x.2.1 (⟨j, hj⟩, i)))
    (rl0 : Round172.ReadLog cur m.1)
    (hKp1 : ∀ e ∈ m'.1, e.2 = Kp e.1) (hKp2 : ∀ a v, cu a = some v → Kp a = v) :
    (if PartialFresh (stagedTau (tauX x) x.2.2.1) (Round167.cacheWrites m.1 cur)
        (PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
          (projS a (stagedTau (tauX x) x.2.2.1) TT (g 0))) then
      chainF TT (stagedTau (tauX x) x.2.2.1) 0 (midRY (tapeOf (tauX x))) (addrY (tapeOf (tauX x)))
        updRY (finR (tapeOf (tauX x)) D (fbV x.2.2.1 D)) k (fun i => g i.succ)
        (updRY y m
          (PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
              (projS a (stagedTau (tauX x) x.2.2.1) TT (g 0)),
            PartialTree.root a (stagedTau (tauX x) x.2.2.1) TT
              (projS a (stagedTau (tauX x) x.2.2.1) TT (g 0))))
        (Round167.cacheWrites
          (PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
            (projS a (stagedTau (tauX x) x.2.2.1) TT (g 0)))
          (Round167.cacheWrites m.1 cur))
    else 0) ≤
    lazyMean (refProg (ρx x) D k (updRoot (ρx x) m'.2)) (Round167.cacheWrites m'.1 cu)
      (fun s => if ∃ e ∈ rl ++ (m'.1 ++ s.1, s.2).1, DangerN TT x e.1 then (1 : ℚ) else 0) := by
  obtain ⟨f, j, xs, hs', q, hx, hz, hrep, hjk, hj, htab⟩ := hrdy
  have haddr : ∀ i (hi : i < KL), a i = LA (x.2.1 (⟨j, hj⟩, ⟨i, hi⟩)) := by
    intro i hi
    rw [ha_def, hz]
    exact ha_of_table x hx j hj hrep htab i hi
  obtain ⟨h0, hg0⟩ := hgf 0
  have hc : (⟨N - (k + 1) + (0 : Fin (k + 1)).val, h0⟩ : Fin N) = ⟨j, hj⟩ :=
    Fin.ext (by simp only [Fin.val_zero]; omega)
  have hg0' : g 0 = x.2.2.2 ⟨j, hj⟩ := by rw [hg0, hc]
  rw [hg0']
  have hdl : ∀ e ∈ PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 ⟨j, hj⟩)), DangerN TT x e.1 :=
    fun e he => tree_log_danger_staged x inj ⟨j, hj⟩ a haddr
      AspisRR.Round186.perfect18_internal e he
  have hll := tree_log_len_staged x inj ⟨j, hj⟩ a haddr
  have hroot : PartialTree.root a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 ⟨j, hj⟩)) = ρx x j := by
    rw [root_stage]
    simp only [ρx, dif_pos hj]
  split
  case isFalse hfr =>
    exact (AspisRR.LazyContext.bounds _ _ _ (fun r => by split <;> norm_num)).1
  case isTrue hfr =>
    obtain ⟨l1, hl1⟩ : ∃ l1, l1 = PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 ⟨j, hj⟩)) := ⟨_, rfl⟩
    rw [← hl1] at hfr hdl hll ⊢
    rw [hroot]
    have hy'1 : (updRY y m (l1, ρx x j)).1 =
        St.after f j xs hs' q (histAdd hx l1) ([], ρx x j) := by
      show updSR m.2 (l1, ρx x j) = _
      rw [hz]
      rfl
    have hext' : Round178.Extends (stagedTau (tauX x) x.2.2.1)
        (Round167.cacheWrites l1 (Round167.cacheWrites m.1 cur)) :=
      extends_partial _ _ _ (extends_reads _ cur m.1 ext rl0) hfr
    have hag1 : ∀ b, ¬ DangerN TT x b →
        Round167.cacheWrites m.1 cur b = Round167.cacheWrites m'.1 cu b :=
      fun b hb => insrel_cacheWrites (DangerN TT x) hIns1 cur cu hag b hb
    have hag' : ∀ b, ¬ DangerN TT x b →
        Round167.cacheWrites l1 (Round167.cacheWrites m.1 cur) b =
          Round167.cacheWrites m'.1 cu b := by
      intro b hb
      rw [Round167.cacheWrites_safe (DangerN TT x) l1 _ hdl b hb]
      exact hag1 b hb
    have hins' : InsRel (fun e => DangerN TT x e.1) (rl ++ m'.1) (updRY y m (l1, ρx x j)).2 := by
      have := (hins.append hIns1).append
        (InsRel.skips (E := fun e : Bytes × State => DangerN TT x e.1) [] l1 hdl)
      simp only [List.append_nil] at this
      exact this
    have hrl' : ∀ e ∈ rl ++ m'.1, Round167.cacheWrites m'.1 cu e.1 = some e.2 := by
      obtain ⟨c1, c2⟩ := cw_pres Kp m'.1 cu hKp1 hKp2
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact c1 e.1 e.2 (hrl e he)
      · exact c2 e he
    have hgf' : ∀ i : Fin k, ∃ h : N - k + i.val < N,
        (fun i : Fin k => g i.succ) i = x.2.2.2 ⟨N - k + i.val, h⟩ := by
      intro i
      obtain ⟨h, e⟩ := hgf i.succ
      refine ⟨by omega, ?_⟩
      show g i.succ = _
      rw [e]
      exact congrArg x.2.2.2 (Fin.ext (by simp only [Fin.val_succ]; omega))
    have hI' : ChainInv x k (fun i => g i.succ) (updRY y m (l1, ρx x j))
        (Round167.cacheWrites l1 (Round167.cacheWrites m.1 cur)) (Round167.cacheWrites m'.1 cu)
        (rl ++ m'.1) := by
      refine ⟨by omega, hgf', ?_, ?_, hext', hag', hins', hrl'⟩
      · rw [hy'1]
        show RepInv N (St.after f j xs hs' q (histAdd hx l1) ([], ρx x j)) ∧ _ ∧ _
        refine ⟨⟨hrep, hjk⟩, trivial, ?_⟩
        show ∃ hj : j < N, (∀ i : Fin KK, (histAdd hx l1).table
            (deriveN (tapeOf (tauX x)) j i.val) = some (x.2.1 (⟨j, hj⟩, i))) ∧
          ρx x j = rootT (x.2.2.2 ⟨j, hj⟩)
        refine ⟨hj, fun i => ?_, ?_⟩
        · show (l1.foldl (fun tab av => put tab av.1 av.2) hx.table)
            (deriveN (tapeOf (tauX x)) j i.val) = _
          rw [foldl_put_other _ l1 _ (fun e he heq => ?_)]
          · exact htab i
          · have := hll e he
            rw [heq, AspisRR.Round209.deriveN_length] at this
            omega
        · simp only [ρx, dif_pos hj]
      · rw [hy'1]
        rfl
    have ihr := ih (fun i => g i.succ) _ _ _ _ hI'
    unfold chainX at ihr
    have hR : toR (updRY y m (l1, ρx x j)).1 = updRoot (ρx x) m'.2 := by
      rw [hy'1, ← hm1, hz]
      rfl
    rw [hR] at ihr
    simpa only [List.append_assoc] using ihr

theorem chain_le_ref {N : Nat} (x : XN N TT) (D : LiteralByteProtocol.Decoder)
    (hg : GoodTape N (tapeOf (tauX x)))
    (inj : Function.Injective (tauEquiv N (tauX x)).2) :
    ∀ (k : Nat) (g : Fin k → FullTree TT) (y : YS) (cur cu : Table Bytes State)
      (rl : List (Bytes × State)), ChainInv x k g y cur cu rl →
      chainX x D k g y cur ≤ lazyMean (refProg (ρx x) D k (toR y.1)) cu
        (fun s => if ∃ e ∈ rl ++ s.1, DangerN TT x e.1 then (1 : ℚ) else 0) := by
  intro k
  induction k with
  | zero => intro g y cur cu rl hI; exact chain_zero x D g y cur cu rl hI
  | succ k ih =>
    intro g y cur cu rl hI
    obtain ⟨hkN, hgf, hy, hst, ext, hag, hins, hrl⟩ := hI
    unfold chainX
    simp only [chainF]
    rw [show refProg (ρx x) D (k+1) (toR y.1) = bind (midRef (toR y.1))
      (fun z' => refProg (ρx x) D k (updRoot (ρx x) z')) from rfl, Round180.lazy_bind]
    refine lazy_le_tables _ _ cur cu _ _ (fun H => ?_)
    dsimp only
    have hKK : ∀ a, ¬ DangerN TT x a → complete cur H a = complete cu H a := fun a ha => by
      simp only [complete, hag a ha]
    by_cases hd : ∃ e ∈ (eval (complete cu H) (midRef (toR y.1))).1, DangerN TT x e.1
    · -- the reference stage reads a danger input: the right side is 1
      have hconst : (fun s : View Bytes State (Outcome × Bool) =>
          if ∃ e ∈ rl ++ ((eval (complete cu H) (midRef (toR y.1))).1 ++ s.1, s.2).1,
            DangerN TT x e.1 then (1 : ℚ) else 0) = fun _ => 1 := by
        funext s
        obtain ⟨e, he, hde⟩ := hd
        exact if_pos ⟨e, List.mem_append_right _ (List.mem_append_left _ he), hde⟩
      rw [hconst, FS.lazyMean_const]
      split
      · exact (chainF_bounds _ _ _ _ _ _ (fin_bounds _ D x.2.2.1) k _ _ _).2
      · exact zero_le_one
    · have hsafeM : ∀ e ∈ (eval (complete cu H) (midRef (toR y.1))).1, ¬ DangerN TT x e.1 :=
        fun e he hde => hd ⟨e, he, hde⟩
      have e1 : eval (complete cur H) (midRef (toR y.1)) = eval (complete cu H) (midRef (toR y.1)) :=
        eval_agree_danger (DangerN TT x) _ _ _ hKK hsafeM
      obtain ⟨hs1, hs2⟩ := midR_split (tapeOf (tauX x)) N (complete cur H) y.1 hy.1
      rw [e1] at hs1 hs2
      have hIns1 : InsRel (fun e => DangerN TT x e.1) (eval (complete cu H) (midRef (toR y.1))).1
          (eval (complete cur H) (midR (tapeOf (tauX x)) y.1)).1 :=
        hs2.mono (fun e he => privE_dang x (complete cur H) y.1 hy e he)
      exact step_B x D hg inj k ih g y cur cu rl hkN hgf hy hst ext hag hins hrl
        (eval (complete cur H) (midR (tapeOf (tauX x)) y.1))
        (eval (complete cu H) (midRef (toR y.1))) (complete cu H)
        (addrS (tapeOf (tauX x)) (eval (complete cur H) (midR (tapeOf (tauX x)) y.1)).2) rfl hs1 hIns1
        (midR_ready_info x hg cur ext H y.1 hy.1 hy.2.1 k hst)
        (Round172.eval_read_log (midR (tapeOf (tauX x)) y.1) cur H)
        (FS.eval_consistent _ _) (fun a v h => complete_cached cu H a v h)

#print axioms run_vs_fin
#print axioms chain_zero
#print axioms step_B
#print axioms chain_le_ref
end AspisRR.Round211
end
