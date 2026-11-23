import AspisRRSalt13Call

/-! RR-SALT round 14, item 1: cache-value invariance of the leaf-cache chain.

`ChainL D m σ k y vl` (round 13) is the mean, along the sampled chain of one call, of the
indicator that a stage salt is the 32-byte suffix of a key of the growing cache log. This module
proves that it depends on the log `vl` only through the SET OF 32-BYTE SUFFIXES of its keys:

* `ChainL_suf`: if `vl` and `vl2` have the same set of key suffixes (`SufEq`) and `y`, `y2` have the
  same stage index and roots, then `ChainL D m σ k y vl = ChainL D m σ k y2 vl2`.
* `ChainL_vals`: in particular two logs with the same list of keys (values arbitrary, for example
  the values of the call's own sampler reads) give the same chain.

The value of a cache entry is read in exactly one place of the chain: the stage program's read of
the challenge address. The proof shows that the rest of the chain does not depend on that value:
the value only enters the PAYLOAD of the leaf addresses of the next tree, and the indicator reads
the leaf addresses only through their suffix, which is the stage salt (`famAddr_suffix`). The tree
samples are transported along the identity on the cells (`trEquiv`, a bijection of the two sample
spaces) between two address functions with equal suffixes. Hence a cached value and a fresh
uniform value give the same mass, and the table of the cache is not used beyond its keys.

Nothing is assumed about the adversary, the programs or the data beyond what round 13 assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt14
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
open AspisRR.RoundSalt13
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

/-! ### Key suffixes -/

/-- Every key of `k` has a key of `k2` with the same 32-byte suffix. -/
def SufSub (k k2 : List Bytes) : Prop :=
  ∀ x ∈ k, ∃ x' ∈ k2, AspisRR.Round123.seedSuffix x = AspisRR.Round123.seedSuffix x'

/-- The two key lists have the same set of 32-byte suffixes. -/
def SufEq (k k2 : List Bytes) : Prop := SufSub k k2 ∧ SufSub k2 k

theorem SufEq.append {a a2 b b2 : List Bytes} (ha : SufEq a a2) (hb : SufEq b b2) :
    SufEq (a ++ b) (a2 ++ b2) := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨x', hx', e⟩ := ha.1 x h
      exact ⟨x', List.mem_append.mpr (Or.inl hx'), e⟩
    · obtain ⟨x', hx', e⟩ := hb.1 x h
      exact ⟨x', List.mem_append.mpr (Or.inr hx'), e⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨x', hx', e⟩ := ha.2 x h
      exact ⟨x', List.mem_append.mpr (Or.inl hx'), e⟩
    · obtain ⟨x', hx', e⟩ := hb.2 x h
      exact ⟨x', List.mem_append.mpr (Or.inr hx'), e⟩

theorem SufEq.refl (k : List Bytes) : SufEq k k :=
  ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩

theorem saltHit_of_sub (T : Round176.HashTree) (σ : Nat → State) {k k2 : List Bytes}
    (h : SufSub k k2) (hh : SaltHit T σ k) : SaltHit T σ k2 := by
  obtain ⟨x, hx, p, hp, e⟩ := hh
  obtain ⟨x', hx', e'⟩ := h x hx
  exact ⟨x', hx', p, hp, e'.symm.trans e⟩

theorem saltHit_iff (T : Round176.HashTree) (σ : Nat → State) {k k2 : List Bytes}
    (h : SufEq k k2) : SaltHit T σ k ↔ SaltHit T σ k2 :=
  ⟨saltHit_of_sub T σ h.1, saltHit_of_sub T σ h.2⟩

/-- Pointwise related logs have the same key suffixes. -/
theorem sufEq_of_forall2 {l l2 : List (Bytes × State)}
    (h : List.Forall₂ (fun e e' : Bytes × State =>
      AspisRR.Round123.seedSuffix e.1 = AspisRR.Round123.seedSuffix e'.1 ∧ e.2 = e'.2) l l2) :
    SufEq (l.map Prod.fst) (l2.map Prod.fst) := by
  induction h with
  | nil => exact SufEq.refl _
  | @cons x y xs ys hr _ ih =>
    have h1 : SufEq [x.1] [y.1] :=
      ⟨fun z hz => ⟨y.1, by simp, by simp at hz; rw [hz]; exact hr.1⟩,
       fun z hz => ⟨x.1, by simp, by simp at hz; rw [hz]; exact hr.1.symm⟩⟩
    have := SufEq.append h1 ih
    simpa using this

/-! ### Transport of the tree samples between two address functions -/

/-- The identity on the cells: the sample spaces over the empty table do not depend on the leaf
addresses. -/
def trS (a a' : Nat → Bytes) :
    (T : Round176.HashTree) → PartialTree.Samples a emptyT T → PartialTree.Samples a' emptyT T
  | .leaf _, s => (show State from s)
  | .node l r, s => (trS a a' l s.1, trS a a' r s.2.1, s.2.2)

theorem trS_root (a a' : Nat → Bytes) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a emptyT T),
      PartialTree.root a' emptyT T (trS a a' T s) = PartialTree.root a emptyT T s
  | .leaf _, _ => rfl
  | .node _ _, _ => rfl

theorem trS_inv (a a' : Nat → Bytes) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a emptyT T),
      trS a' a T (trS a a' T s) = s
  | .leaf _, _ => rfl
  | .node l r, ⟨s1, s2, s3⟩ => by
    simp only [trS]
    rw [trS_inv a a' l s1, trS_inv a a' r s2]

/-- The bijection of the two sample spaces. -/
def trEquiv (a a' : Nat → Bytes) (T : Round176.HashTree) :
    PartialTree.Samples a emptyT T ≃ PartialTree.Samples a' emptyT T where
  toFun := trS a a' T
  invFun := trS a' a T
  left_inv := trS_inv a a' T
  right_inv := trS_inv a' a T

theorem trS_log (τ : Fin 256) (a a' : Nat → Bytes)
    (hs : ∀ i, AspisRR.Round123.seedSuffix (a i) = AspisRR.Round123.seedSuffix (a' i)) :
    ∀ (T : Round176.HashTree) (s : PartialTree.Samples a emptyT T),
      List.Forall₂ (fun e e' : Bytes × State =>
        AspisRR.Round123.seedSuffix e.1 = AspisRR.Round123.seedSuffix e'.1 ∧ e.2 = e'.2)
        (logT τ a emptyT T s) (logT τ a' emptyT T (trS a a' T s))
  | .leaf i, s => by
    exact List.Forall₂.cons ⟨hs i, rfl⟩ List.Forall₂.nil
  | .node l r, s => by
    have h1 := trS_log τ a a' hs l s.1
    have h2 := trS_log τ a a' hs r s.2.1
    have e1 : PartialTree.root a' emptyT l (trS a a' l s.1) = PartialTree.root a emptyT l s.1 :=
      trS_root a a' l s.1
    have e2 : PartialTree.root a' emptyT r (trS a a' r s.2.1) = PartialTree.root a emptyT r s.2.1 :=
      trS_root a a' r s.2.1
    have h3 : List.Forall₂ (fun e e' : Bytes × State =>
        AspisRR.Round123.seedSuffix e.1 = AspisRR.Round123.seedSuffix e'.1 ∧ e.2 = e'.2)
        [(nodeAddrT τ (PartialTree.root a emptyT l s.1) (PartialTree.root a emptyT r s.2.1), s.2.2)]
        [(nodeAddrT τ (PartialTree.root a' emptyT l (trS a a' l s.1))
          (PartialTree.root a' emptyT r (trS a a' r s.2.1)), s.2.2)] := by
      rw [e1, e2]
      exact List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil
    exact List.rel_append (List.rel_append h1 h2) h3

/-! ### The leaf addresses of a stage have the stage salts as suffixes -/

theorem addrS_suffix (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (y : Yc) (c : State)
    (i : Nat) :
    AspisRR.Round123.seedSuffix (RoundSalt13.addrS D m σ y c i) = bytes (σ y.s i) := by
  unfold RoundSalt13.addrS
  split_ifs <;> exact famAddr_suffix _ _ _ _

/-! ### The lazy read of the stage program -/

theorem lazy_ask_const (a : Bytes) (t : Table Bytes State) (F : View Bytes State State → ℚ)
    (r : ℚ) (hc : ∀ v : State, F ([(a, v)], v) = r) :
    lazyMean (Program.ask a (fun c => Program.done c)) t F = r := by
  cases ht : t a with
  | some v =>
    simp only [lazyMean, ht]
    exact hc v
  | none =>
    simp only [lazyMean, ht]
    have : (mean fun v : State => F ([(a, v)], v)) = mean (fun _ : State => r) := mean_congr hc
    rw [this]
    exact mean_const r

theorem lazy_mid_inv (D : R3Data) (m : Nat) (y y2 : Yc) (hs : y.s = y2.s) (h0 : y.r0 = y2.r0)
    (h1 : y.r1 = y2.r1) (t t2 : Table Bytes State) (F F2 : View Bytes State State → ℚ)
    (h : ∀ mm mm2 : View Bytes State State, mm.1.map Prod.fst = mm2.1.map Prod.fst →
      F mm = F2 mm2) :
    lazyMean (midC D m y) t F = lazyMean (midC D m y2) t2 F2 := by
  by_cases hy : y.s % 3 = 2
  · have hy2 : y2.s % 3 = 2 := by rw [← hs]; exact hy
    rw [midC_ask D m y hy, midC_ask D m y2 hy2, ← hs, ← h0, ← h1]
    have e1 := lazy_ask_const (D.chal m (y.s / 3) y.r0 y.r1) t F
      (F2 ([(D.chal m (y.s / 3) y.r0 y.r1, 0)], 0))
      (fun v => h ([(D.chal m (y.s / 3) y.r0 y.r1, v)], v)
        ([(D.chal m (y.s / 3) y.r0 y.r1, 0)], 0) rfl)
    have e2 := lazy_ask_const (D.chal m (y.s / 3) y.r0 y.r1) t2 F2
      (F2 ([(D.chal m (y.s / 3) y.r0 y.r1, 0)], 0))
      (fun v => (h ([(D.chal m (y.s / 3) y.r0 y.r1, 0)], 0)
        ([(D.chal m (y.s / 3) y.r0 y.r1, v)], v) rfl).symm.trans
        (h ([(D.chal m (y.s / 3) y.r0 y.r1, 0)], 0)
        ([(D.chal m (y.s / 3) y.r0 y.r1, 0)], 0) rfl))
    rw [e1, e2]
  · have hy2 : ¬ y2.s % 3 = 2 := by rw [← hs]; exact hy
    rw [midC_done D m y hy, midC_done D m y2 hy2]
    show F ([], 0) = F2 ([], 0)
    exact h _ _ rfl

/-! ### The invariance -/

theorem ChainL_suf (D : R3Data) (m : Nat) (σ : Nat → Nat → State) :
    ∀ (k : Nat) (y y2 : Yc) (vl vl2 : List (Bytes × State)),
      y.s = y2.s → y.r0 = y2.r0 → y.r1 = y2.r1 →
      SufEq (vl.map Prod.fst) (vl2.map Prod.fst) →
      ChainL D m σ k y vl = ChainL D m σ k y2 vl2 := by
  intro k
  induction k with
  | zero => intro y y2 vl vl2 _ _ _ _; simp [ChainL, IndC]
  | succ k ih =>
    intro y y2 vl vl2 hs h0 h1 hv
    simp only [ChainL, IndC]
    apply lazy_mid_inv D m y y2 hs h0 h1
    intro mm mm2 hm
    have hmm : SufEq (mm.1.map Prod.fst) (mm2.1.map Prod.fst) := by
      rw [hm]; exact SufEq.refl _
    have hkeys : SufEq ((vl ++ mm.1).map Prod.fst) ((vl2 ++ mm2.1).map Prod.fst) := by
      simpa only [List.map_append] using SufEq.append hv hmm
    have hh : hitJ σ y mm vl = hitJ σ y2 mm2 vl2 := by
      unfold hitJ
      rw [← hs]
      by_cases hc : SaltHit TT3 (σ y.s) ((vl ++ mm.1).map Prod.fst)
      · rw [if_pos hc, if_pos ((saltHit_iff _ _ hkeys).mp hc)]
      · rw [if_neg hc, if_neg (fun hc2 => hc ((saltHit_iff _ _ hkeys).mpr hc2))]
    rw [hh]
    congr 1
    have hsuf : ∀ i, AspisRR.Round123.seedSuffix (RoundSalt13.addrS D m σ y mm.2 i) =
        AspisRR.Round123.seedSuffix (RoundSalt13.addrS D m σ y2 mm2.2 i) := by
      intro i
      rw [addrS_suffix, addrS_suffix, hs]
    refine Eq.trans ?_ (mean_equiv
      (trEquiv (RoundSalt13.addrS D m σ y mm.2) (RoundSalt13.addrS D m σ y2 mm2.2) TT3)
      (fun s' : PartialTree.Samples (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 =>
        IndC D.tag TT3 (midC D m) (RoundSalt13.addrS D m σ) updC (hitJ σ) k
        (updC y2 mm2 (logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s',
          PartialTree.root (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s'))
        (vl2 ++ mm2.1 ++ logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s')))
    apply mean_congr
    intro s
    show _ = IndC D.tag TT3 (midC D m) (RoundSalt13.addrS D m σ) updC (hitJ σ) k
        (updC y2 mm2 (logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 (trS _ _ TT3 s),
          PartialTree.root (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 (trS _ _ TT3 s)))
        (vl2 ++ mm2.1 ++ logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 (trS _ _ TT3 s))
    have hl := trS_log D.tag _ _ hsuf TT3 s
    have hr := trS_root (RoundSalt13.addrS D m σ y mm.2) (RoundSalt13.addrS D m σ y2 mm2.2) TT3 s
    apply ih
    · simp only [updC]; rw [hs]
    · simp only [updC]
      rw [hr, hs, h0]
    · simp only [updC]
      rw [hr, hs, h1]
    · have := SufEq.append hkeys (sufEq_of_forall2 hl)
      simpa only [List.map_append, List.append_assoc] using this

/-- Two logs with the same list of keys (arbitrary values) give the same chain. -/
theorem ChainL_vals (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (k : Nat) (y : Yc)
    (vl vl2 : List (Bytes × State)) (h : vl.map Prod.fst = vl2.map Prod.fst) :
    ChainL D m σ k y vl = ChainL D m σ k y vl2 :=
  ChainL_suf D m σ k y y vl vl2 rfl rfl rfl (by rw [h]; exact SufEq.refl _)

/-! ### The monotone form: a log whose key suffixes are contained in those of a fixed log

The real cache log of a call contains the sampler's reads of the attempts up to the stopping
attempt, which depends on the call's derivation answers; its key suffixes are contained in those
of the log of all eight attempts, which does not. `ChainL_sub` is the form for that use. -/

theorem SufSub.append {a a2 b b2 : List Bytes} (ha : SufSub a a2) (hb : SufSub b b2) :
    SufSub (a ++ b) (a2 ++ b2) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨x', hx', e⟩ := ha x h
    exact ⟨x', List.mem_append.mpr (Or.inl hx'), e⟩
  · obtain ⟨x', hx', e⟩ := hb x h
    exact ⟨x', List.mem_append.mpr (Or.inr hx'), e⟩

theorem lazy_ask_le (a : Bytes) (t t2 : Table Bytes State) (F F2 : View Bytes State State → ℚ)
    (hc : ∀ v v' : State, F ([(a, v)], v) ≤ F2 ([(a, v')], v')) :
    lazyMean (Program.ask a (fun c => Program.done c)) t F ≤
      lazyMean (Program.ask a (fun c => Program.done c)) t2 F2 := by
  cases ht : t a with
  | some v =>
    cases ht2 : t2 a with
    | some v' =>
      simp only [lazyMean, ht, ht2]
      exact hc v v'
    | none =>
      simp only [lazyMean, ht, ht2]
      calc F ([(a, v)], v) = mean (fun _ : State => F ([(a, v)], v)) := (mean_const _).symm
        _ ≤ _ := FS.mean_mono (fun v' => hc v v')
  | none =>
    cases ht2 : t2 a with
    | some v' =>
      simp only [lazyMean, ht, ht2]
      calc _ ≤ mean (fun _ : State => F2 ([(a, v')], v')) := FS.mean_mono (fun v => hc v v')
        _ = _ := mean_const _
    | none =>
      simp only [lazyMean, ht, ht2]
      exact FS.mean_mono (fun v => hc v v)

theorem lazy_mid_le (D : R3Data) (m : Nat) (y y2 : Yc) (hs : y.s = y2.s) (h0 : y.r0 = y2.r0)
    (h1 : y.r1 = y2.r1) (t t2 : Table Bytes State) (F F2 : View Bytes State State → ℚ)
    (h : ∀ mm mm2 : View Bytes State State, mm.1.map Prod.fst = mm2.1.map Prod.fst →
      F mm ≤ F2 mm2) :
    lazyMean (midC D m y) t F ≤ lazyMean (midC D m y2) t2 F2 := by
  by_cases hy : y.s % 3 = 2
  · have hy2 : y2.s % 3 = 2 := by rw [← hs]; exact hy
    rw [midC_ask D m y hy, midC_ask D m y2 hy2, ← hs, ← h0, ← h1]
    exact lazy_ask_le _ t t2 F F2 (fun v v' => h _ _ rfl)
  · have hy2 : ¬ y2.s % 3 = 2 := by rw [← hs]; exact hy
    rw [midC_done D m y hy, midC_done D m y2 hy2]
    show F ([], 0) ≤ F2 ([], 0)
    exact h _ _ rfl

theorem ChainL_sub (D : R3Data) (m : Nat) (σ : Nat → Nat → State) :
    ∀ (k : Nat) (y y2 : Yc) (vl vl2 : List (Bytes × State)),
      y.s = y2.s → y.r0 = y2.r0 → y.r1 = y2.r1 →
      SufSub (vl.map Prod.fst) (vl2.map Prod.fst) →
      ChainL D m σ k y vl ≤ ChainL D m σ k y2 vl2 := by
  intro k
  induction k with
  | zero => intro y y2 vl vl2 _ _ _ _; simp [ChainL, IndC]
  | succ k ih =>
    intro y y2 vl vl2 hs h0 h1 hv
    simp only [ChainL, IndC]
    apply lazy_mid_le D m y y2 hs h0 h1
    intro mm mm2 hm
    have hmm : SufSub (mm.1.map Prod.fst) (mm2.1.map Prod.fst) := by
      rw [hm]; exact (SufEq.refl _).1
    have hkeys : SufSub ((vl ++ mm.1).map Prod.fst) ((vl2 ++ mm2.1).map Prod.fst) := by
      simpa only [List.map_append] using SufSub.append hv hmm
    have hh : hitJ σ y mm vl ≤ hitJ σ y2 mm2 vl2 := by
      unfold hitJ
      rw [← hs]
      by_cases hc : SaltHit TT3 (σ y.s) ((vl ++ mm.1).map Prod.fst)
      · rw [if_pos hc, if_pos (saltHit_of_sub _ _ hkeys hc)]
      · rw [if_neg hc]
        split_ifs <;> norm_num
    have hsuf : ∀ i, AspisRR.Round123.seedSuffix (RoundSalt13.addrS D m σ y mm.2 i) =
        AspisRR.Round123.seedSuffix (RoundSalt13.addrS D m σ y2 mm2.2 i) := by
      intro i
      rw [addrS_suffix, addrS_suffix, hs]
    have hmean : mean (fun s : PartialTree.Samples (RoundSalt13.addrS D m σ y mm.2) emptyT TT3 =>
        IndC D.tag TT3 (midC D m) (RoundSalt13.addrS D m σ) updC (hitJ σ) k
        (updC y mm (logT D.tag (RoundSalt13.addrS D m σ y mm.2) emptyT TT3 s,
          PartialTree.root (RoundSalt13.addrS D m σ y mm.2) emptyT TT3 s))
        (vl ++ mm.1 ++ logT D.tag (RoundSalt13.addrS D m σ y mm.2) emptyT TT3 s)) ≤
      mean (fun s' : PartialTree.Samples (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 =>
        IndC D.tag TT3 (midC D m) (RoundSalt13.addrS D m σ) updC (hitJ σ) k
        (updC y2 mm2 (logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s',
          PartialTree.root (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s'))
        (vl2 ++ mm2.1 ++ logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s')) := by
      refine le_trans ?_ (le_of_eq (mean_equiv
        (trEquiv (RoundSalt13.addrS D m σ y mm.2) (RoundSalt13.addrS D m σ y2 mm2.2) TT3)
        (fun s' : PartialTree.Samples (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 =>
          IndC D.tag TT3 (midC D m) (RoundSalt13.addrS D m σ) updC (hitJ σ) k
          (updC y2 mm2 (logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s',
            PartialTree.root (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s'))
          (vl2 ++ mm2.1 ++ logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 s'))))
      apply FS.mean_mono
      intro s
      show _ ≤ IndC D.tag TT3 (midC D m) (RoundSalt13.addrS D m σ) updC (hitJ σ) k
          (updC y2 mm2 (logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 (trS _ _ TT3 s),
            PartialTree.root (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 (trS _ _ TT3 s)))
          (vl2 ++ mm2.1 ++ logT D.tag (RoundSalt13.addrS D m σ y2 mm2.2) emptyT TT3 (trS _ _ TT3 s))
      have hl := trS_log D.tag _ _ hsuf TT3 s
      have hr := trS_root (RoundSalt13.addrS D m σ y mm.2) (RoundSalt13.addrS D m σ y2 mm2.2) TT3 s
      apply ih
      · simp only [updC]; rw [hs]
      · simp only [updC]
        rw [hr, hs, h0]
      · simp only [updC]
        rw [hr, hs, h1]
      · have := SufSub.append hkeys (sufEq_of_forall2 hl).1
        simpa only [List.map_append, List.append_assoc] using this
    exact add_le_add hh hmean

#print axioms ChainL_suf
#print axioms ChainL_vals
#print axioms ChainL_sub

end AspisRR.RoundSalt14
end
