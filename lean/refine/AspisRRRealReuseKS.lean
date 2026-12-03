import AspisRRRealSplitFinal
import AspisRRRealCaseR
import AspisRRRealReuse
import AspisRR77ChainBinding
import AspisRR76PrefixSourceStop

/-! Branch B2 (`ShownReuseFailureC`), LAYERS 2 and 3, at the lane's types
(`Q := Bytes`, `A := State`, `Publication := Input`, verifier `verifyI D`,
extractor `extF D c`).

* Address shapes of the auxiliary provider's programmed points (`RootShape`)
  and three byte-shape separations: a challenge-squeeze address is never a
  node address (`challenge_not_root`) nor a precommit head address
  (`challenge_ne_precommit`); a salted leaf is never a node address
  (`leaf_ne_node`) nor a precommit address (`leaf_ne_precommit`).
* The probability side, proved: if a branch event of the simulated run implies,
  on the lane program `prog d` evaluated at the same oracle, a Case R event
  (`∃ j, EventAt …`), the lane collision event `Coll`, or a hit of a fixed
  per-draw target list (`TargetHit`), then its coin-averaged mass is at most
  `N * C(264,22)/C(262144,22) + kappa N + beta` (`mass_le_lazy3`,
  `cmean_le_lazy3`, `transcript_le`, `head_le`, `root_le`), where `N` bounds
  every run's reads of `prog d` and `beta` bounds the target-hit mass.
* The inclusions themselves are NOT proved. They are named residual
  propositions with their exact statements: `StatementBoundChain` and
  `TranscriptInclusion` (item (a)), `TopNodeOnly` (item (b)), `RootInclusion`
  (item (c)), `HeadUnread` and `HeadInclusion` (item (d)), and
  `TargetHitBound` (a lazy-sampling bound).
* LAYER 3: `B2_reuse` and `rr_delivered_generic_final_reuse`, the final
  theorem for the auxiliary provider with premise `h2` replaced by the
  classification, the three inclusions, the selector validity, the read count
  and the target-hit bound, all on the KS lane campaign of the coupled program
  (the program the guard already covers).

Record: docs/research/future-version/refine/RR-REAL-REUSE-RECORD.md.
No existing file is edited. Not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealReuseKS
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC caseR_union kernelC_nonneg)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State bytes bytes_length)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean mean_congr)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.BinCombinedMerkleCollision (Coll kappa)

/-! ## 1. Address shapes of the auxiliary provider's programmed points -/
section Shapes

/-- Root kind for the auxiliary provider: a node address (the provider programs
only the three root-closing TOP nodes among node addresses). -/
def RootShape (q : Bytes) : Prop := ∃ l r : State, q = AspisRR.Fixed.nodeAddress l r

/-- Head kind: the precommit frame, or the attempt-binding frame (whose byte
grammar is the privacy lane's and is a parameter here). -/
def HeadShape (ab : Bytes → Prop) (q : Bytes) : Prop :=
  (∃ (x : AspisRR.Public) (v : Fin 256) (dg n : State), q = AspisRR.Fixed.precommitAddress x v dg n) ∨ ab q

/-- The intended classification for the auxiliary provider: transcript kind is
the transcript-frame grammar `isT` (a parameter), head kind `HeadShape ab`,
root kind `RootShape`. -/
def clsL (isT ab : Bytes → Prop) : Classification Bytes
  | .transcript => isT
  | .head => HeadShape ab
  | .root => RootShape

theorem challenge_not_root (s : State) : ¬ RootShape (AspisRR.Fixed.challengeInput s) := by
  rintro ⟨l, r, h⟩
  have e := congrArg List.length h
  simp only [AspisRR.Fixed.challengeInput, AspisRR.Fixed.nodeAddress, List.length_append, bytes_length,
    List.length_singleton] at e
  omega

theorem challenge_ne_precommit (s : State) (x : AspisRR.Public) (v : Fin 256) (dg n : State) :
    AspisRR.Fixed.challengeInput s ≠ AspisRR.Fixed.precommitAddress x v dg n := by
  intro h
  have e := congrArg List.length h
  simp only [AspisRR.Fixed.challengeInput, AspisRR.Fixed.precommitAddress, List.length_append, bytes_length,
    List.length_singleton, AspisRR.Fixed.contextBytes_length, List.length_cons, List.length_nil] at e
  omega

theorem leaf_ne_node (tag : Fin 256) (payload : Bytes) (salt l r : State) :
    AspisRR.Fixed.saltedLeafAddress tag payload salt ≠ AspisRR.Fixed.nodeAddress l r := by
  intro h
  rw [AspisRR.RealNativeDead.saltedLeaf_shape, AspisRR.RealNativeDead.nodeAddress_shape] at h
  have e := congrArg List.head? h
  simp at e

theorem leaf_ne_precommit (tag : Fin 256) (payload : Bytes) (salt : State) (x : AspisRR.Public) (v : Fin 256)
    (dg n : State) :
    AspisRR.Fixed.saltedLeafAddress tag payload salt ≠ AspisRR.Fixed.precommitAddress x v dg n := by
  intro h
  rw [AspisRR.RealNativeDead.saltedLeaf_shape] at h
  have e := congrArg List.head? h
  simp [AspisRR.Fixed.precommitAddress] at e

/-- A salted leaf is classified by `clsL` only through the transcript grammar or
the attempt-binding grammar (never as a root or a precommit head). -/
theorem leaf_classified (isT ab : Bytes → Prop) (tag : Fin 256) (payload : Bytes) (salt : State)
    (h : Classified (clsL isT ab) (AspisRR.Fixed.saltedLeafAddress tag payload salt)) :
    isT (AspisRR.Fixed.saltedLeafAddress tag payload salt) ∨ ab (AspisRR.Fixed.saltedLeafAddress tag payload salt) := by
  obtain ⟨κ, hκ⟩ := h
  cases κ with
  | transcript => exact Or.inl hκ
  | head =>
    rcases hκ with ⟨x, v, dg, n, e⟩ | hab
    · exact absurd e (leaf_ne_precommit tag payload salt x v dg n)
    · exact Or.inr hab
  | root =>
    obtain ⟨l, r, e⟩ := hκ
    exact absurd e (leaf_ne_node tag payload salt l r)

/-- Part of (a), from the lane: the transcript start frame binds the statement.
Two start frames with different public bytes are different addresses
(`Round77.start_public`), whatever roots they carry. -/
theorem start_binds (x y : AspisRR.Public) (a b : State) (hne : x.pubBytes ≠ y.pubBytes) :
    AspisRR.Fixed.semanticStartAddress x a ≠ AspisRR.Fixed.semanticStartAddress y b :=
  fun e => hne (AspisRR.Round77.start_public x y a b e)

/-- Part of (a), from the lane: a challenge-squeeze address is never a start frame
(`Round76.start_ne_challenge`). -/
theorem challenge_not_start (x : AspisRR.Public) (c1 t : State) :
    AspisRR.Fixed.challengeInput t ≠ AspisRR.Fixed.semanticStartAddress x c1 :=
  fun e => AspisRR.Round76.start_ne_challenge x c1 t e.symm

end Shapes

/-! ## 2. From a lazy event inclusion to a coin-averaged law bound -/
section Lazy

/-- Some read of the view returned a value in the fixed list `T`. -/
def TargetHit {O : Type} (T : List State) (v : LView Bytes State O) : Prop := ∃ av ∈ v.1, av.2 ∈ T

theorem firstReads_le_len (t : AspisV8PairedCommitment.Table Bytes State) (tr : List (Bytes × State)) :
    FS.firstReads t tr ≤ tr.length := by
  induction tr generalizing t with
  | nil => simp [FS.firstReads]
  | cons q rest ih =>
    rcases q with ⟨i, a⟩
    have h := ih (AspisV8PairedCommitment.put t i a)
    simp only [FS.firstReads, List.length_cons]
    split <;> omega

theorem lazyMean_zero {O : Type} (p : LProgram Bytes State O) :
    ∀ t, lazyMean p t (fun _ => (0:ℚ)) = 0 := by
  induction p with
  | done o => intro t; rfl
  | ask i next ih =>
    intro t
    cases ht : t i with
    | some a => simp only [lazyMean, ht]; exact ih a t
    | none =>
      simp only [lazyMean, ht]
      rw [mean_congr (fun a => ih a _)]
      unfold mean
      simp

theorem lazy_false {O : Type} (p : LProgram Bytes State O) :
    lazyMean p (fun _ => none) (fun _ => indicator False) ≤ 0 := by
  have e : (fun _ : LView Bytes State O => indicator False) = (fun _ => (0:ℚ)) :=
    funext fun _ => by unfold indicator; simp
  rw [e, lazyMean_zero]

/-- THE TRANSFER. A law event that, at every support draw and every oracle `H`,
implies one of three events of the lane program `prog d` at `H`, has mass at most
the sum of their lazy bounds, given `OracleResample` and lazy realisation of each
`prog d`. -/
theorem mass_le_lazy3 {Secrets Seed O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (olaw : HonestCall.Law (Bytes → State)) (hI : OracleResample law olaw)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (ev : Draw Secrets Bytes State Seed → Prop)
    (E1 E2 E3 : Draw Secrets Bytes State Seed → LView Bytes State O → Prop) (B1 B2 B3 : ℚ)
    (hincl : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ev { d with oracle := H } →
      E1 d (eval H (prog d)) ∨ E2 d (eval H (prog d)) ∨ E3 d (eval H (prog d)))
    (h1 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E1 d v)) ≤ B1)
    (h2 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E2 d v)) ≤ B2)
    (h3 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E3 d v)) ≤ B3) :
    law.mass ev ≤ B1 + B2 + B3 := by
  rw [hI ev]
  have key : ∀ z ∈ law.weights, olaw.mass (fun H => ev { z.1 with oracle := H }) ≤ B1 + B2 + B3 := by
    intro z hz
    have hm : z.1 ∈ law.weights.map Prod.fst := List.mem_map.2 ⟨z, hz, rfl⟩
    have a0 := mass_mono olaw (fun H => ev { z.1 with oracle := H })
      (fun H => E1 z.1 (eval H (prog z.1)) ∨ E2 z.1 (eval H (prog z.1)) ∨ E3 z.1 (eval H (prog z.1)))
      (fun H h => hincl z.1 hm H h)
    have a1 := mass_or_le olaw (fun H => E1 z.1 (eval H (prog z.1)))
      (fun H => E2 z.1 (eval H (prog z.1)) ∨ E3 z.1 (eval H (prog z.1)))
    have a2 := mass_or_le olaw (fun H => E2 z.1 (eval H (prog z.1))) (fun H => E3 z.1 (eval H (prog z.1)))
    have e1 := hG z.1 hm (E1 z.1)
    have e2 := hG z.1 hm (E2 z.1)
    have e3 := hG z.1 hm (E3 z.1)
    have b1 := h1 z.1 hm
    have b2 := h2 z.1 hm
    have b3 := h3 z.1 hm
    linarith
  calc _ ≤ (law.weights.map Prod.snd).sum * (B1 + B2 + B3) :=
        wsum_le (B1 + B2 + B3) law.weights (fun d => olaw.mass (fun H => ev { d with oracle := H }))
          law.nonnegative key
    _ = B1 + B2 + B3 := by rw [law.normalized, one_mul]

/-- The same, averaged over the extractor coins (the event may depend on them;
the lane program and the bounds do not). -/
theorem cmean_le_lazy3 {Secrets Seed O : Type} (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (olaw : HonestCall.Law (Bytes → State)) (hI : OracleResample law olaw)
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (ev : Coins → Draw Secrets Bytes State Seed → Prop)
    (E1 E2 E3 : Draw Secrets Bytes State Seed → LView Bytes State O → Prop) (B1 B2 B3 : ℚ)
    (hincl : ∀ c, ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, ev c { d with oracle := H } →
      E1 d (eval H (prog d)) ∨ E2 d (eval H (prog d)) ∨ E3 d (eval H (prog d)))
    (h1 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E1 d v)) ≤ B1)
    (h2 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E2 d v)) ≤ B2)
    (h3 : ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (E3 d v)) ≤ B3) :
    cmean (fun c => law.mass (ev c)) ≤ B1 + B2 + B3 := by
  calc cmean (fun c => law.mass (ev c)) ≤ cmean (fun _ : Coins => B1 + B2 + B3) :=
        cmean_mono (fun c => mass_le_lazy3 law olaw hI prog hG (ev c) E1 E2 E3 B1 B2 B3 (hincl c) h1 h2 h3)
    _ = B1 + B2 + B3 := cmean_const _

/-- Lazy bound of the lane collision event for a program with at most `N` reads. -/
theorem coll_lazy {O : Type} (iv : State) (N : Nat) (p : LProgram Bytes State O)
    (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none) (fun v => indicator (Coll iv N v)) ≤ kappa N :=
  AspisR1.BinCombinedMerkleCollision.mass iv N p (fun H => le_trans (firstReads_le_len _ _) (count H))

/-- Lazy bound of the Case R event (`caseR_union` at cap 264). -/
theorem caseR_lazy {O : Type} (sel : List (Bytes × State) → Bytes → Option Req) (iv : State) (N : Nat)
    (valid : ∀ log a g, sel log a = some g → ValidReq 264 log g)
    (p : LProgram Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none) (fun v => indicator (∃ j, EventAt sel iv N [] j v)) ≤ (N:ℚ) * kernelC 264 := by
  have hk := caseR_union sel iv N 264 N valid p count
  have e : (fun v : LView Bytes State O => indicator (∃ j, EventAt sel iv N [] j v)) =
      (fun r => @ite ℚ (∃ j, EventAt sel iv N [] j r) (Classical.propDecidable _) 1 0) := by
    funext v
    unfold indicator
    split_ifs <;> rfl
  exact le_trans (le_of_eq (congrArg (lazyMean p (fun _ => none)) e)) hk

end Lazy

/-! ## 2b. Target hits under lazy sampling (discharges `TargetHitBound`) -/
section TargetHitLemma
variable {I A O : Type} [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

/-- An oracle agrees with every cached answer of a table. -/
def TblConsistent (t : AspisV8PairedCommitment.Table I A) (H : I → A) : Prop := ∀ j a, t j = some a → H j = a

theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

theorem lazyMean_le_one (p : LProgram I A O) :
    ∀ (t : AspisV8PairedCommitment.Table I A) (f : LView I A O → ℚ), (∀ v, f v ≤ 1) → lazyMean p t f ≤ 1 := by
  induction p with
  | done o => intro t f h; exact h _
  | ask i next ih =>
    intro t f h
    cases ht : t i with
    | some a => simp only [lazyMean, ht]; exact ih a t _ (fun r => h _)
    | none =>
      simp only [lazyMean, ht]
      have hc : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
      unfold mean
      rw [div_le_one hc]
      refine le_trans (Finset.sum_le_sum fun a _ => ih a _ _ (fun r => h _)) ?_
      simp

theorem mean_mem_le (T : List A) (c : ℚ) (hc : 0 ≤ c) (g : A → ℚ) (hg : ∀ a, g a ≤ if a ∈ T then 1 else c) :
    mean g ≤ (T.length : ℚ) / Fintype.card A + c := by
  have hpos : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ a : A, g a ≤ ∑ a : A, ((if a ∈ T then (1:ℚ) else 0) + c) :=
    Finset.sum_le_sum fun a _ => by
      have := hg a
      split_ifs at this ⊢ <;> linarith
  have h2 : ∑ a : A, ((if a ∈ T then (1:ℚ) else 0) + c) =
      ((Finset.univ.filter (fun a => a ∈ T)).card : ℚ) + (Fintype.card A : ℚ) * c := by
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    simp
  have h3 : (Finset.univ.filter (fun a => a ∈ T)).card ≤ T.length :=
    le_trans (Finset.card_le_card (fun a ha => List.mem_toFinset.2 (Finset.mem_filter.1 ha).2))
      (List.toFinset_card_le T)
  have h3' : ((Finset.univ.filter (fun a => a ∈ T)).card : ℚ) ≤ T.length := by exact_mod_cast h3
  have hK : (Fintype.card A : ℚ) ≠ 0 := hpos.ne'
  unfold mean
  rw [div_le_iff₀ hpos]
  have e : ((T.length : ℚ) / Fintype.card A + c) * Fintype.card A = T.length + (Fintype.card A : ℚ) * c := by
    rw [add_mul, div_mul_cancel₀ _ hK]
    ring
  rw [e]
  linarith

/-- THE TARGET-HIT LEMMA. A program with at most `N` reads on every oracle
consistent with the table, started from a table with no cached value in `T`,
returns some value in `T` with lazy probability at most `N·|T|/|A|`. -/
theorem targetHit_lazy (T : List A) (p : LProgram I A O) :
    ∀ (N : Nat) (t : AspisV8PairedCommitment.Table I A) (f : LView I A O → ℚ),
      (∀ H : I → A, TblConsistent t H → (eval H p).1.length ≤ N) →
      (∀ j a, t j = some a → a ∉ T) →
      (∀ v, f v ≤ indicator (∃ av ∈ v.1, av.2 ∈ T)) →
      lazyMean p t f ≤ (N:ℚ) * T.length / Fintype.card A := by
  have hpos : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  induction p with
  | done o =>
    intro N t f _ _ hf
    have h0 : indicator (∃ av ∈ ([] : List (I × A)), av.2 ∈ T) = 0 := by unfold indicator; simp
    have h1 : f ([], o) ≤ indicator (∃ av ∈ ([] : List (I × A)), av.2 ∈ T) := hf ([], o)
    have h2 : (0:ℚ) ≤ (N:ℚ) * T.length / Fintype.card A := by positivity
    show f ([], o) ≤ _
    linarith
  | ask i next ih =>
    intro N t f hc hT hf
    have hN : 1 ≤ N := by
      have := hc (fun j => (t j).getD (Classical.arbitrary A)) (fun j a h => by simp [h])
      simp only [eval, List.length_cons] at this
      omega
    have step : ∀ a (H : I → A), TblConsistent t H → H i = a → (eval H (next a)).1.length ≤ N - 1 := by
      intro a H hH hi
      have := hc H hH
      simp only [eval, List.length_cons, hi] at this
      omega
    have hobs : ∀ a, a ∉ T → ∀ v : LView I A O,
        f ((i, a) :: v.1, v.2) ≤ indicator (∃ av ∈ v.1, av.2 ∈ T) := by
      intro a haT v
      have e : (∃ av ∈ (i, a) :: v.1, av.2 ∈ T) ↔ (∃ av ∈ v.1, av.2 ∈ T) := by
        constructor
        · rintro ⟨av, hav, h⟩
          rcases List.mem_cons.1 hav with rfl | hav
          · exact absurd h haT
          · exact ⟨av, hav, h⟩
        · rintro ⟨av, hav, h⟩
          exact ⟨av, List.mem_cons.2 (Or.inr hav), h⟩
      have h' : f ((i, a) :: v.1, v.2) ≤ indicator (∃ av ∈ (i, a) :: v.1, av.2 ∈ T) := hf _
      rw [e] at h'
      exact h'
    have hle : ((N - 1 : Nat) : ℚ) * T.length / Fintype.card A ≤ (N:ℚ) * T.length / Fintype.card A := by
      have hle0 : ((N - 1 : Nat) : ℚ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      apply div_le_div_of_nonneg_right _ hpos.le
      exact mul_le_mul_of_nonneg_right hle0 (Nat.cast_nonneg _)
    cases ht : t i with
    | some a =>
      have haT : a ∉ T := hT i a ht
      simp only [lazyMean, ht]
      exact le_trans (ih a (N - 1) t (fun r => f ((i, a) :: r.1, r.2))
        (fun H hH => step a H hH (hH i a ht)) hT (hobs a haT)) hle
    | none =>
      simp only [lazyMean, ht]
      obtain ⟨c, hcdef⟩ : ∃ c : ℚ, c = ((N - 1 : Nat) : ℚ) * T.length / Fintype.card A := ⟨_, rfl⟩
      have hb : ∀ a, lazyMean (next a) (AspisV8PairedCommitment.put t i a) (fun r => f ((i, a) :: r.1, r.2)) ≤
          if a ∈ T then 1 else c := by
        intro a
        split_ifs with haT
        · exact lazyMean_le_one (next a) _ _ (fun r => le_trans (hf _) (indicator_le_one _))
        · rw [hcdef]
          refine ih a (N - 1) _ _ ?_ ?_ (hobs a haT)
          · intro H hH
            have hHi : H i = a := hH i a (by simp [AspisV8PairedCommitment.put])
            have hHt : TblConsistent t H := by
              intro j b hj
              by_cases hji : j = i
              · rw [hji, ht] at hj
                cases hj
              · exact hH j b (by simp only [AspisV8PairedCommitment.put, if_neg hji]; exact hj)
            exact step a H hHt hHi
          · intro j b hj
            by_cases hji : j = i
            · rw [hji] at hj
              simp only [AspisV8PairedCommitment.put, if_true, Option.some.injEq] at hj
              rw [← hj]
              exact haT
            · simp only [AspisV8PairedCommitment.put, if_neg hji] at hj
              exact hT j b hj
      have hc0 : 0 ≤ c := by rw [hcdef]; positivity
      calc mean _ ≤ (T.length : ℚ) / Fintype.card A + c := mean_mem_le T c hc0 _ hb
        _ = (N:ℚ) * T.length / Fintype.card A := by
          rw [hcdef, Nat.cast_sub hN, Nat.cast_one]
          ring

end TargetHitLemma

/-! ## 3. The residual inclusions (named, NOT proved) and the branch bounds -/
section Residuals
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (cls : Classification Bytes)

/-- (a), verifier level. Two verifications, on ONE oracle `G` (any function, so
also a programmed oracle), of inputs with different public bytes never read a
common transcript-kind address unless the lane collision event holds on their
joint read log. -/
def StatementBoundChain (isT : Bytes → Prop) (iv : State) (Q : Nat) : Prop :=
  ∀ (G : Bytes → State) (i i' : Input), i.statement.pubBytes ≠ i'.statement.pubBytes →
    ∀ q, isT q → q ∈ (eval G (AspisR33.HitMass.verifier D dsep i)).1.map Prod.fst →
      q ∈ (eval G (AspisR33.HitMass.verifier D dsep i')).1.map Prod.fst →
      Coll iv Q (((eval G (AspisR33.HitMass.verifier D dsep i)).1 ++
        (eval G (AspisR33.HitMass.verifier D dsep i')).1, ()) : LView Bytes State Unit)

/-- (a), run level: the transcript branch implies, on the lane program at the
same oracle, the collision event or a hit of the draw's target list `tgt d`
(intended: the programmed transcript answers and root values of the draw's
simulated calls, fixed by its simulator coins). -/
def TranscriptInclusion {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extF D c) cls .transcript (simJournal RPL E ctx C { d with oracle := H }) →
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))

/-- (b) `top_node_only`: if the failing submission's verifier read a delivered
call `k`'s root-kind patch, then on the lane program the submission's challenge
chain is logged and its 22 scanner positions lie in call `k`'s inventory
`invOf d k`, or the collision event or a target hit occurs. -/
def TopNodeOnly {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (invOf : Draw Secrets Bytes State Seed → Nat → Finset (Fin (2^18))) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins) (pos j : Nat) (pub : Input) (q : Bytes) (k : Nat),
    FailAtC RPL V RelS (extF D c) (simJournal RPL E ctx C { d with oracle := H }) pos j pub →
    Aux.patchedRead (.verifier j) q k ∈ auxOf (simJournal RPL E ctx C { d with oracle := H }) →
    ShownBy RPL (simJournal RPL E ctx C { d with oracle := H }) k q → cls .root q →
      (∃ absorb states blocks, AspisRR.Round116.CachedScanner.ChainReceipt absorb states blocks (eval H (prog d)) ∧
          AspisRR.Round102.RawScannerInside (invOf d k) blocks) ∨
        Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))

/-- The inventory cap that (b) needs for the kernel: 22 opened leaves per tree,
3 trees, pulled back (`inventory_le_264`). -/
def InventoryCap (invOf : Draw Secrets Bytes State Seed → Nat → Finset (Fin (2^18))) : Prop :=
  ∀ d k, (invOf d k).card ≤ 264

/-- (c) the inclusion `caseR_union` needs: the root branch implies, on the lane
program at the same oracle, a Case R event of the selector, or the collision
event, or a target hit. -/
def RootInclusion {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extF D c) cls .root (simJournal RPL E ctx C { d with oracle := H }) →
      (∃ j, EventAt (sel d) iv Q [] j (eval H (prog d))) ∨ Coll iv Q (eval H (prog d)) ∨
        TargetHit (tgt d) (eval H (prog d))

/-- (d), syntactic form: the model verifier never asks a head-kind address,
whatever the answers. -/
def HeadUnread : Prop := ∀ i : Input, AllAsk (fun q => ¬ cls .head q) (verifyI D i)

/-- (d), run form: the head branch implies the collision event or a target hit
(intended targets: the 32-byte prefixes a state-led transcript frame would need
to alias a head frame, plus the draw's programmed values). -/
def HeadInclusion {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extF D c) cls .head (simJournal RPL E ctx C { d with oracle := H }) →
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))

/-- The lazy target-hit bound (intended value `N * |tgt d| / 2^256`). -/
def TargetHitBound {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, lazyMean (prog d) (fun _ => none) (fun v => indicator (TargetHit (tgt d) v)) ≤ beta

variable (olaw : HonestCall.Law (Bytes → State))

theorem transcript_le {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hTgt : TargetHitBound law prog tgt beta)
    (hincl : TranscriptInclusion RPL E V ctx D law C cls prog iv N tgt) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extF D c) cls .transcript (simJournal RPL E ctx C d))) ≤ 0 + kappa N + beta :=
  cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ v => Coll iv N v) (fun d v => TargetHit (tgt d) v)
    0 (kappa N) beta (fun c d hd H h => Or.inr (hincl d hd H c h))
    (fun d _ => lazy_false (prog d)) (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt

theorem head_le {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hTgt : TargetHitBound law prog tgt beta)
    (hincl : HeadInclusion RPL E V ctx D law C cls prog iv N tgt) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extF D c) cls .head (simJournal RPL E ctx C d))) ≤ 0 + kappa N + beta :=
  cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ v => Coll iv N v) (fun d v => TargetHit (tgt d) v)
    0 (kappa N) beta (fun c d hd H h => Or.inr (hincl d hd H c h))
    (fun d _ => lazy_false (prog d)) (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt

theorem root_le {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law prog tgt beta)
    (hincl : RootInclusion RPL E V ctx D law C cls prog sel iv N tgt) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extF D c) cls .root (simJournal RPL E ctx C d))) ≤
        (N:ℚ) * kernelC 264 + kappa N + beta :=
  cmean_le_lazy3 law olaw hI prog hG _ (fun d v => ∃ j, EventAt (sel d) iv N [] j v) (fun _ v => Coll iv N v)
    (fun d v => TargetHit (tgt d) v) _ (kappa N) beta (fun c d hd H h => hincl d hd H c h)
    (fun d hd => caseR_lazy (sel d) iv N (hvalid d) (prog d) (hcount d hd))
    (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt

/-- Grafting verdict, formal part: under the classification premise for `clsL`,
no read of the programmed simulated run is answered from a patch at a salted-leaf
address outside the transcript and attempt-binding grammars. A verifier reading a
grafted delivered leaf therefore meets no patch there. -/
theorem no_patch_at_leaf (isT ab : Bytes → Prop) (hP : ProviderClassified (clsL isT ab) RPL)
    (tag : Fin 256) (payload : Bytes) (salt : State)
    (hT : ¬ isT (AspisRR.Fixed.saltedLeafAddress tag payload salt))
    (hA : ¬ ab (AspisRR.Fixed.saltedLeafAddress tag payload salt)) (d : Draw Secrets Bytes State Seed) (o : Origin) (k : Nat) :
    Aux.patchedRead o (AspisRR.Fixed.saltedLeafAddress tag payload salt) k ∉ auxOf (simJournal RPL E ctx C d) := by
  intro h
  rcases leaf_classified isT ab tag payload salt (patched_classified RPL E ctx (clsL isT ab) hP C d o _ k h) with h1 | h1
  · exact hT h1
  · exact hA h1

/-- (d) syntactic form gives the head branch mass 0. -/
theorem head_zero_of_unread (hver : E.verify = verifyI D) (hP : ProviderClassified cls RPL)
    (hU : HeadUnread D cls) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extF D c) cls .head (simJournal RPL E ctx C d))) ≤ 0 :=
  head_cmean_zero RPL E V ctx RelS cls hP (fun pub => by rw [hver]; exact hU pub) (extF D) law C

/-- LAYER 3, B2: the three branch bounds added. -/
theorem B2_reuse {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hP : ProviderClassified cls RPL)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law prog tgt beta)
    (hTr : TranscriptInclusion RPL E V ctx D law C cls prog iv N tgt)
    (hHd : HeadInclusion RPL E V ctx D law C cls prog iv N tgt)
    (hRt : RootInclusion RPL E V ctx D law C cls prog sel iv N tgt) :
    mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d))) ≤
        (N:ℚ) * kernelC 264 + 3 * kappa N + 3 * beta := by
  have ht := transcript_le RPL E V ctx D law C cls olaw prog iv N tgt beta hI hG hcount hTgt hTr
  have hh := head_le RPL E V ctx D law C cls olaw prog iv N tgt beta hI hG hcount hTgt hHd
  have hr := root_le RPL E V ctx D law C cls olaw prog sel iv N tgt beta hI hG hcount hvalid hTgt hRt
  have h := B2_of_branches RPL E V ctx RelS cls hP (extF D) law C _ _ _ ht hh hr
  rw [← cmean_eq_mean]
  linarith

/-- `TargetHitBound` is DISCHARGED by `targetHit_lazy`: with at most `N` reads per
run and at most `M` targets per draw, `beta = N·M/|State|` (= N·M/2^256). -/
theorem targetHitBound_of {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (tgt : Draw Secrets Bytes State Seed → List State) (N M : Nat)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hM : ∀ d, (tgt d).length ≤ M) :
    TargetHitBound law prog tgt ((N:ℚ) * M / Fintype.card State) := by
  intro d hd
  have hpos : (0:ℚ) < Fintype.card State := by exact_mod_cast Fintype.card_pos
  have h := targetHit_lazy (tgt d) (prog d) N (fun _ => none) (fun v => indicator (TargetHit (tgt d) v))
    (fun H _ => hcount d hd H) (fun j a h => by cases h) (fun v => le_refl _)
  refine le_trans h ?_
  apply div_le_div_of_nonneg_right _ hpos.le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM d) (Nat.cast_nonneg _)

/-- B2 with the target-hit bound discharged. -/
theorem B2_reuse_tgt {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (N M : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (hP : ProviderClassified cls RPL)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hM : ∀ d, (tgt d).length ≤ M)
    (hTr : TranscriptInclusion RPL E V ctx D law C cls prog iv N tgt)
    (hHd : HeadInclusion RPL E V ctx D law C cls prog iv N tgt)
    (hRt : RootInclusion RPL E V ctx D law C cls prog sel iv N tgt) :
    mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d))) ≤
        (N:ℚ) * kernelC 264 + 3 * kappa N + 3 * ((N:ℚ) * M / Fintype.card State) :=
  B2_reuse RPL E V ctx D law C cls olaw prog sel iv N tgt _ hP hI hG hcount hvalid
    (targetHitBound_of law prog tgt N M hcount hM) hTr hHd hRt

end Residuals

/-! ## 4. LAYER 3: the final theorem with `h2` replaced -/

/-- `rr_delivered_generic_final_split` with premise `h2` replaced. The branch
events are read on the KS lane campaign of the coupled program,
`camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []`, the program
whose lazy realisation the guard `hGp` states (it implies the old `hG`). The
new premises: the classification `hCls`, the read count `hcount` of that
program, the selector validity `hvalid`, the target-hit bound `hTgt`, and the
three inclusions `hTr` (a), `hHd` (d), `hRt` (c). -/
theorem rr_delivered_generic_final_reuse
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (jlaw : Nat → HonestCall.Law (CallDraw Bytes State Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 delta eps : ℚ) (Qh S I k n N : Nat)
    (cls : Classification Bytes) (pad : Draw Secrets Bytes State Seed → Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Nr : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hver : E.verify = verifyI D)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (hT : VisibleTransportFor RP E ctx law C eps0)
    (hd : 0 ≤ delta) (hS : SimSwapClose RP RPL jlaw delta) (hR : SwapResample law jlaw) (hCn : CallsBelow n C)
    (hA : SimDeliveredAlignedFor RPL E V ctx law C)
    (hI : OracleResample law olaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    (hCls : ProviderClassified cls RPL)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])).1.length ≤ Nr)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
      tgt beta)
    (hTr : TranscriptInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) iv Nr tgt)
    (hHd : HeadInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) iv Nr tgt)
    (hRt : RootInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) sel iv Nr tgt)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k + ((Nr:ℚ) * kernelC 264 + 3 * kappa Nr + 3 * beta) +
        n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have h2 := B2_reuse RPL E V ctx D law C cls olaw
    (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
    sel iv Nr tgt beta hCls hI hGp hcount hvalid hTgt hTr hHd hRt
  exact AspisRR.RealSplitFinal.rr_delivered_generic_final_split RP RPL E V ctx D x0 law olaw slaw jlaw C
    eps0 delta _ eps Qh S I k n N hver hstmt hT hd hS hR hCn hA hI (fun d hd => ⟨pad d, hGp d hd⟩) hb hLive h2
    heps hC hPF hn

end AspisRR.RealReuseKS

#print axioms AspisRR.RealReuseKS.challenge_not_root
#print axioms AspisRR.RealReuseKS.challenge_ne_precommit
#print axioms AspisRR.RealReuseKS.leaf_ne_node
#print axioms AspisRR.RealReuseKS.leaf_ne_precommit
#print axioms AspisRR.RealReuseKS.lazyMean_zero
#print axioms AspisRR.RealReuseKS.mass_le_lazy3
#print axioms AspisRR.RealReuseKS.cmean_le_lazy3
#print axioms AspisRR.RealReuseKS.coll_lazy
#print axioms AspisRR.RealReuseKS.caseR_lazy
#print axioms AspisRR.RealReuseKS.transcript_le
#print axioms AspisRR.RealReuseKS.head_le
#print axioms AspisRR.RealReuseKS.root_le
#print axioms AspisRR.RealReuseKS.head_zero_of_unread
#print axioms AspisRR.RealReuseKS.B2_reuse
#print axioms AspisRR.RealReuseKS.rr_delivered_generic_final_reuse
#print axioms AspisRR.RealReuseKS.indicator_le_one
#print axioms AspisRR.RealReuseKS.lazyMean_le_one
#print axioms AspisRR.RealReuseKS.mean_mem_le
#print axioms AspisRR.RealReuseKS.targetHit_lazy
#print axioms AspisRR.RealReuseKS.targetHitBound_of
#print axioms AspisRR.RealReuseKS.B2_reuse_tgt
#print axioms AspisRR.RealReuseKS.leaf_classified
#print axioms AspisRR.RealReuseKS.no_patch_at_leaf
#print axioms AspisRR.RealReuseKS.start_binds
#print axioms AspisRR.RealReuseKS.challenge_not_start
#check @AspisRR.RealReuseKS.targetHit_lazy
#check @AspisRR.RealReuse.ProviderClassified
#check @AspisRR.RealReuse.patched_facts
#check @AspisRR.RealReuse.shownReuse_split
#check @AspisRR.RealReuse.shownReuse_cmean
#check @AspisRR.RealReuse.B2_of_branches
#check @AspisRR.RealReuse.head_unshown
#check @AspisRR.RealReuse.head_unread
#check @AspisRR.RealReuseKS.mass_le_lazy3
#check @AspisRR.RealReuseKS.transcript_le
#check @AspisRR.RealReuseKS.head_le
#check @AspisRR.RealReuseKS.root_le
#check @AspisRR.RealReuseKS.head_zero_of_unread
#check @AspisRR.RealReuseKS.targetHitBound_of
#check @AspisRR.RealReuseKS.B2_reuse_tgt
#check @AspisRR.RealReuseKS.no_patch_at_leaf
#check @AspisRR.RealReuseKS.challenge_not_root
#check @AspisRR.RealReuseKS.challenge_ne_precommit
#check @AspisRR.RealReuseKS.B2_reuse
#check @AspisRR.RealReuseKS.rr_delivered_generic_final_reuse
#print AspisRR.RealReuseKS.StatementBoundChain
#print AspisRR.RealReuseKS.TranscriptInclusion
#print AspisRR.RealReuseKS.TopNodeOnly
#print AspisRR.RealReuseKS.InventoryCap
#print AspisRR.RealReuseKS.RootInclusion
#print AspisRR.RealReuseKS.HeadUnread
#print AspisRR.RealReuseKS.HeadInclusion
#print AspisRR.RealReuseKS.TargetHitBound
#print AspisRR.RealReuseKS.TargetHit
#print AspisRR.RealReuseKS.clsL
#print AspisRR.RealReuseKS.HeadShape
#print AspisRR.RealReuseKS.RootShape
end
