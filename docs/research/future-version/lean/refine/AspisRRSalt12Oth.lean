import AspisRRSalt12Alias

/-! RR-SALT round 12, item 1: the residual `OthK` of round 11 split into its two causes, and the
per-call `NodeHit` statement for `genR3`.

Round 11's `OthK` (`AspisRRSalt11Node.lean`) is the mass, along the sampled chain of one call, of
the first non-fresh stage whose failure is not a node address of the tree in the cache. By
`not_fresh_decompT` (this round, `AspisRRSalt12Alias.lean`) such a failure is

* (a) a LEAF address of the stage that is already a key of the log before the stage (the log of
  everything before it plus the stage program's reads): the event `LeafIn`, a function of the leaf
  address function of the stage and of that log only (no tree cell enters it);
* (b) an address occurring twice in the stage's own log (`ALe`), whose mass over the independent
  tree cells is at most `Struct + PalT / 2^256` (`alias_stage_mass_free`), `Struct` the indicator
  that the leaf addresses are not injective on the leaves or that one of them is a node address.

`LeafC` and `StructC` are the lazy chains of the indicators (a) and the structure indicator of (b);
`OthK_le`: `OthK k <= LeafC k + StructC k + k * (PalT / 2^256)`. `PalT / 2^256` is the exact
cell-level term of one stage: `524287 * 524286 / 2` pairs of vertex values (every vertex carries a
fresh cell), no premise on the leaf addresses, the tag or the cache.

`R3_call_nodehit`: for one call of `genR3` and every history, tape, cache log, tag, the mass that
some tree stage is non-fresh is at most `nodeTotal q + LeafC + StructC + 24 * PalT / 2^256`
(no `OthK` residual). `R3_call_nodehit_after` is the same averaged over a prefix program.

What remains, stated exactly: `LeafC` and `StructC` are indicators of events of the SALTS and
payloads of the call (a leaf address is `famAddr f pay salt`, the salts are the table answers at
the call's derivation addresses): "the leaf address of the stage is a key already in the cache" and
"two leaf addresses of a stage coincide". Their mass over the experiment is the leaf-cache part of
`TouchLab` and the salt-collision term; it is not bounded in this file. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt12
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

theorem mean_nonneg' {X : Type} [Fintype X] [Nonempty X] (f : X → ℚ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ mean f := by
  have h0 : mean (fun _ : X => (0 : ℚ)) ≤ mean f := by
    apply AspisRR.LazyContext.mean_mono
    exact h
  rwa [mean_const] at h0

theorem lazyMean_nonneg' {X : Type} (p : Program Bytes State X) (t : Table Bytes State)
    (F : View Bytes State X → ℚ) (h : ∀ v, 0 ≤ F v) : 0 ≤ lazyMean p t F := by
  have h0 : lazyMean p t (fun _ => (0 : ℚ)) ≤ lazyMean p t F := by
    apply FS.lazyMean_mono
    exact h
  rwa [FS.lazyMean_const] at h0

/-- Cause (a): the leaf addresses of the stage meet a key of the log before it. -/
def LeafIn (T : Round176.HashTree) (a : Nat → Bytes) (keys : List Bytes) : Prop :=
  ∃ x ∈ keys, ∃ p ∈ T.leaves, x = a p

/-- The chain of the indicator of cause (a). -/
def LeafC (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → List (Bytes × State) → ℚ
  | 0, _, _ => 0
  | k + 1, y, vl => lazyMean (mid y) (Round167.cacheWrites vl emptyT) (fun m =>
      (if LeafIn T (addr y m.2) ((vl ++ m.1).map Prod.fst) then (1 : ℚ) else 0) +
      mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        LeafC τ T mid addr upd k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)))

/-- The chain of the structure indicator of cause (b). -/
def StructC (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → List (Bytes × State) → ℚ
  | 0, _, _ => 0
  | k + 1, y, vl => lazyMean (mid y) (Round167.cacheWrites vl emptyT) (fun m =>
      (if StructOK τ T (addr y m.2) then (0 : ℚ) else 1) +
      mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        StructC τ T mid addr upd k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)))

theorem LeafC_nonneg (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)), 0 ≤ LeafC τ T mid addr upd k y vl := by
  induction k with
  | zero => intro y vl; simp [LeafC]
  | succ k ih =>
    intro y vl
    simp only [LeafC]
    apply lazyMean_nonneg'
    intro m
    have h1 : (0 : ℚ) ≤ (if LeafIn T (addr y m.2) ((vl ++ m.1).map Prod.fst) then (1 : ℚ) else 0) := by
      split <;> norm_num
    have h2 := mean_nonneg' (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        LeafC τ T mid addr upd k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)) (fun s => ih _ _)
    linarith

theorem StructC_nonneg (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)), 0 ≤ StructC τ T mid addr upd k y vl := by
  induction k with
  | zero => intro y vl; simp [StructC]
  | succ k ih =>
    intro y vl
    simp only [StructC]
    apply lazyMean_nonneg'
    intro m
    have h1 : (0 : ℚ) ≤ (if StructOK τ T (addr y m.2) then (0 : ℚ) else 1) := by
      split <;> norm_num
    have h2 := mean_nonneg' (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        StructC τ T mid addr upd k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)) (fun s => ih _ _)
    linarith

theorem PalT_term_nonneg : (0 : ℚ) ≤ PalT / (2 : ℚ)^256 := by unfold PalT; norm_num

/-- `OthK` is at most the two indicator chains plus the exact cell-level alias term of each
stage, for any tree whose stage alias mass obeys `hal`. -/
theorem OthK_le_gen (τ : Fin 256) (T : Round176.HashTree)
    (hal : ∀ a : Nat → Bytes,
      mean (fun s : PartialTree.Samples a emptyT T => if ALe τ a emptyT T s then (1 : ℚ) else 0) ≤
        (if StructOK τ T a then (0 : ℚ) else 1) + PalT / (2 : ℚ)^256)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)),
      OthK τ T mid addr upd k y vl ≤
        LeafC τ T mid addr upd k y vl + StructC τ T mid addr upd k y vl +
          (k : ℚ) * (PalT / (2 : ℚ)^256) := by
  induction k with
  | zero => intro y vl; simp [OthK, LeafC, StructC]
  | succ k ih =>
    intro y vl
    have hP0 : 0 ≤ PalT / (2 : ℚ)^256 := PalT_term_nonneg
    set P : ℚ := PalT / (2 : ℚ)^256 with hP
    -- the right-hand side at one stage program view
    let RH : View Bytes State Z → ℚ := fun m =>
      ((if LeafIn T (addr y m.2) ((vl ++ m.1).map Prod.fst) then (1 : ℚ) else 0) +
        mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
          LeafC τ T mid addr upd k
            (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
            (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s))) +
      (((if StructOK τ T (addr y m.2) then (0 : ℚ) else 1) +
        mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
          StructC τ T mid addr upd k
            (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
            (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s))) + (P + (k : ℚ) * P))
    have hsum : LeafC τ T mid addr upd (k + 1) y vl + StructC τ T mid addr upd (k + 1) y vl +
        ((k + 1 : Nat) : ℚ) * P = lazyMean (mid y) (Round167.cacheWrites vl emptyT) RH := by
      simp only [RH]
      simp only [LeafC, StructC, FS.lazyMean_add, FS.lazyMean_const]
      push_cast
      ring
    rw [hsum]
    simp only [OthK]
    apply FS.lazyMean_mono
    intro m
    set a := addr y m.2 with ha
    set lk : ℚ := if LeafIn T a ((vl ++ m.1).map Prod.fst) then (1 : ℚ) else 0 with hlk
    set sk : ℚ := if StructOK τ T a then (0 : ℚ) else 1 with hsk
    have hlk0 : 0 ≤ lk := by rw [hlk]; split <;> norm_num
    have hsk0 : 0 ≤ sk := by rw [hsk]; split <;> norm_num
    let Lc : PartialTree.Samples a emptyT T → ℚ := fun s =>
      LeafC τ T mid addr upd k
        (upd y m (logT τ a emptyT T s, PartialTree.root a emptyT T s))
        (vl ++ m.1 ++ logT τ a emptyT T s)
    let Sc : PartialTree.Samples a emptyT T → ℚ := fun s =>
      StructC τ T mid addr upd k
        (upd y m (logT τ a emptyT T s, PartialTree.root a emptyT T s))
        (vl ++ m.1 ++ logT τ a emptyT T s)
    have hLc : ∀ s, 0 ≤ Lc s := fun s => LeafC_nonneg τ T mid addr upd k _ _
    have hSc : ∀ s, 0 ≤ Sc s := fun s => StructC_nonneg τ T mid addr upd k _ _
    have hal := hal a
    have hk0 : (0 : ℚ) ≤ (k : ℚ) * P := by positivity
    have pt : ∀ s : PartialTree.Samples a emptyT T,
        (let l := (logT τ a emptyT T s, PartialTree.root a emptyT T s)
         if PartialFresh emptyT (Round167.cacheWrites m.1 (Round167.cacheWrites vl emptyT)) l.1 then
           OthK τ T mid addr upd k (upd y m l) (vl ++ m.1 ++ l.1)
         else if ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ a emptyT T s
           then 0 else 1) ≤
        (Lc s + Sc s + (k : ℚ) * P) + (lk + (if ALe τ a emptyT T s then (1 : ℚ) else 0)) := by
      intro s
      have hA : (0 : ℚ) ≤ (if ALe τ a emptyT T s then (1 : ℚ) else 0) := by split <;> norm_num
      by_cases fr : PartialFresh emptyT (Round167.cacheWrites m.1 (Round167.cacheWrites vl emptyT))
          (logT τ a emptyT T s)
      · simp only [if_pos fr]
        have := ih (upd y m (logT τ a emptyT T s, PartialTree.root a emptyT T s))
          (vl ++ m.1 ++ logT τ a emptyT T s)
        linarith
      · simp only [if_neg fr]
        by_cases nd : ∃ x ∈ (vl ++ m.1).map Prod.fst, x ∈ nodeInputsPT τ a emptyT T s
        · simp only [if_pos nd]
          linarith [hLc s, hSc s]
        · simp only [if_neg nd]
          have hfr : ¬ PartialFresh emptyT (Round167.cacheWrites (vl ++ m.1) emptyT)
              (logT τ a emptyT T s) := by
            rw [Round205.cacheWrites_append]; exact fr
          rcases not_fresh_decompT τ T a (vl ++ m.1) s hfr with h1 | h1 | h1
          · exact absurd h1 nd
          · have : lk = 1 := by rw [hlk]; exact if_pos h1
            rw [this]
            linarith [hLc s, hSc s]
          · have : (if ALe τ a emptyT T s then (1 : ℚ) else 0) = 1 := if_pos h1
            rw [this]
            linarith [hLc s, hSc s]
    calc _ ≤ mean (fun s : PartialTree.Samples a emptyT T =>
          (Lc s + Sc s + (k : ℚ) * P) + (lk + (if ALe τ a emptyT T s then (1 : ℚ) else 0))) :=
          (by apply AspisRR.LazyContext.mean_mono; exact pt)
      _ = mean Lc + mean Sc + (k : ℚ) * P + lk +
          mean (fun s : PartialTree.Samples a emptyT T => if ALe τ a emptyT T s then (1 : ℚ) else 0) := by
          rw [show (fun s : PartialTree.Samples a emptyT T =>
              (Lc s + Sc s + (k : ℚ) * P) + (lk + (if ALe τ a emptyT T s then (1 : ℚ) else 0))) =
            fun s => ((Lc s + Sc s) + ((k : ℚ) * P + lk)) +
              (if ALe τ a emptyT T s then (1 : ℚ) else 0) from by funext s; ring]
          rw [mean_add, mean_add, mean_add, mean_const]
          ring
      _ ≤ _ := by
          have := hal
          simp only [RH]
          linarith


/-- For the perfect tree `TT3` of the real run, at every node tag. -/
theorem OthK_le (τ : Fin 256)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat)
    (y : Y) (vl : List (Bytes × State)) :
    OthK τ TT3 mid addr upd k y vl ≤
      LeafC τ TT3 mid addr upd k y vl + StructC τ TT3 mid addr upd k y vl +
        (k : ℚ) * (PalT / (2 : ℚ)^256) :=
  OthK_le_gen τ TT3 (alias_stage_mass_free τ) mid addr upd k y vl

/-! ### One call of `genR3` -/

theorem calls_k_le (D : R3Data) (tape : RTape) (h : History) :
    ((3 * nAttempts D tape h : Nat) : ℚ) ≤ 24 := by
  have := nAttempts_le D tape h
  have h2 : 3 * nAttempts D tape h ≤ 24 := by omega
  exact_mod_cast h2

/-- `NodeHit` for ONE call of `genR3`, every history, tape, cache log and tag: the mass that some
tree stage of the call is non-fresh is at most the node-address term, the two salt-level indicator
chains (a) and (b), and `24 * PalT / 2^256` (the exact cell-level alias term of the at most 24
stages). No `OthK`. -/
theorem R3_call_nodehit (D : R3Data) (tape : RTape) (h : History)
    (vl : List (Bytes × State)) (q : Nat) (hq : vl.length ≤ q) :
    lazyHT D.tag TT3 emptyT 1 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ (Round167.cacheWrites vl emptyT) (fun _ _ => 0) ≤
      nodeTotal q +
      (LeafC D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
          (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl +
        StructC D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
          (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl +
        24 * (PalT / (2 : ℚ)^256)) := by
  have h1 := R3_call_node D tape h vl q hq
  have h2 := OthK_le D.tag (midC D h.replies.length) (addrC D tape h h.replies.length) updC
    (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl
  have hk := calls_k_le D tape h
  have hP := PalT_term_nonneg
  have h3 : ((3 * nAttempts D tape h : Nat) : ℚ) * (PalT / (2 : ℚ)^256) ≤
      24 * (PalT / (2 : ℚ)^256) := mul_le_mul_of_nonneg_right hk hP
  linarith

/-- The same averaged over a prefix program `Pre` (adversary reads, earlier honest calls, the
sampler of this call) whose view has at most `Qp` entries on every complete oracle. -/
theorem R3_call_nodehit_after {X : Type} (D : R3Data) (tape : RTape)
    (Pre : Program Bytes State X) (hh : View Bytes State X → History)
    (vl0 : List (Bytes × State)) (Qp : Nat)
    (hPre : ∀ H, (eval (complete (Round167.cacheWrites vl0 emptyT) H) Pre).1.length ≤ Qp) :
    lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
      lazyHT D.tag TT3 emptyT 1 (midC D (hh p).replies.length)
        (addrC D tape (hh p) (hh p).replies.length) updC (3 * nAttempts D tape (hh p))
        ⟨0, 0, 0, []⟩ (Round167.cacheWrites p.1 (Round167.cacheWrites vl0 emptyT)) (fun _ _ => 0)) ≤
      nodeTotal (vl0.length + Qp) +
      (lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
          LeafC D.tag TT3 (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
            updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1)) +
        lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
          StructC D.tag TT3 (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
            updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1)) +
        24 * (PalT / (2 : ℚ)^256)) := by
  refine le_trans (R3_call_node_after D tape Pre hh vl0 Qp hPre) ?_
  have hP := PalT_term_nonneg
  have step : lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
        OthK D.tag TT3 (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
          updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1)) ≤
      lazyMean Pre (Round167.cacheWrites vl0 emptyT) (fun p =>
        (LeafC D.tag TT3 (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
            updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1) +
          StructC D.tag TT3 (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
            updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1)) +
          24 * (PalT / (2 : ℚ)^256)) := by
    apply FS.lazyMean_mono
    intro p
    have h2 := OthK_le D.tag (midC D (hh p).replies.length) (addrC D tape (hh p) (hh p).replies.length)
      updC (3 * nAttempts D tape (hh p)) ⟨0, 0, 0, []⟩ (vl0 ++ p.1)
    have h3 : ((3 * nAttempts D tape (hh p) : Nat) : ℚ) * (PalT / (2 : ℚ)^256) ≤
        24 * (PalT / (2 : ℚ)^256) := mul_le_mul_of_nonneg_right (calls_k_le D tape (hh p)) hP
    linarith
  rw [FS.lazyMean_add, FS.lazyMean_const] at step
  rw [FS.lazyMean_add] at step
  linarith

#print axioms R3_call_nodehit
#print axioms R3_call_nodehit_after
#print axioms OthK_le_gen
#print axioms OthK_le
end AspisRR.RoundSalt12
end
