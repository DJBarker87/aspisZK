import AspisRRSalt12Oth

/-! RR-SALT round 12, item 1 (the residual restated at the salts).

`LeafC` and `StructC` (`AspisRRSalt12Oth.lean`) are chains of indicators of the leaf address function
`addrC D tape h m y c` of a stage. A leaf address of the real run is `famAddr f pay σ u =
[0x10, tag f] ++ pay u ++ bytes (σ u)` with `σ = salt3 D tape h m k f`, the table answers at the
call's own derivation addresses. Its last 32 bytes are the salt (`famAddr_suffix`). Hence:

* `leafIn_saltHit`: a leaf address of a stage that is a key of the log before it forces some salt of
  the stage to be the 32-byte suffix of a key of that log (`SaltHit`);
* `structOK_of_inj`: for a node tag `τ ≠ 0x10` the leaf addresses of a stage are injective on the
  leaves and none is a node address as soon as the salts `σ` of the stage are injective on the
  leaves;
* `LeafC_le_LeafS`, `StructC_le_StructS`: the chains are bounded by the chains of the salt-level
  indicators `SaltHit` and `σ` not injective on the leaves, which depend on the stage only through
  its salt vector `stageSalt D tape h m y` (a function of the stage index `y.s` and of the table
  of the history `h`, NOT of the tree cells or the payload words);
* `R3_call_nodehit_salt`: the per-call statement with the residual in salt-level terms.

The salt-level residual is the leaf-cache part of `TouchLab` for `genR3` (a stage salt equal to the
suffix of an earlier key) and the salt-collision term (two of the `2^18` salts of a stage equal).
Neither is bounded here: that needs the law of the sampler's answers against the lazy cache. For
`τ = 0x10` nothing is claimed beyond `R3_call_nodehit` (a leaf address of the right length can be a
node address). -/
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
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

/-- A chain of an arbitrary stage indicator. -/
def IndC (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (ind : Y → View Bytes State Z → List (Bytes × State) → ℚ) :
    Nat → Y → List (Bytes × State) → ℚ
  | 0, _, _ => 0
  | k + 1, y, vl => lazyMean (mid y) (Round167.cacheWrites vl emptyT) (fun m =>
      ind y m vl +
      mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        IndC τ T mid addr upd ind k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)))

theorem IndC_mono (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (ind ind' : Y → View Bytes State Z → List (Bytes × State) → ℚ)
    (h : ∀ y m vl, ind y m vl ≤ ind' y m vl) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)),
      IndC τ T mid addr upd ind k y vl ≤ IndC τ T mid addr upd ind' k y vl := by
  induction k with
  | zero => intro y vl; simp [IndC]
  | succ k ih =>
    intro y vl
    simp only [IndC]
    apply FS.lazyMean_mono
    intro m
    have : mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        IndC τ T mid addr upd ind k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)) ≤
      mean (fun s : PartialTree.Samples (addr y m.2) emptyT T =>
        IndC τ T mid addr upd ind' k
          (upd y m (logT τ (addr y m.2) emptyT T s, PartialTree.root (addr y m.2) emptyT T s))
          (vl ++ m.1 ++ logT τ (addr y m.2) emptyT T s)) := by
      apply AspisRR.LazyContext.mean_mono
      intro s
      exact ih _ _
    linarith [h y m vl]

theorem LeafC_eq (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)),
      LeafC τ T mid addr upd k y vl = IndC τ T mid addr upd
        (fun y m vl => if LeafIn T (addr y m.2) ((vl ++ m.1).map Prod.fst) then (1 : ℚ) else 0)
        k y vl := by
  induction k with
  | zero => intro y vl; simp [LeafC, IndC]
  | succ k ih =>
    intro y vl
    simp only [LeafC, IndC, ih]

theorem StructC_eq (τ : Fin 256) (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (vl : List (Bytes × State)),
      StructC τ T mid addr upd k y vl = IndC τ T mid addr upd
        (fun y m _ => if StructOK τ T (addr y m.2) then (0 : ℚ) else 1) k y vl := by
  induction k with
  | zero => intro y vl; simp [StructC, IndC]
  | succ k ih =>
    intro y vl
    simp only [StructC, IndC, ih]

/-! ### The salts of a stage -/

/-- The salts of the leaves of the tree of stage `y.s` of call `m`: a function of the stage index
and of the table of the history only. -/
def stageSalt (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc) : Nat → State :=
  if y.s % 3 = 0 then salt3 D tape h m (y.s / 3) 0
  else if y.s % 3 = 1 then salt3 D tape h m (y.s / 3) 1
  else salt3 D tape h m (y.s / 3) 2

/-- Some salt of a leaf of the stage is the 32-byte suffix of a key. -/
def SaltHit (T : Round176.HashTree) (σ : Nat → State) (keys : List Bytes) : Prop :=
  ∃ x ∈ keys, ∃ p ∈ T.leaves, AspisRR.Round123.seedSuffix x = bytes (σ p)

theorem addrC_eq_famAddr (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc) (c : State) :
    ∃ (f : Nat) (pay : Nat → Bytes),
      addrC D tape h m y c = famAddr f pay (stageSalt D tape h m y) := by
  unfold addrC stageSalt
  by_cases h0 : y.s % 3 = 0
  · simp only [if_pos h0]; exact ⟨0, _, rfl⟩
  · by_cases h1 : y.s % 3 = 1
    · simp only [if_neg h0, if_pos h1]; exact ⟨1, _, rfl⟩
    · simp only [if_neg h0, if_neg h1]; exact ⟨2, _, rfl⟩

theorem leafIn_saltHit (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc) (c : State)
    (keys : List Bytes) (hl : LeafIn TT3 (addrC D tape h m y c) keys) :
    SaltHit TT3 (stageSalt D tape h m y) keys := by
  obtain ⟨f, pay, e⟩ := addrC_eq_famAddr D tape h m y c
  obtain ⟨x, hx, p, hp, hxp⟩ := hl
  refine ⟨x, hx, p, hp, ?_⟩
  rw [hxp, e]
  exact famAddr_suffix f pay _ p

theorem structOK_of_inj (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc) (c : State)
    (hτ : D.tag ≠ 16)
    (hi : ∀ p ∈ TT3.leaves, ∀ q ∈ TT3.leaves, stageSalt D tape h m y p = stageSalt D tape h m y q →
      p = q) :
    StructOK D.tag TT3 (addrC D tape h m y c) := by
  obtain ⟨f, pay, e⟩ := addrC_eq_famAddr D tape h m y c
  rw [e]
  refine ⟨?_, ?_⟩
  · intro p hp q hq hpq
    have h1 := congrArg AspisRR.Round123.seedSuffix hpq
    rw [famAddr_suffix, famAddr_suffix] at h1
    exact hi p hp q hq (ReadScope.bytes_injective h1)
  · intro p _ l r
    exact famAddr_ne_nodeT D.tag hτ f pay _ p l r

/-- The chains of the salt-level indicators. -/
def LeafS (D : R3Data) (tape : RTape) (h : History) (m k : Nat) (y : Yc) (vl : List (Bytes × State)) :
    ℚ :=
  IndC D.tag TT3 (midC D m) (addrC D tape h m) updC
    (fun y m' vl' => if SaltHit TT3 (stageSalt D tape h m y) ((vl' ++ m'.1).map Prod.fst)
      then (1 : ℚ) else 0) k y vl

def SaltInjS (D : R3Data) (tape : RTape) (h : History) (m k : Nat) (y : Yc)
    (vl : List (Bytes × State)) : ℚ :=
  IndC D.tag TT3 (midC D m) (addrC D tape h m) updC
    (fun y _ _ => if (∀ p ∈ TT3.leaves, ∀ q ∈ TT3.leaves,
        stageSalt D tape h m y p = stageSalt D tape h m y q → p = q) then (0 : ℚ) else 1) k y vl

theorem LeafC_le_LeafS (D : R3Data) (tape : RTape) (h : History) (m k : Nat) (y : Yc)
    (vl : List (Bytes × State)) :
    LeafC D.tag TT3 (midC D m) (addrC D tape h m) updC k y vl ≤ LeafS D tape h m k y vl := by
  rw [LeafC_eq]
  apply IndC_mono
  intro y' m' vl'
  by_cases hl : LeafIn TT3 (addrC D tape h m y' m'.2) ((vl' ++ m'.1).map Prod.fst)
  · rw [if_pos hl, if_pos (leafIn_saltHit D tape h m y' m'.2 _ hl)]
  · rw [if_neg hl]
    split <;> norm_num

theorem StructC_le_SaltInjS (D : R3Data) (tape : RTape) (h : History) (m k : Nat) (y : Yc)
    (vl : List (Bytes × State)) (hτ : D.tag ≠ 16) :
    StructC D.tag TT3 (midC D m) (addrC D tape h m) updC k y vl ≤ SaltInjS D tape h m k y vl := by
  rw [StructC_eq]
  apply IndC_mono
  intro y' m' vl'
  by_cases hi : (∀ p ∈ TT3.leaves, ∀ q ∈ TT3.leaves,
      stageSalt D tape h m y' p = stageSalt D tape h m y' q → p = q)
  · rw [if_pos (structOK_of_inj D tape h m y' m'.2 hτ hi), if_pos hi]
  · rw [if_neg hi]
    split <;> norm_num

/-- `NodeHit` for ONE call of `genR3` with the residual at the salts, for every node tag other than
the leaf tag `0x10`. -/
theorem R3_call_nodehit_salt (D : R3Data) (tape : RTape) (h : History) (hτ : D.tag ≠ 16)
    (vl : List (Bytes × State)) (q : Nat) (hq : vl.length ≤ q) :
    lazyHT D.tag TT3 emptyT 1 (midC D h.replies.length) (addrC D tape h h.replies.length) updC
        (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ (Round167.cacheWrites vl emptyT) (fun _ _ => 0) ≤
      nodeTotal q +
      (LeafS D tape h h.replies.length (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl +
        SaltInjS D tape h h.replies.length (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl +
        24 * (PalT / (2 : ℚ)^256)) := by
  have h1 := R3_call_nodehit D tape h vl q hq
  have h2 := LeafC_le_LeafS D tape h h.replies.length (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl
  have h3 := StructC_le_SaltInjS D tape h h.replies.length (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩ vl hτ
  linarith

/-- A stage indicator that depends only on the stage index makes the chain a plain sum: no tree
cell, no log and no stage-program read enters it. -/
theorem IndC_stage_index (D : R3Data) (tape : RTape) (h : History) (m : Nat) (g : Nat → ℚ)
    (ind : Yc → View Bytes State State → List (Bytes × State) → ℚ)
    (hind : ∀ y m' vl', ind y m' vl' = g y.s) (k : Nat) :
    ∀ (y : Yc) (vl : List (Bytes × State)),
      IndC D.tag TT3 (midC D m) (addrC D tape h m) updC ind k y vl =
        ∑ j ∈ Finset.range k, g (y.s + j) := by
  induction k with
  | zero => intro y vl; simp [IndC]
  | succ k ih =>
    intro y vl
    simp only [IndC]
    have e : ∀ (m' : View Bytes State State) (s : PartialTree.Samples (addrC D tape h m y m'.2) emptyT TT3),
        IndC D.tag TT3 (midC D m) (addrC D tape h m) updC ind k
          (updC y m' (logT D.tag (addrC D tape h m y m'.2) emptyT TT3 s,
            PartialTree.root (addrC D tape h m y m'.2) emptyT TT3 s))
          (vl ++ m'.1 ++ logT D.tag (addrC D tape h m y m'.2) emptyT TT3 s) =
        ∑ j ∈ Finset.range k, g (y.s + 1 + j) := by
      intro m' s
      rw [ih]
      rfl
    simp only [hind, e, mean_const, FS.lazyMean_const]
    rw [Finset.sum_range_succ']
    have : ∀ j, g (y.s + (j + 1)) = g (y.s + 1 + j) := fun j => by congr 1; omega
    simp only [this]
    ring_nf

/-- The salt-collision indicator of a stage. -/
def saltNonInj (D : R3Data) (tape : RTape) (h : History) (m : Nat) (s : Nat) : ℚ :=
  if (∀ p ∈ TT3.leaves, ∀ q ∈ TT3.leaves,
      stageSalt D tape h m ⟨s, 0, 0, []⟩ p = stageSalt D tape h m ⟨s, 0, 0, []⟩ q → p = q)
  then (0 : ℚ) else 1

theorem stageSalt_index (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc) :
    stageSalt D tape h m y = stageSalt D tape h m ⟨y.s, 0, 0, []⟩ := rfl

/-- The salt-collision chain is the plain sum over the stages of the call of the indicator that the
stage's salts are not injective on its leaves: a function of the table of the history only. -/
theorem SaltInjS_eq (D : R3Data) (tape : RTape) (h : History) (m k : Nat) (y : Yc)
    (vl : List (Bytes × State)) :
    SaltInjS D tape h m k y vl = ∑ j ∈ Finset.range k, saltNonInj D tape h m (y.s + j) := by
  unfold SaltInjS
  apply IndC_stage_index D tape h m (fun s => saltNonInj D tape h m s)
  intro y' m' vl'
  rfl

#print axioms IndC_stage_index
#print axioms SaltInjS_eq
#print axioms IndC_mono
#print axioms LeafC_eq
#print axioms leafIn_saltHit
#print axioms structOK_of_inj
#print axioms LeafC_le_LeafS
#print axioms StructC_le_SaltInjS
#print axioms R3_call_nodehit_salt
end AspisRR.RoundSalt12
end
