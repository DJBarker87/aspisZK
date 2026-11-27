import AspisRR196_195Presample
import AspisRR196_195Reduce
import AspisRR197Kernel

/-! Round 198, item 1 (first part): the pre-sampling law of the `N`-call experiment with
the hidden leaf labels, for every `n` and every campaign. Round 195 pre-sampled the
answers at the derivation addresses of all calls (`tabOf`, the salts `vals`); here the
labels of the hidden leaves (positions `p` with `2 <= p < 262144`, the leaves no honest
proof opens) are pre-sampled in a second stage, at the leaf addresses `LA (salt)` of the
sampled salts. This is round 174's `eligible_presampling` for `n` calls over round 196's
fixture, written with the carrier indices of round 197 (`Bc n`, `hiddenN`).

* `stage_law`: for a tape with pairwise distinct seeds, every program and score,
  `lazyMean p emptyTable score` is the mean over the salts `vals` of: if `vals` is
  injective, the mean over the labels of the lazy mean with the staged table, else the
  lazy mean with the derivation answers only (the non-injective branch is the salt
  collision of round 170's `campaign_noninjective_salt_paid`, not treated here).
* `tape_stage_law`: the same averaged over the tape, as a mean over
  `tau : Fin n -> Coord` (seed and salts of every call). No bound on `n`.
* `staged_hidden`, `staged_derivation`: the complete staged oracle answers the sampled
  salt at every derivation address and the sampled label at every hidden leaf address.
No probability is bounded here, no restriction is placed on the program or its queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round198
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-! ### Index arithmetic of the hidden leaves -/

/-- The coordinate of the salt of hidden leaf `j`: call `j / 262142`, position
`j % 262142 + 2`. -/
def hcN (n : Nat) (j : Fin (Bc n)) : Fin (n * KK) :=
  finProdFinEquiv (⟨j.val / 262142, by
      have : j.val < n * 262142 := j.isLt
      omega⟩,
    ⟨j.val % 262142 + 2, by show j.val % 262142 + 2 < 262144; omega⟩)

theorem hcN_val (n : Nat) (j : Fin (Bc n)) :
    (hcN n j).val = (j.val % 262142 + 2) + 262144 * (j.val / 262142) := by
  unfold hcN
  rw [finProdFinEquiv_apply_val]

theorem hcN_injective (n : Nat) : Function.Injective (hcN n) := by
  intro i j e
  have v := congrArg Fin.val e
  rw [hcN_val, hcN_val] at v
  apply Fin.ext
  omega

/-- The coordinate of the salt of call `a`, position `p`. -/
theorem hcN_hiddenN (n : Nat) (a : Fin n) (p : Fin KK) (h : 2 ≤ p.val) :
    hcN n (AspisRR.Round197.hiddenN n a p h) = finProdFinEquiv (a, p) := by
  apply Fin.ext
  rw [hcN_val, finProdFinEquiv_apply_val]
  show ((a.val * 262142 + (p.val - 2)) % 262142 + 2) +
    262144 * ((a.val * 262142 + (p.val - 2)) / 262142) = p.val + 262144 * a.val
  have : p.val < 262144 := p.isLt
  omega

theorem LA_injective : Function.Injective LA := by
  intro s s' e
  have := congrArg AspisRR.Round123.seedSuffix e
  rw [LA_suffix, LA_suffix] at this
  exact ReadScope.bytes_injective this

/-- The leaf address of the salt at hidden coordinate `j`. -/
def hidAddr (n : Nat) (vals : Fin (n * KK) → State) (j : Fin (Bc n)) : Bytes :=
  LA (vals (hcN n j))

theorem hidAddr_injective (n : Nat) (vals : Fin (n * KK) → State)
    (inj : Function.Injective vals) : Function.Injective (hidAddr n vals) :=
  fun _ _ e => hcN_injective n (inj (LA_injective e))

theorem deriveN_length (tape : Nat → State) (a i : Nat) : (deriveN tape a i).length = 138 := by
  norm_num [deriveN, Round84.privateTag, bytes_length]

theorem addrFin_length {n : Nat} (t : Nat → State) (c : Fin (n * KK)) :
    (addrFin t c).length = 138 := by
  unfold addrFin pairAddr
  exact deriveN_length _ _ _

theorem addr_hid_separate {n : Nat} (t : Nat → State) (vals : Fin (n * KK) → State)
    (c : Fin (n * KK)) (j : Fin (Bc n)) : addrFin t c ≠ hidAddr n vals j := by
  intro e
  have l := congrArg List.length e
  rw [addrFin_length] at l
  unfold hidAddr at l
  rw [LA_length] at l
  omega

/-! ### The staged table and the law -/

/-- The table of the two-stage pre-sampling: the derivation answers `vals`, then the
hidden leaf labels at the leaf addresses of those salts. -/
def stagedT (n : Nat) (t : Nat → State) (vals : Fin (n * KK) → State)
    (labels : Fin (Bc n) → State) : Table Bytes State :=
  Round102.install (hidAddr n vals) labels (Round102.install (addrFin t) vals emptyTable)

theorem stage_law {O : Type} (n : Nat) (t : Nat → State) (hg : GoodTape n t)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean p emptyTable score = mean (fun vals : Fin (n * KK) → State =>
      if Function.Injective vals then mean (fun labels : Fin (Bc n) → State =>
        lazyMean p (stagedT n t vals labels) score)
      else lazyMean p (Round102.install (addrFin t) vals emptyTable) score) :=
  by
  have law := Round166.adaptive_presampling (n * KK) (Bc n) (addrFin t) (hidAddr n)
    (fun vals => Function.Injective vals) (addrFin_inj t hg)
    (fun vals inj => hidAddr_injective n vals inj)
    (fun vals _ i j => addr_hid_separate t vals i j) p emptyTable (fun _ => rfl)
    (fun _ _ _ => rfl) score
  convert law using 1
  apply mean_congr
  intro vals
  by_cases hs : Function.Injective vals
  · simp only [if_pos hs]
    rfl
  · simp only [if_neg hs]

/-- Both stages have their intended answers on the complete staged oracle. -/
theorem staged_answers {n : Nat} (t : Nat → State) (hg : GoodTape n t)
    (vals : Fin (n * KK) → State) (inj : Function.Injective vals)
    (labels : Fin (Bc n) → State) (H : Bytes → State) :
    (∀ c, complete (stagedT n t vals labels) H (addrFin t c) = vals c) ∧
    (∀ j, complete (stagedT n t vals labels) H (hidAddr n vals j) = labels j) :=
  Round166.staged_answers (n * KK) (Bc n) (addrFin t) (hidAddr n vals) (addrFin_inj t hg)
    (hidAddr_injective n vals inj) (fun i j => addr_hid_separate t vals i j) vals labels
    emptyTable H

/-- The complete staged oracle answers the sampled salt `p` of call `a` at its
derivation address. -/
theorem staged_derivation {n : Nat} (t : Nat → State) (hg : GoodTape n t)
    (vals : Fin (n * KK) → State) (inj : Function.Injective vals)
    (labels : Fin (Bc n) → State) (H : Bytes → State) (a : Fin n) (p : Fin KK) :
    complete (stagedT n t vals labels) H (deriveN t a p) = vals (finProdFinEquiv (a, p)) := by
  have := (staged_answers t hg vals inj labels H).1 (finProdFinEquiv (a, p))
  unfold addrFin pairAddr at this
  simpa only [Equiv.symm_apply_apply] using this

/-- The complete staged oracle answers the sampled label at the leaf address of the
sampled salt of hidden leaf `(a, p)`, `2 <= p`. -/
theorem staged_hidden {n : Nat} (t : Nat → State) (hg : GoodTape n t)
    (vals : Fin (n * KK) → State) (inj : Function.Injective vals)
    (labels : Fin (Bc n) → State) (H : Bytes → State) (a : Fin n) (p : Fin KK)
    (h : 2 ≤ p.val) :
    complete (stagedT n t vals labels) H (LA (vals (finProdFinEquiv (a, p)))) =
      labels (AspisRR.Round197.hiddenN n a p h) := by
  have := (staged_answers t hg vals inj labels H).2 (AspisRR.Round197.hiddenN n a p h)
  unfold hidAddr at this
  rw [hcN_hiddenN] at this
  exact this

/-! ### The law averaged over the tape -/

/-- The staged table of a tape-and-salts coordinate vector. -/
def stagedTau {n : Nat} (τ : Fin n → Coord) (labels : Fin (Bc n) → State) :
    Table Bytes State :=
  stagedT n (tapeOf τ) (tauEquiv n τ).2 labels

theorem tape_stage_law {O : Type} (n : Nat)
    (P : (Nat → State) → Program Bytes State O)
    (score : (Nat → State) → View Bytes State O → ℚ) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then lazyMean (P (extTape t)) emptyTable (score (extTape t))
      else 0) =
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) then
        (if Function.Injective (tauEquiv n τ).2 then
          mean (fun labels : Fin (Bc n) → State =>
            lazyMean (P (tapeOf τ)) (stagedTau τ labels) (score (tapeOf τ)))
        else lazyMean (P (tapeOf τ)) (tabOf τ) (score (tapeOf τ)))
      else 0) := by
  have step : ∀ t : Fin n → State,
      (if GoodTape n (extTape t) then
        lazyMean (P (extTape t)) emptyTable (score (extTape t)) else 0) =
      mean (fun vals : Fin (n * KK) → State =>
        if GoodTape n (extTape t) then
          (if Function.Injective vals then
            mean (fun labels : Fin (Bc n) → State =>
              lazyMean (P (extTape t)) (stagedT n (extTape t) vals labels)
                (score (extTape t)))
          else lazyMean (P (extTape t)) (Round102.install (addrFin (extTape t)) vals emptyTable)
            (score (extTape t)))
        else 0) := by
    intro t
    by_cases hg : GoodTape n (extTape t)
    · simp only [if_pos hg]
      exact stage_law n (extTape t) hg _ _
    · simp only [if_neg hg, mean_const]
  rw [mean_congr step]
  rw [← mean_prod (fun (t : Fin n → State) (vals : Fin (n * KK) → State) =>
    if GoodTape n (extTape t) then
      (if Function.Injective vals then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (P (extTape t)) (stagedT n (extTape t) vals labels) (score (extTape t)))
      else lazyMean (P (extTape t)) (Round102.install (addrFin (extTape t)) vals emptyTable)
        (score (extTape t)))
    else 0)]
  rw [← mean_equiv (tauEquiv n)
    (fun p : (Fin n → State) × (Fin (n * KK) → State) =>
      if GoodTape n (extTape p.1) then
        (if Function.Injective p.2 then
          mean (fun labels : Fin (Bc n) → State =>
            lazyMean (P (extTape p.1)) (stagedT n (extTape p.1) p.2 labels)
              (score (extTape p.1)))
        else lazyMean (P (extTape p.1)) (Round102.install (addrFin (extTape p.1)) p.2 emptyTable)
          (score (extTape p.1)))
      else 0)]
  rfl

/-- The mass of an event of the `N`-call experiment, averaged over the tapes with
distinct seeds, with both stages pre-sampled. -/
theorem average_mass_staged {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (Ev : Round56.Observation → Prop) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then Round154.mass (genN (extTape t) C D) Ev else 0) =
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) then
        (if Function.Injective (tauEquiv n τ).2 then
          mean (fun labels : Fin (Bc n) → State =>
            lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
              (fun r => if Ev r.2 then (1 : ℚ) else 0))
        else lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
          (fun r => if Ev r.2 then (1 : ℚ) else 0))
      else 0) :=
  tape_stage_law n (fun t => Round104.materialize (genN t C D))
    (fun _ => fun r => if Ev r.2 then (1 : ℚ) else 0)

#print axioms hcN_injective
#print axioms hcN_hiddenN
#print axioms LA_injective
#print axioms hidAddr_injective
#print axioms addr_hid_separate
#print axioms stage_law
#print axioms staged_answers
#print axioms staged_derivation
#print axioms staged_hidden
#print axioms tape_stage_law
#print axioms average_mass_staged
end AspisRR.Round198
end
