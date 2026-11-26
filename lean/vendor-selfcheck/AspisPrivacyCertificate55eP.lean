import AspisPrivacyCertificate55cP
import AspisPrivacyCertificate55dP
import ComposeStop45P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate55e.lean (sha256 838401c34256d5f8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 8, part e (suffix 55): the Hit bound on the extended observation (head reads are
replay reads), the numerical value of every term, and `privacy_final55`.

`hit_bound_guarded55_obs51` is `hit_bound_guarded55` with the extended observation `Obs51` of pass 7
(publication, published nonce, replay log) and the decoder `det51`: the published attempt's precommit and
binding reads are IN the replay log, so they are not Hidden (`head_excluded55`) and the cover premise
`NonForestCover49` need not (and, by the `match` in its antecedent, does not) cover them.

`privacy_final55` is the game-level bound with every constant written out. The Hit mass at the game level
is a HYPOTHESIS here: its derivation from `hit_bound_guarded55` needs the transport between the game's
`Hit` (PrivacyGame5, touchedTree) and the Round147 `Hit`, and the instantiation of the cover on the
labelled log; neither is proved.
`hit_bound_real55_obs51` is the corollary with every constant of the real call written in (F = 1,
Nu = 28,427,312, atoms 2^-256 and 2^-h, `Q` = observer suffix length = Q2 + 1,256). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate55eP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55cP PTOP.AspisPrivacyCertificate55dP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate55bP
open PTOP.ComposeStop45P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### The exclusion of the published attempt's head reads -/

/-- For the extended observation of a run, neither head address of the published attempt occurs as an
address the cover must charge: the antecedent `forall e in reads pi, e.1 != i` of the cover premise is
false at both head addresses (they are in the replay log, which `wholeReads48 x (toObs48 _)` contains). -/
theorem head_excluded55 (x : AspisRR.Public) (H : Hash) (g : GamePublication) (pub : AspisRR.Public)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (ps : List PubPath39) (i : Bytes)
    (hi : i ∈ (headReads51 H pub variant pv nonce).map Prod.fst) :
    ¬ (∀ e ∈ wholeReads48 x (toObs48 (obs51 H g pub variant pv nonce ps)), e.1 ≠ i) := by
  intro hall
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  refine hall e ?_ rfl
  simp only [wholeReads48, toObs48, obs51, replayLog51]
  exact List.mem_append_right _ (List.mem_append_left _ he)

/-- The same, in the form used by the cover: no cover obligation exists for a head address. -/
theorem head_not_hidden_obs55 (x : AspisRR.Public) (S : Bytes → Prop) (H : Hash) (g : GamePublication)
    (pub : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) (ps : List PubPath39)
    (c : Bytes → Option State) (i : Bytes) (hi : i ∈ (headReads51 H pub variant pv nonce).map Prod.fst) :
    ¬ AspisRR.Round139.Hidden S (det51 x S) (some (obs51 H g pub variant pv nonce ps)) c i := by
  intro h
  have h' := (hidden51_iff x S (some (obs51 H g pub variant pv nonce ps)) c i).mp h
  exact head_excluded55 x H g pub variant pv nonce ps i hi h'.2.2

/-! ### The guarded Hit bound on the extended observation -/

theorem hit_bound_guarded55_obs51 {R : Type} {C0 D0 : Type}
    {X C K J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)] (s : CallInputs21 C0 D0)
    (x0 : AspisRR.Public)
    (g : X → ((j : J) → Alph j) → GuardedClass21 s)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → GuardedClass21 s → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → State)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : Bytes → Prop) (H : X → Bytes → State)
    (p : (C → K) → AspisRR.Round146.Code Bytes State Obs51)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (post : X → Option Obs51 → Program Bytes State R)
    (windows : (j : J) → Bytes → List (Alph j))
    (isForest : Bytes → Prop)
    (nf : NonForestCover49 isForest S (fun o : Obs51 => wholeReads48 x0 (toObs48 o))
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (fr : ForestReadback49 isForest S (fun o : Obs51 => wholeReads48 x0 (toObs48 o))
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (ν : ∀ j, Alph j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (isKey : J → Prop) (pU pK : ℚ) (hU : 0 ≤ pU) (hK : 0 ≤ pK)
    (atomU : ∀ j, ¬ isKey j → ∀ a, ν j a ≤ pU) (atomK : ∀ j, isKey j → ∀ a, ν j a ≤ pK)
    (Nu k Q F : Nat)
    (cardU : ∀ x u, ((actual x u).filter (fun j => ¬ isKey j)).card ≤ Nu)
    (cardK : ∀ x u, ((actual x u).filter (fun j => isKey j)).card ≤ k)
    (winLen : ∀ j i, (windows j i).length ≤ F)
    (suffixLen : ∀ x u, (eval
      (AspisRR.Round139.programmed (det51 x0 S)
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.length ≤ Q) :
    mean (fun x => ∑ u, (if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (det51 x0 S) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then pw ν u else 0)) ≤
      ((156044361 : Nat) : ℚ) * (((Q * F : Nat) : ℚ) * ((Nu : ℚ) * pU + (k : ℚ) * pK)) := by
  have hd : 0 ≤ ((Q * F : Nat) : ℚ) * ((Nu : ℚ) * pU + (k : ℚ) * pK) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hU)
      (mul_nonneg (Nat.cast_nonneg _) hK))
  refine hit_charge55 g 156044361 (fun x => classes_guarded39 s (g x)) actual ext stable agree
    coins slots ci ti split S H p ao (fun o : Obs51 => wholeReads48 x0 (toObs48 o)) post windows
    (fun _ => Q * F)
    (cover49 isForest S (fun o : Obs51 => wholeReads48 x0 (toObs48 o)) _ actual windows nf fr) ?_ ν hν0 hν
    (fun j => if isKey j then pK else pU)
    (fun j => by
      by_cases h : isKey j
      · rw [if_pos h]; exact hK
      · rw [if_neg h]; exact hU)
    (fun j a => by
      by_cases h : isKey j
      · rw [if_pos h]; exact atomK j h a
      · rw [if_neg h]; exact atomU j h a)
    _ hd (fun x u => inventory_two55 isKey (actual x u) Nu k (Q * F) pU pK hU hK (cardU x u) (cardK x u))
  intro x u j
  exact (flatMap_le_length48 _ _ F (fun r => winLen j r.1)).trans
    (Nat.mul_le_mul_right F (suffixLen x u))

/-- THE HIT EXPRESSION of the pass: `hit_bound_guarded55_obs51` at F = 1, Nu = 28,427,312 uniform
coordinates (atoms 2^-256), `k` key coordinates (atoms 2^-h) and observer suffix length `Q` (= Q2 + 1,256):
`P * Q * (Nu/2^256 + k/2^h)` with `P = 156,044,361`. -/
theorem hit_bound_real55_obs51 {R : Type} {C0 D0 : Type}
    {X C K J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)] (s : CallInputs21 C0 D0)
    (x0 : AspisRR.Public)
    (g : X → ((j : J) → Alph j) → GuardedClass21 s)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → GuardedClass21 s → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → State)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : Bytes → Prop) (H : X → Bytes → State)
    (p : (C → K) → AspisRR.Round146.Code Bytes State Obs51)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (post : X → Option Obs51 → Program Bytes State R)
    (windows : (j : J) → Bytes → List (Alph j))
    (isForest : Bytes → Prop)
    (nf : NonForestCover49 isForest S (fun o : Obs51 => wholeReads48 x0 (toObs48 o))
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (fr : ForestReadback49 isForest S (fun o : Obs51 => wholeReads48 x0 (toObs48 o))
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (ν : ∀ j, Alph j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (isKey : J → Prop) (h k Q : Nat)
    (atomU : ∀ j, ¬ isKey j → ∀ a, ν j a ≤ 1 / (2 : ℚ) ^ 256)
    (atomK : ∀ j, isKey j → ∀ a, ν j a ≤ 1 / (2 : ℚ) ^ h)
    (cardU : ∀ x u, ((actual x u).filter (fun j => ¬ isKey j)).card ≤ 28427312)
    (cardK : ∀ x u, ((actual x u).filter (fun j => isKey j)).card ≤ k)
    (winLen : ∀ j i, (windows j i).length ≤ 1)
    (suffixLen : ∀ x u, (eval
      (AspisRR.Round139.programmed (det51 x0 S)
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.length ≤ Q) :
    mean (fun x => ∑ u, (if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (det51 x0 S) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then pw ν u else 0)) ≤
      hitExpr55 Q k h := by
  refine (hit_bound_guarded55_obs51 s x0 g actual ext stable agree coins slots ci ti split S H p ao post
    windows isForest nf fr ν hν0 hν isKey (1 / (2 : ℚ) ^ 256) (1 / (2 : ℚ) ^ h) (by positivity)
    (by positivity) atomU atomK 28427312 k Q 1 cardU cardK winLen suffixLen).trans (le_of_eq ?_)
  exact hitConst_eq55 Q k h

/-! ### Numbers -/

/-- The model-approximation slot of `compose_final52`: `8 * (4096 * fibre45 / 2^256)` is below `2^-108`
(it is about `2^-109`; `fibre45 = (2^256 - 1)/(2^31 - 1)^4 + 1` is about `2^132`). -/
theorem slot_value55 : (CallLawPivot.K : ℚ) * (((4096 * fibre45 : ℕ) : ℚ) / ((256 ^ 32 : ℕ) : ℚ)) ≤ 1 / (2 : ℚ) ^ 108 := by
  have hK : (CallLawPivot.K : ℚ) = 8 := by simp [CallLawPivot.K]
  rw [hK]
  unfold fibre45
  norm_num

/-- `Coll30 = C(28,427,056, 2) / 2^256` is below `2^-200`. -/
theorem coll_value55 : Coll30 ≤ 1 / (2 : ℚ) ^ 200 := by
  rw [collision_value30]
  norm_num

/-- The PreAny expression `Q1 * (28,427,312 / 2^256 + k / 2^h)` at h = 190, k <= 8, is below `Q1 / 2^158`. -/
theorem preany_numbers190_55 (Q1 k : Nat) (hk : k ≤ 8) :
    (Q1 : ℚ) * (((28427056 : Nat) : ℚ) + ((256 : Nat) : ℚ)) / (2 ^ 256 : ℚ) + (Q1 : ℚ) * (k : ℚ) / (2 ^ 190 : ℚ)
      ≤ (Q1 : ℚ) / (2 : ℚ) ^ 158 := by
  have hQ : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg _
  have hk' : (k : ℚ) ≤ 8 := by exact_mod_cast hk
  have e : ((28427056 : Nat) : ℚ) + ((256 : Nat) : ℚ) = 28427312 := by norm_num
  rw [e]
  have h1 : (Q1 : ℚ) * (k : ℚ) / (2 ^ 190 : ℚ) ≤ (Q1 : ℚ) * 8 / (2 ^ 190 : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hQ) (by positivity)
  refine (add_le_add le_rfl h1).trans ?_
  have : (Q1 : ℚ) * 28427312 / (2 : ℚ) ^ 256 + (Q1 : ℚ) * 8 / (2 : ℚ) ^ 190 =
      (Q1 : ℚ) * (28427312 / (2 : ℚ) ^ 256 + 8 / (2 : ℚ) ^ 190) := by ring
  rw [this]
  have hc : (28427312 : ℚ) / (2 : ℚ) ^ 256 + 8 / (2 : ℚ) ^ 190 ≤ 1 / (2 : ℚ) ^ 158 := by norm_num
  calc (Q1 : ℚ) * (28427312 / (2 : ℚ) ^ 256 + 8 / (2 : ℚ) ^ 190) ≤ (Q1 : ℚ) * (1 / (2 : ℚ) ^ 158) :=
        mul_le_mul_of_nonneg_left hc hQ
    _ = (Q1 : ℚ) / (2 : ℚ) ^ 158 := by ring

/-! ### The final statement -/

section Final
variable {A B Pi R C Cn : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi] [Fintype C]
  [Fintype Cn]

/-- `privacy_final55`: the game-level bound with the key coin law and every constant explicit.

Conclusion: |mass_mu(G0) - sum_pc omega(pc) baseline(pc)| <=
   P/M                                         (alias; the lane supplies P = 0)
 + Q1*(N + |NK|)/|B| + Q1*|NR|/2^h             (PreAny, from the per-read cover via preany_reads51)
 + hitE                                         (Hit; hypothesis, in the form hitExpr55 (Q2+1256) k h)
 + K*eps                                        (model approximation slot, eps = 4096*fibre45/2^256 + epsChk)
 + Coll30.
`hitE` is an arbitrary rational here; at the real call it is instantiated by `hitExpr55` (see
`privacy_numbers55`). -/
theorem privacy_final55 {Y : Type} [Fintype Y] [Nonempty C] {n Q1 Q2 : Nat}
    (S : Finset A) (p : C → Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (d : TwoPhase A B Pi R Q1 Q2)
    (ec : _root_.Equiv C (Cn → B)) (isKey : Cn → Prop) (mu : C → ℚ) (h : Nat)
    (ke : KeysEntropy51 ec isKey mu h)
    (NK NR : Finset Cn) (hNK : ∀ cn ∈ NK, ¬ isKey cn) (hNR : ∀ cn ∈ NR, isKey cn)
    (win : A → List B) (winLen : ∀ a, (win a).length ≤ 1)
    (preCover : ∀ x : Space A B C n, ∀ a ∈ (freshRun S p x).reads, ∃ w ∈ win a,
      (∃ i : Fin n, x.2.2 i = w) ∨ (∃ cn ∈ NK, ec x.2.1 cn = w) ∨ (∃ cn ∈ NR, ec x.2.1 cn = w))
    (v : ((A → B) × C) → Y → ℚ) (hv : ∀ pc y, 0 ≤ v pc y)
    (gm : ((A → B) × C) → Y → Pi) (badI : ((A → B) × C) → Y → Prop)
    (collision : ((A → B) × C) → (Fin n → B) → Prop)
    (law : ∀ pc : (A → B) × C, SameLaw (uniform : (Fin n → B) → ℚ)
      (kill30 (fun u => Alias S p (pc.1, pc.2, u) ∨ collision pc u)
        (fun u => (fresh S (p pc.2) (fun _ => none) u (sharedContext S pc.1)).output))
      (v pc) (fun y => if badI pc y then none else some (gm pc y)))
    (P M : Nat) (eps : ℚ) (baseline : ((A → B) × C) → ℚ) (hitE : ℚ)
    (aliasBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ)
      (fun u => Alias S p (pc.1, pc.2, u)) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc : (A → B) × C, mass (uniform : (Fin n → B) → ℚ) (collision pc) ≤ Coll30)
    (hitBound : mass (weightK51 (A := A) (B := B) (N := n) mu) (Hit S p det d) ≤ hitE)
    (approxUp : ∀ pc : (A → B) × C, mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧ ¬badI pc y) ≤
      baseline pc + K*eps)
    (approxLo : ∀ pc : (A → B) × C, baseline pc ≤ mass (v pc) (fun y => G4 det d (pc.1, gm pc y) = true ∧
      ¬badI pc y) + mass (v pc) (badI pc) + K*eps) :
    |mass (weightK51 (A := A) (B := B) (N := n) mu) (fun x => G0 p d x = true) -
        ∑ pc : (A → B) × C, ((uniform : (A → B) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      (P:ℚ)/M +
      ((Q1 : ℚ) * ((n : ℚ) + NK.card) / Fintype.card B + (Q1 : ℚ) * NR.card / (2 ^ h : ℚ)) +
      hitE + K*eps + Coll30 :=
  game_final55 S p mark det b1 d mu ke.nonneg ke.total v hv gm badI collision law P M eps baseline
    _ hitE aliasBound collisionBound
    (preany_reads51 S p d ec isKey mu h ke NK NR hNK hNR win winLen preCover)
    hitBound approxUp approxLo

end Final

/-- The explicit total for the real call (n = 28,427,056, |NK| = 256, |B| = 2^256, |NR| = k <= 8,
h = 190, P = 0), with the Hit term `hitExpr55 (Q2 + 1256) k 190`, the slot `K*(4096*fibre45/2^256 + epsChk)`
and `Coll30`:  the sum of the explicit terms is at most
`(Q1 + Q2 + 1256)/2^158 + 2^-108 + K*epsChk + 2^-200`. -/
theorem privacy_numbers55 (Q1 Q2 k : Nat) (epsChk : ℚ) (hk : k ≤ 8) :
    ((Q1 : ℚ) * (((28427056 : Nat) : ℚ) + ((256 : Nat) : ℚ)) / (2 ^ 256 : ℚ) + (Q1 : ℚ) * (k : ℚ) / (2 ^ 190 : ℚ)) +
      hitExpr55 (Q2 + 1256) k 190 +
      (CallLawPivot.K : ℚ) * (((4096 * fibre45 : ℕ) : ℚ) / ((256 ^ 32 : ℕ) : ℚ) + epsChk) + Coll30 ≤
    ((Q1 : ℚ) + (Q2 : ℚ) + 1256) / (2 : ℚ) ^ 158 + 1 / (2 : ℚ) ^ 108 + (CallLawPivot.K : ℚ) * epsChk +
      1 / (2 : ℚ) ^ 200 := by
  have a := preany_numbers190_55 Q1 k hk
  have b := hit_numbers190_55 (Q2 + 1256) k hk
  have c := slot_value55
  have d := coll_value55
  have e : (CallLawPivot.K : ℚ) * (((4096 * fibre45 : ℕ) : ℚ) / ((256 ^ 32 : ℕ) : ℚ) + epsChk) =
      (CallLawPivot.K : ℚ) * (((4096 * fibre45 : ℕ) : ℚ) / ((256 ^ 32 : ℕ) : ℚ)) + (CallLawPivot.K : ℚ) * epsChk := by ring
  rw [e]
  have b' : hitExpr55 (Q2 + 1256) k 190 ≤ ((Q2 : ℚ) + 1256) / (2 : ℚ) ^ 158 := by
    have := b
    push_cast at this
    exact this
  have hsum : ((Q1 : ℚ) / (2 : ℚ) ^ 158 + ((Q2 : ℚ) + 1256) / (2 : ℚ) ^ 158) =
      ((Q1 : ℚ) + (Q2 : ℚ) + 1256) / (2 : ℚ) ^ 158 := by ring
  linarith

end PTOP.AspisPrivacyCertificate55eP

#print axioms PTOP.AspisPrivacyCertificate55eP.head_excluded55
#print axioms PTOP.AspisPrivacyCertificate55eP.head_not_hidden_obs55
#print axioms PTOP.AspisPrivacyCertificate55eP.hit_bound_guarded55_obs51
#print axioms PTOP.AspisPrivacyCertificate55eP.slot_value55
#print axioms PTOP.AspisPrivacyCertificate55eP.coll_value55
#print axioms PTOP.AspisPrivacyCertificate55eP.preany_numbers190_55
#print axioms PTOP.AspisPrivacyCertificate55eP.privacy_final55
#print axioms PTOP.AspisPrivacyCertificate55eP.privacy_numbers55
#print axioms PTOP.AspisPrivacyCertificate55eP.hit_bound_real55_obs51
