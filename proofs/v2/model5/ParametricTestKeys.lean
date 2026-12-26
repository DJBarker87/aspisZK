import model5.ParametricWithdrawal

/-!
# Agreement of `ParametricWithdrawal` with Frozen Withdrawal `5406a314` at `testKeys`

Proves:
- `sentinelGood_testKeys : sentinelGood withdrawalSchedule Withdrawal.testKeys`
- `payOf_publishPin3_testKeys : payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.pay`
- `requestOf_publishPin3_testKeys : requestOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.request`
- `familyOf_publishPin3_testKeys : familyOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.family`

Uses `Withdrawal.allCertified`, `Withdrawal.allInit`, `Withdrawal.allPads`,
`Withdrawal.allPaths`, `Withdrawal.allLinks`, `Withdrawal.levelChecked`, and
pure `Nat` checks (`Withdrawal.value`) so zero Poseidon2 rounds are re-evaluated.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.ParametricWithdrawal

open V2 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open V2.Redirect V2.Redirect2 V2.ZK.P15 V2.ZK3 V2.ZK3.Honest V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model V2Model.Withdrawal V2Model.Model5
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem row_eq_of_val {r₁ c₁ r₂ c₂ : ℕ} (h : Withdrawal.value r₁ c₁ = Withdrawal.value r₂ c₂) :
    Withdrawal.row Withdrawal.table r₁ c₁ = Withdrawal.row Withdrawal.table r₂ c₂ :=
  congrArg Nat.cast h

private theorem sym_block_eq_table (b : ℕ) (hb : b < 57)
    (hi : ∀ c < 24, symInit Withdrawal.testKeys b c = Withdrawal.row Withdrawal.table (16 * b) c)
    (ha : ∀ c < 24, symAbs Withdrawal.testKeys b c = Withdrawal.row Withdrawal.table (16 * b + 12) c) :
    ∀ c < 24, blockState (symInit Withdrawal.testKeys b) (symAbs Withdrawal.testKeys b) 11 c =
      Withdrawal.row Withdrawal.table (16 * b + 11) c := by
  have eq := blockState_eq_poseidonBlockNat
    (initM := symInit Withdrawal.testKeys b)
    (absM := symAbs Withdrawal.testKeys b)
    (initL := Withdrawal.table (16 * b))
    (absL := Withdrawal.table (16 * b + 12))
    hi (fun c hc => ha c (by omega))
  have e := Withdrawal.allCertified b hb
  unfold Withdrawal.certified at e
  rw [e] at eq
  exact eq

private theorem val_412_12 : ∀ k : Fin 10, Withdrawal.value 412 k.val = Withdrawal.value 12 k.val := by decide +kernel
private theorem val_salt_eq : ∀ k : Fin 10,
    (if 10 + k.val < 14 then Withdrawal.value 412 (10 + k.val) else Withdrawal.value 428 (k.val - 4)) =
    (if k.val < 4 then Withdrawal.value 28 (10 + k.val) else Withdrawal.value 44 (k.val - 4)) := by decide +kernel
private theorem val_init0 : ∀ j : Fin 24, (if j.val = 14 then 0x41530001 else if j.val = 15 then 10 else 0) = Withdrawal.value 0 j.val := by decide +kernel
private theorem val_pad0 : ∀ j : Fin 24, ¬ j.val < 10 → 0 = Withdrawal.value 12 j.val := by decide +kernel
private theorem val_init1 : ∀ j : Fin 24, (if j.val = 14 then 0x41530003 else if j.val = 15 then 22 else 0) = Withdrawal.value 16 j.val := by decide +kernel
private theorem val_11_28 : ∀ k : Fin 10, Withdrawal.value 11 k.val = Withdrawal.value 28 k.val := by decide +kernel
private theorem val_pad1 : ∀ j : Fin 24, ¬ j.val < 14 → 0 = Withdrawal.value 28 j.val := by decide +kernel
private theorem val_27_32 : ∀ j : Fin 24, Withdrawal.value 27 j.val = Withdrawal.value 32 j.val := by decide +kernel
private theorem val_pad2 : ∀ j : Fin 24, ¬ j.val < 6 → (if j.val = 6 then 1000 else if j.val = 7 then 77 else 0) = Withdrawal.value 44 j.val := by decide +kernel
private theorem val_init25 : ∀ j : Fin 24, (if j.val = 14 then 0x41530002 else if j.val = 15 then 20 else 0) = Withdrawal.value 400 j.val := by decide +kernel
private theorem val_28_412 : ∀ k : Fin 4, Withdrawal.value 28 (10 + k.val) = Withdrawal.value 412 (10 + k.val) := by decide +kernel
private theorem val_pad25 : ∀ j : Fin 24, ¬ j.val < 14 → 0 = Withdrawal.value 412 j.val := by decide +kernel
private theorem val_411_416 : ∀ j : Fin 24, Withdrawal.value 411 j.val = Withdrawal.value 416 j.val := by decide +kernel
private theorem val_44_428 : ∀ k : Fin 6, Withdrawal.value 44 k.val = Withdrawal.value 428 k.val := by decide +kernel
private theorem val_pad26 : ∀ j : Fin 24, ¬ j.val < 6 → 0 = Withdrawal.value 428 j.val := by decide +kernel
private theorem val_init30 : ∀ j : Fin 24, (if j.val = 14 then 0x41530003 else if j.val = 15 then 22 else 0) = Withdrawal.value 480 j.val := by decide +kernel
private theorem val_427_492 : ∀ k : Fin 4, Withdrawal.value 427 (14 + k.val) = Withdrawal.value 492 (10 + k.val) := by decide +kernel
private theorem val_pad30 : ∀ j : Fin 24, ¬ j.val < 14 → 0 = Withdrawal.value 492 j.val := by decide +kernel
private theorem val_491_496 : ∀ j : Fin 24, Withdrawal.value 491 j.val = Withdrawal.value 496 j.val := by decide +kernel
private theorem val_427_508 : ∀ k : Fin 6, Withdrawal.value 427 (18 + k.val) = Withdrawal.value 508 k.val := by decide +kernel
private theorem val_pad31 : ∀ j : Fin 24, ¬ j.val < 6 → (if j.val = 6 then 263 else if j.val = 7 then 77 else 0) = Withdrawal.value 508 j.val := by decide +kernel
private theorem val_init33 : ∀ j : Fin 24, (if j.val = 23 then 0x41531005 else 0) = Withdrawal.value 528 j.val := by decide +kernel
private theorem val_507_540 : ∀ k : Fin 10, Withdrawal.value 507 k.val = Withdrawal.value 540 k.val := by decide +kernel
private theorem val_pad33 : ∀ j : Fin 24, ¬ j.val < 10 → 0 = Withdrawal.value 540 j.val := by decide +kernel
private theorem val_43_9_nz : Withdrawal.value 43 9 ≠ 0 ∧ Withdrawal.value 43 9 < p := by decide +kernel
private theorem val_507_9_nz : Withdrawal.value 507 9 ≠ 0 ∧ Withdrawal.value 507 9 < p := by decide +kernel
private theorem val_pay_anchor : ∀ k : Fin 10, Withdrawal.row Withdrawal.table 907 k.val = Withdrawal.pay.anchor k := by decide +kernel
private theorem val_pay_nf : ∀ k : Fin 10, Withdrawal.row Withdrawal.table 427 k.val = Withdrawal.pay.nullifier k := by decide +kernel
private theorem val_pay_ch : ∀ k : Fin 10, Withdrawal.row Withdrawal.table 507 k.val = Withdrawal.pay.change k := by decide +kernel
private theorem val_pay_nr : ∀ k : Fin 10, Withdrawal.row Withdrawal.table 859 k.val = Withdrawal.pay.nextRoot k := by decide +kernel
private theorem val_pay_a1 : ∀ k : Fin 10, Withdrawal.row Withdrawal.table 555 k.val = Withdrawal.pay.after 1 k := by decide +kernel
private theorem val_pay_a2 : ∀ k : Fin 10, Withdrawal.pay.frontier 2 k = Withdrawal.pay.after 2 k := by decide +kernel
private theorem kind_inc0 : ∀ m : Fin 24, (Pin3.edge ⟨61 + 3 * m.val, by omega⟩).kind = 0 := by decide +kernel
private theorem kind_inc1 : ∀ m : Fin 24, (Pin3.edge ⟨61 + 3 * m.val + 1, by omega⟩).kind = 0 := by decide +kernel
private theorem kind_inc2 : ∀ m : Fin 24, (Pin3.edge ⟨61 + 3 * m.val + 2, by omega⟩).kind = 0 := by decide +kernel

private theorem testKeys_sk (i : Fin 10) :
    symSk Withdrawal.testKeys i = Withdrawal.row Withdrawal.table 12 i.val := by
  have h : symSk Withdrawal.testKeys i = Withdrawal.row Withdrawal.table 412 i.val := by
    unfold symSk Withdrawal.testKeys V2.Redirect2.keyPart opening V2.Redirect.word Withdrawal.wTraceLog
    simp [i.isLt, show i.val < 14 by omega, Nat.mod_eq_of_lt (show i.val < 27 by omega)]
    rw [Withdrawal.atBoundary Withdrawal.table Withdrawal.allCertified (by unfold Withdrawal.boundary; decide) (by omega)]
  exact h.trans (row_eq_of_val (val_412_12 i))

private theorem testKeys_salt (i : Fin 10) :
    frozenSalt i =
      if i.val < 4 then Withdrawal.row Withdrawal.table 28 (10 + i.val)
      else Withdrawal.row Withdrawal.table 44 (i.val - 4) := by
  have h : frozenSalt i =
      if 10 + i.val < 14 then Withdrawal.row Withdrawal.table 412 (10 + i.val)
      else Withdrawal.row Withdrawal.table 428 (i.val - 4) := by
    unfold frozenSalt Withdrawal.schedule opening V2.Redirect.word Withdrawal.wTraceLog
    dsimp only
    by_cases h4 : i.val < 4
    · have h14 : 10 + i.val < 14 := by omega
      simp only [h14, ↓reduceIte, Equiv.apply_symm_apply, Nat.mod_eq_of_lt (show 412 < 1024 by decide),
        show (412 : ℕ) ≠ 1023 by decide, Nat.mod_eq_of_lt (show 10 + i.val < 27 by omega)]
      exact Withdrawal.atBoundary Withdrawal.table Withdrawal.allCertified
        (by unfold Withdrawal.boundary; decide) (by omega)
    · have h14 : ¬ 10 + i.val < 14 := by omega
      simp only [h14, ↓reduceIte, Equiv.apply_symm_apply, Nat.mod_eq_of_lt (show 428 < 1024 by decide),
        show (428 : ℕ) ≠ 1023 by decide, show 10 + i.val - 14 = i.val - 4 by omega,
        Nat.mod_eq_of_lt (show i.val - 4 < 27 by omega)]
      exact Withdrawal.atBoundary Withdrawal.table Withdrawal.allCertified
        (by unfold Withdrawal.boundary; decide) (by omega)
  rw [h]
  have hs := congrArg (fun n : ℕ => (n : M)) (val_salt_eq i)
  simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using hs

section FrozenAgreement
attribute [local irreducible] Withdrawal.table Withdrawal.wTraceLog

private theorem testKeys_own (i : Fin 10) :
    symOwn Withdrawal.testKeys i = Withdrawal.row Withdrawal.table 11 i.val := by
  rw [← symOut_b0 Withdrawal.testKeys i]
  apply sym_block_eq_table 0 (by decide)
  · intro c hc
    have h := congrArg (fun n : ℕ => (n : M)) (val_init0 ⟨c, hc⟩)
    unfold symInit domInit
    simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · intro c hc
    unfold symAbs pad10; simp only [↓reduceIte]
    by_cases h10 : c < 10
    · rw [ite_eq_left h10, fin10_of_lt h10, testKeys_sk ⟨c, h10⟩]
    · rw [ite_eq_right h10]
      exact congrArg (fun n : ℕ => (n : M)) (val_pad0 ⟨c, hc⟩ h10)
  · exact by omega

private theorem testKeys_inMid (c : ℕ) (hc : c < 24) :
    symInMid Withdrawal.testKeys c = Withdrawal.row Withdrawal.table 27 c := by
  rw [← symOut_b1 Withdrawal.testKeys]
  apply sym_block_eq_table 1 (by decide)
  · intro j hj
    have h := congrArg (fun n : ℕ => (n : M)) (val_init1 ⟨j, hj⟩)
    unfold symInit domInit
    simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · intro j hj
    unfold symAbs noteAbs1; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    by_cases h10 : j < 10
    · rw [ite_eq_left h10, fin10_of_lt h10, testKeys_own ⟨j, h10⟩]
      exact row_eq_of_val (val_11_28 ⟨j, h10⟩)
    · rw [ite_eq_right h10]
      by_cases h14 : j < 14
      · rw [ite_eq_left h14, fin10_of_lt (show j - 10 < 10 by omega), testKeys_salt ⟨j - 10, by omega⟩]
        simp [show j - 10 < 4 by omega, show 10 + (j - 10) = j by omega]
      · rw [ite_eq_right h14]
        exact congrArg (fun n : ℕ => (n : M)) (val_pad1 ⟨j, hj⟩ h14)
  · exact hc

private theorem testKeys_inCm (i : Fin 10) :
    symInCm Withdrawal.testKeys i = Withdrawal.row Withdrawal.table 43 i.val := by
  rw [← symOut_b2 Withdrawal.testKeys i]
  apply sym_block_eq_table 2 (by decide)
  · intro j hj
    unfold symInit; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact (testKeys_inMid j hj).trans (row_eq_of_val (val_27_32 ⟨j, hj⟩))
  · intro j hj
    unfold symAbs noteAbs2
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    by_cases h6 : j < 6
    · rw [ite_eq_left h6, fin10_of_lt (show j + 4 < 10 by omega), testKeys_salt ⟨j + 4, by omega⟩]
      simp [show ¬ (j + 4 < 4) by omega, show j + 4 - 4 = j by omega]
    · rw [ite_eq_right h6]
      have h := congrArg (fun n : ℕ => (n : M)) (val_pad2 ⟨j, hj⟩ h6)
      simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · exact by omega

private theorem testKeys_nfMid (c : ℕ) (hc : c < 24) :
    symNfMid Withdrawal.testKeys c = Withdrawal.row Withdrawal.table 411 c := by
  rw [← symOut_b25 Withdrawal.testKeys]
  apply sym_block_eq_table 25 (by decide)
  · intro j hj
    rw [symInit_b25]; unfold domInit
    have h := congrArg (fun n : ℕ => (n : M)) (val_init25 ⟨j, hj⟩)
    simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · intro j hj
    rw [symAbs_b25]; unfold nfAbs1
    by_cases h10 : j < 10
    · rw [ite_eq_left h10, fin10_of_lt h10, testKeys_sk ⟨j, h10⟩]
      exact (row_eq_of_val (val_412_12 ⟨j, h10⟩)).symm
    · rw [ite_eq_right h10]
      by_cases h14 : j < 14
      · rw [ite_eq_left h14, fin10_of_lt (show j - 10 < 10 by omega), testKeys_salt ⟨j - 10, by omega⟩]
        simp only [show j - 10 < 4 by omega, ↓reduceIte]
        have h := row_eq_of_val (val_28_412 ⟨j - 10, by omega⟩)
        simpa [show 10 + (j - 10) = j by omega] using h
      · rw [ite_eq_right h14]
        exact congrArg (fun n : ℕ => (n : M)) (val_pad25 ⟨j, hj⟩ h14)
  · exact hc

private theorem testKeys_nfFull (c : ℕ) (hc : c < 24) :
    symNfFull Withdrawal.testKeys c = Withdrawal.row Withdrawal.table 427 c := by
  rw [← symOut_b26 Withdrawal.testKeys]
  apply sym_block_eq_table 26 (by decide)
  · intro j hj
    rw [symInit_b26]
    exact (testKeys_nfMid j hj).trans (row_eq_of_val (val_411_416 ⟨j, hj⟩))
  · intro j hj
    rw [symAbs_b26]; unfold nfAbs2
    by_cases h6 : j < 6
    · rw [ite_eq_left h6, fin10_of_lt (show j + 4 < 10 by omega), testKeys_salt ⟨j + 4, by omega⟩]
      simp only [show ¬ (j + 4 < 4) by omega, ↓reduceIte, show j + 4 - 4 = j by omega]
      exact row_eq_of_val (val_44_428 ⟨j, h6⟩)
    · rw [ite_eq_right h6]
      exact congrArg (fun n : ℕ => (n : M)) (val_pad26 ⟨j, hj⟩ h6)
  · exact hc

private theorem testKeys_chMid (c : ℕ) (hc : c < 24) :
    symChMid Withdrawal.testKeys c = Withdrawal.row Withdrawal.table 491 c := by
  rw [← symOut_b30 Withdrawal.testKeys]
  apply sym_block_eq_table 30 (by decide)
  · intro j hj
    rw [symInit_b30]; unfold domInit
    have h := congrArg (fun n : ℕ => (n : M)) (val_init30 ⟨j, hj⟩)
    simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · intro j hj
    rw [symAbs_b30]; unfold noteAbs1 symChangeSalt v2FaerieSaltSpec
    by_cases h10 : j < 10
    · rw [ite_eq_left h10, fin10_of_lt h10]; rfl
    · rw [ite_eq_right h10]
      by_cases h14 : j < 14
      · rw [ite_eq_left h14, fin10_of_lt (show j - 10 < 10 by omega)]
        change symNfFull Withdrawal.testKeys (14 + (j - 10)) = Withdrawal.row Withdrawal.table 492 j
        rw [testKeys_nfFull (14 + (j - 10)) (by omega)]
        have h := row_eq_of_val (val_427_492 ⟨j - 10, by omega⟩)
        simpa [show 10 + (j - 10) = j by omega] using h
      · rw [ite_eq_right h14]
        exact congrArg (fun n : ℕ => (n : M)) (val_pad30 ⟨j, hj⟩ h14)
  · exact hc

private theorem testKeys_chCm (i : Fin 10) :
    symChCm Withdrawal.testKeys i = Withdrawal.row Withdrawal.table 507 i.val := by
  rw [← symOut_b31 Withdrawal.testKeys i]
  apply sym_block_eq_table 31 (by decide)
  · intro j hj
    rw [symInit_b31]
    exact (testKeys_chMid j hj).trans (row_eq_of_val (val_491_496 ⟨j, hj⟩))
  · intro j hj
    rw [symAbs_b31]; unfold noteAbs2 symChangeSalt v2FaerieSaltSpec
    by_cases h6 : j < 6
    · rw [ite_eq_left h6, fin10_of_lt (show j + 4 < 10 by omega)]
      change symNfFull Withdrawal.testKeys (14 + (j + 4)) = Withdrawal.row Withdrawal.table 508 j
      rw [testKeys_nfFull (14 + (j + 4)) (by omega)]
      have h := row_eq_of_val (val_427_508 ⟨j, h6⟩)
      simpa [show 14 + (j + 4) = 18 + j by omega] using h
    · rw [ite_eq_right h6]
      have h := congrArg (fun n : ℕ => (n : M)) (val_pad31 ⟨j, hj⟩ h6)
      simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · exact by omega

private def incPrevBlk (l : ℕ) : ℕ :=
  if l = 0 then 2 else if l - 1 < 21 then 4 + (l - 1) else 54 + (l - 1 - 21)

private theorem testKeys_incCur :
    ∀ l : ℕ, l ≤ 24 →
      ∀ i : Fin 10, symIncCur Withdrawal.testKeys l i =
        Withdrawal.row Withdrawal.table (16 * incPrevBlk l + 11) i.val := by
  intro l
  induction l with
  | zero =>
    intro _ i
    exact testKeys_inCm i
  | succ l ih =>
    intro hl i
    have hl24 : l < 24 := by omega
    let lf : Fin 24 := ⟨l, hl24⟩
    let bCur := if l < 21 then 4 + l else 54 + (l - 21)
    have hbCur_lt : bCur < 57 := by dsimp [bCur]; split_ifs <;> omega
    have hcur := ih (by omega)
    have hb_eq : incPrevBlk (l + 1) = bCur := by unfold incPrevBlk; simp [bCur]
    rw [hb_eq, ← symOut_inc Withdrawal.testKeys lf i]
    have hpath := Withdrawal.allPaths lf
    unfold Withdrawal.pathCheck at hpath
    dsimp only at hpath
    have hsp := edge_inc_spec lf
    obtain ⟨hsr0, hss0, hsw0, hdr0, hds0, _, hsr1, hss1, hsw1, hdr1, hds1, _, hsr2, hss2, hsw2, hdr2, hds2, _⟩ := hsp
    have hL0 := (Withdrawal.allLinks ⟨61 + 3 * lf.val, by omega⟩ (by simp only [Pin3.enabled, kind_inc0 lf])).2.2.2.2.2.2.2
    have hL1 := (Withdrawal.allLinks ⟨61 + 3 * lf.val + 1, by omega⟩ (by simp only [Pin3.enabled, kind_inc1 lf])).2.2.2.2.2.2.2
    have hL2 := (Withdrawal.allLinks ⟨61 + 3 * lf.val + 2, by omega⟩ (by simp only [Pin3.enabled, kind_inc2 lf])).2.2.2.2.2.2.2
    have hrow_prev (k : Fin 10) :
        Withdrawal.value (16 * incPrevBlk l + 11) k.val = Withdrawal.value (913 + 4 * l) (1 + k.val) := by
      have hk := (hL0 ⟨k.val, by rw [hsw0]; exact k.isLt⟩).2.2
      simp only [hsr0, hss0, hdr0, hds0, Nat.zero_add] at hk; exact hk
    have hrow_left (k : Fin 10) :
        Withdrawal.value (914 + 4 * l) k.val = Withdrawal.value (16 * bCur + 12) k.val := by
      have hk := (hL1 ⟨k.val, by rw [hsw1]; exact k.isLt⟩).2.2
      simp only [hsr1, hss1, hdr1, hds1, Nat.zero_add] at hk; exact hk
    have hrow_right (k : Fin 10) :
        Withdrawal.value (914 + 4 * l) (10 + k.val) = Withdrawal.value (16 * bCur) (10 + k.val) := by
      have hk := (hL2 ⟨k.val, by rw [hsw2]; exact k.isLt⟩).2.2
      simp only [hsr2, hss2, hdr2, hds2] at hk; exact hk
    apply sym_block_eq_table bCur hbCur_lt
    · intro c hc
      have hinit_eq : symInit Withdrawal.testKeys bCur c = nodeInit (symIncRight Withdrawal.testKeys lf) c := by
        dsimp only [bCur]
        by_cases h21 : l < 21
        · rw [ite_eq_left h21, symInit_inc_lo Withdrawal.testKeys lf h21]
        · rw [ite_eq_right h21, symInit_inc_hi Withdrawal.testKeys lf h21]
      rw [hinit_eq]; unfold nodeInit
      by_cases h1020 : 10 ≤ c ∧ c < 20
      · rw [ite_eq_left h1020, fin10_of_lt (show c - 10 < 10 by omega)]
        unfold symIncRight
        let kf : Fin 10 := ⟨c - 10, by omega⟩
        change (if frozenPathBits lf then symIncCur Withdrawal.testKeys l else frozenPathSiblings lf) kf =
          (Withdrawal.value (16 * bCur) c : M)
        rw [show c = 10 + kf.val by dsimp [kf]; omega, ← hrow_right kf]
        rcases hpath with ⟨hbit0 | hbit1, hp⟩
        · have hfb : frozenPathBits lf = false := by unfold frozenPathBits; simp [lf, hbit0]
          rw [hfb]; simp only [Bool.false_eq_true, ↓reduceIte]
          unfold frozenPathSiblings; simp [lf, hbit0]
        · have hfb : frozenPathBits lf = true := by unfold frozenPathBits; simp [lf, hbit1]
          rw [hfb]; simp only [↓reduceIte, hcur kf]
          have hpk := hp kf
          rw [hbit1, mul_one, show 913 + 4 * l + 1 = 914 + 4 * l by omega] at hpk
          change (Withdrawal.value (16 * incPrevBlk l + 11) kf.val : M) = (Withdrawal.value (914 + 4 * l) (10 + kf.val) : M)
          rw [hrow_prev kf, show 1 + kf.val = kf.val + 1 by omega, hpk]
      · rw [ite_eq_right h1020]
        have hni := Withdrawal.allInit ⟨bCur, by omega⟩ ⟨c, hc⟩
        have hbnode : Payment.node bCur := by unfold Payment.node; dsimp [bCur]; split_ifs <;> omega
        dsimp only at hni; rw [ite_eq_left hbnode] at hni
        have hval := hni h1020
        change (if c = 23 then (0x41531005 : M) else 0) = (Withdrawal.value (16 * bCur) c : M)
        rw [hval]; split_ifs <;> simp
    · intro c hc
      have habs_eq : symAbs Withdrawal.testKeys bCur c = pad10 (symIncLeft Withdrawal.testKeys lf) c := by
        dsimp only [bCur]
        by_cases h21 : l < 21
        · rw [ite_eq_left h21, symAbs_inc_lo Withdrawal.testKeys lf h21]
        · rw [ite_eq_right h21, symAbs_inc_hi Withdrawal.testKeys lf h21]
      rw [habs_eq]; unfold pad10
      by_cases h10 : c < 10
      · rw [ite_eq_left h10, fin10_of_lt h10]
        unfold symIncLeft
        let kf : Fin 10 := ⟨c, h10⟩
        change (if frozenPathBits lf then frozenPathSiblings lf else symIncCur Withdrawal.testKeys l) kf =
          (Withdrawal.value (16 * bCur + 12) kf.val : M)
        rw [← hrow_left kf]
        rcases hpath with ⟨hbit0 | hbit1, hp⟩
        · have hfb : frozenPathBits lf = false := by unfold frozenPathBits; simp [lf, hbit0]
          rw [hfb]; simp only [Bool.false_eq_true, ↓reduceIte, hcur kf]
          have hpk := hp kf
          rw [hbit0, mul_zero, zero_add, show 913 + 4 * l + 1 = 914 + 4 * l by omega] at hpk
          change (Withdrawal.value (16 * incPrevBlk l + 11) kf.val : M) = (Withdrawal.value (914 + 4 * l) kf.val : M)
          rw [hrow_prev kf, show 1 + kf.val = kf.val + 1 by omega, hpk]
        · have hfb : frozenPathBits lf = true := by unfold frozenPathBits; simp [lf, hbit1]
          rw [hfb]; simp only [↓reduceIte]
          unfold frozenPathSiblings; simp [lf, hbit1]
      · rw [ite_eq_right h10]
        have hpd := Withdrawal.allPads ⟨bCur, hbCur_lt⟩ ⟨c, hc⟩
        dsimp only at hpd
        have hw10 : Withdrawal.width bCur = 10 := by
          unfold Withdrawal.width Payment.fixed Payment.node Withdrawal.stmt
          dsimp [bCur]; split_ifs <;> omega
        have hval := hpd (by rw [hw10]; omega)
        change (0 : M) = (Withdrawal.value (16 * bCur + 12) c : M)
        rw [hval, Nat.cast_zero]
    · exact by omega

private theorem testKeys_leaf (i : Fin 10) :
    symLeaf Withdrawal.testKeys i = Withdrawal.row Withdrawal.table 539 i.val := by
  rw [← symOut_b33 Withdrawal.testKeys i]
  apply sym_block_eq_table 33 (by decide)
  · intro c hc
    rw [symInit_b33]; unfold nodeInit
    have h := congrArg (fun n : ℕ => (n : M)) (val_init33 ⟨c, hc⟩)
    have hne : (if 10 ≤ c ∧ c < 20 then (0 : M) else if c = 23 then (0x41531005 : M) else 0) =
        (if c = 23 then (0x41531005 : M) else 0) := by split_ifs <;> first | omega | rfl
    rw [hne]
    simpa [apply_ite (Nat.cast : ℕ → M), Withdrawal.row, Withdrawal.value] using h
  · intro c hc
    rw [symAbs_b33]; unfold pad10
    by_cases h10 : c < 10
    · rw [ite_eq_left h10, fin10_of_lt h10, testKeys_chCm ⟨c, h10⟩]
      exact row_eq_of_val (val_507_540 ⟨c, h10⟩)
    · rw [ite_eq_right h10]
      exact congrArg (fun n : ℕ => (n : M)) (val_pad33 ⟨c, hc⟩ h10)
  · exact by omega

private theorem testKeys_appCur :
    ∀ j : ℕ, j ≤ 20 →
      ∀ i : Fin 10, symAppCur Withdrawal.testKeys j i =
        Withdrawal.row Withdrawal.table (16 * (33 + j) + 11) i.val := by
  intro j
  induction j with
  | zero =>
    intro _ i
    exact testKeys_leaf i
  | succ j ih =>
    intro hj i
    have hj20 : j < 20 := by omega
    let jf : Fin 20 := ⟨j, hj20⟩
    have hcur := ih (by omega)
    rw [show 33 + (j + 1) = 34 + j by omega, ← symOut_app Withdrawal.testKeys jf i]
    have hsp := edge_app_spec jf
    obtain ⟨hk3, hlv3, hsr3, hss3, hsw3, hdr3, hds3, _, hk4, hlv4, hsr4, hss4, hsw4, hdr4, hds4, _⟩ := hsp
    have hlv := Withdrawal.levelChecked jf
    apply sym_block_eq_table (34 + j) (by omega)
    · intro c hc
      rw [symInit_app Withdrawal.testKeys jf]
      by_cases h1020 : 10 ≤ c ∧ c < 20
      · let kf : Fin 10 := ⟨c - 10, by omega⟩
        by_cases hbit : (5 : ℕ).testBit j = true
        · rw [ite_eq_left hbit]; unfold nodeInit
          rw [ite_eq_left h1020, fin10_of_lt (show c - 10 < 10 by omega), hcur kf]
          have hL4 := (Withdrawal.allLinks ⟨22 + 2 * jf.val, by omega⟩ (by
            simp only [Pin3.enabled, hk4, hlv4]; exact hbit)).2.2.2.2.2.2.2
          have hk := (hL4 ⟨kf.val, by rw [hsw4]; exact kf.isLt⟩).2.2
          simp only [hsr4, hss4, hdr4, hds4, Nat.zero_add] at hk
          change (Withdrawal.value (16 * (33 + j) + 11) kf.val : M) = (Withdrawal.value (16 * (34 + j)) c : M)
          rw [show c = 10 + kf.val by dsimp [kf]; omega, hk]
        · rw [ite_eq_right hbit]; unfold nodeInit
          rw [ite_eq_left h1020, fin10_of_lt (show c - 10 < 10 by omega)]
          have hlk := hlv kf; rw [ite_eq_right hbit] at hlk
          change Payment.emptyAt j kf = (Withdrawal.value (16 * (34 + j)) c : M)
          rw [show c = 10 + kf.val by dsimp [kf]; omega, hlk]; rfl
      · have hni := Withdrawal.allInit ⟨34 + j, by omega⟩ ⟨c, hc⟩
        have hbnode : Payment.node (34 + j) := by unfold Payment.node; omega
        dsimp only at hni; rw [ite_eq_left hbnode] at hni
        have hval := hni h1020
        split_ifs
        all_goals
          unfold nodeInit; rw [ite_eq_right h1020]
          change (if c = 23 then (0x41531005 : M) else 0) = (Withdrawal.value (16 * (34 + j)) c : M)
          rw [hval]; split_ifs <;> simp
    · intro c hc
      rw [symAbs_app Withdrawal.testKeys jf]
      by_cases h10 : c < 10
      · let kf : Fin 10 := ⟨c, h10⟩
        by_cases hbit : (5 : ℕ).testBit j = true
        · rw [ite_eq_left hbit]; unfold pad10; rw [ite_eq_left h10, fin10_of_lt h10]
          have hlk := hlv kf; rw [ite_eq_left hbit] at hlk; exact hlk.symm
        · rw [ite_eq_right hbit]; unfold pad10; rw [ite_eq_left h10, fin10_of_lt h10, hcur kf]
          have hbitF : (5 : ℕ).testBit j = false := Bool.eq_false_iff.mpr hbit
          have hL3 := (Withdrawal.allLinks ⟨21 + 2 * jf.val, by omega⟩ (by
            simp only [Pin3.enabled, hk3, hlv3]; change (!Nat.testBit 5 j) = true; rw [hbitF]; rfl)).2.2.2.2.2.2.2
          have hk := (hL3 ⟨kf.val, by rw [hsw3]; exact kf.isLt⟩).2.2
          simp only [hsr3, hss3, hdr3, hds3, Nat.zero_add] at hk
          change (Withdrawal.value (16 * (33 + j) + 11) kf.val : M) = (Withdrawal.value (16 * (34 + j) + 12) kf.val : M)
          rw [hk]
      · have hpd := Withdrawal.allPads ⟨34 + j, by omega⟩ ⟨c, hc⟩
        dsimp only at hpd
        have hw10 : Withdrawal.width (34 + j) = 10 := by
          unfold Withdrawal.width Payment.fixed Payment.node Withdrawal.stmt
          split_ifs <;> omega
        have hval := hpd (by rw [hw10]; omega)
        split_ifs <;> (unfold pad10; rw [ite_eq_right h10]; change (0 : M) = (Withdrawal.value (16 * (34 + j) + 12) c : M); rw [hval, Nat.cast_zero])
    · exact by omega

theorem sentinelGood_testKeys : sentinelGood withdrawalSchedule Withdrawal.testKeys := by
  intro l; fin_cases l
  refine ⟨?_, ?_, fun h => absurd h (by decide)⟩
  · change symInCm Withdrawal.testKeys ⟨9, by decide⟩ ≠ 0
    rw [testKeys_inCm ⟨9, by decide⟩]
    intro h0
    change (Withdrawal.value 43 9 : M) = 0 at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt val_43_9_nz.2, ZMod.val_zero] at hval
    exact val_43_9_nz.1 hval
  · change symChCm Withdrawal.testKeys ⟨9, by decide⟩ ≠ 0
    rw [testKeys_chCm ⟨9, by decide⟩]
    intro h0
    change (Withdrawal.value 507 9 : M) = 0 at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt val_507_9_nz.2, ZMod.val_zero] at hval
    exact val_507_9_nz.1 hval

theorem payOf_publishPin3_testKeys :
    payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.pay := by
  have hanchor : (publishPin3 withdrawalSchedule Withdrawal.testKeys).anchor 0 = Withdrawal.pay.anchor := by
    funext i
    change symIncCur Withdrawal.testKeys 24 i = Withdrawal.pay.anchor i
    rw [testKeys_incCur 24 (by decide) i]
    exact val_pay_anchor i
  have hnf : (publishPin3 withdrawalSchedule Withdrawal.testKeys).serial 0 = Withdrawal.pay.nullifier := by
    funext i
    change nf (input withdrawalSchedule.base Withdrawal.testKeys 0) i = Withdrawal.pay.nullifier i
    rw [← joinInput_eq_input withdrawalSchedule.base Withdrawal.testKeys 0]
    change symNfFull Withdrawal.testKeys i.val = Withdrawal.pay.nullifier i
    rw [testKeys_nfFull i.val (by omega)]
    exact val_pay_nf i
  have hch : (publishPin3 withdrawalSchedule Withdrawal.testKeys).change 0 = Withdrawal.pay.change := by
    funext i
    change symChCm Withdrawal.testKeys i = Withdrawal.pay.change i
    rw [testKeys_chCm i]
    exact val_pay_ch i
  have hrec0 : schedRecipientCommitment withdrawalSchedule Withdrawal.testKeys 0 = fun _ => 0 := rfl
  have hnext : (publishPin3 withdrawalSchedule Withdrawal.testKeys).nextRoot 0 = Withdrawal.pay.nextRoot := by
    funext i
    change appendLevel 5 Withdrawal.pay.frontier
      (appendLeaf false (schedRecipientCommitment withdrawalSchedule Withdrawal.testKeys 0)
        (symChCm Withdrawal.testKeys)) 20 i = Withdrawal.pay.nextRoot i
    rw [hrec0]
    change symAppCur Withdrawal.testKeys 20 i = Withdrawal.pay.nextRoot i
    rw [testKeys_appCur 20 (by decide) i]
    exact val_pay_nr i
  have hafter : (payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys)).after = Withdrawal.pay.after := by
    funext j i
    unfold payOf; dsimp only
    by_cases h1 : j = 1
    · subst h1; rw [ite_eq_left rfl]
      have hcarry5 : carryOf 5 = 1 := by decide
      change appendAfter 5 Withdrawal.pay.frontier
        (appendLeaf false (schedRecipientCommitment withdrawalSchedule Withdrawal.testKeys 0)
          (symChCm Withdrawal.testKeys)) 1 i = Withdrawal.pay.after 1 i
      rw [hrec0]; unfold appendAfter; rw [hcarry5]; simp only [and_self]
      change symAppCur Withdrawal.testKeys 1 i = Withdrawal.pay.after 1 i
      rw [testKeys_appCur 1 (by decide) i]
      exact val_pay_a1 i
    · rw [ite_eq_right h1]
      by_cases h2 : j = 2
      · subst h2; rw [ite_eq_left rfl]; exact val_pay_a2 i
      · rw [ite_eq_right h2]
        have hpay := Withdrawal.publicValid
        by_cases hj20 : j < 20
        · have hbit : (6 : ℕ).testBit j = false := by
            have : ∀ k : Fin 20, k.val ≠ 1 → k.val ≠ 2 → (6 : ℕ).testBit k.val = false := by decide
            exact this ⟨j, hj20⟩ h1 h2
          exact (congrFun (hpay.2.2.2.2.2 j hj20 hbit) i).symm
        · unfold Withdrawal.pay; simp [h1, h2]
  have hrec : (fun _ : Fin 10 => (0 : M)) = Withdrawal.pay.recipient := by
    funext i; fin_cases i <;> decide
  have hst : (payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys)).toStatement = Withdrawal.pay.toStatement := by
    cases hps : Withdrawal.pay.toStatement with
    | mk tr ass fee amt anc nul rec chg nr idx fr aft =>
      have hanc' : (publishPin3 withdrawalSchedule Withdrawal.testKeys).anchor 0 = anc := by simpa [hps] using hanchor
      have hnf' : (publishPin3 withdrawalSchedule Withdrawal.testKeys).serial 0 = nul := by simpa [hps] using hnf
      have hrec' : (fun _ : Fin 10 => (0 : M)) = rec := by simpa [hps] using hrec
      have hch' : (publishPin3 withdrawalSchedule Withdrawal.testKeys).change 0 = chg := by simpa [hps] using hch
      have hnr' : (publishPin3 withdrawalSchedule Withdrawal.testKeys).nextRoot 0 = nr := by simpa [hps] using hnext
      have haft' : (payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys)).after = aft := by simpa [hps] using hafter
      have htr : false = tr := by have := congrArg Payment.Statement.transfer hps; simpa [Withdrawal.pay] using this
      have hass : (77 : M) = ass := by have := congrArg Payment.Statement.asset hps; simpa [Withdrawal.pay] using this
      have hfee : (37 : M) = fee := by have := congrArg Payment.Statement.fee hps; simpa [Withdrawal.pay] using this
      have hamt : (700 : M) = amt := by have := congrArg Payment.Statement.amount hps; simpa [Withdrawal.pay] using this
      have hidx : (5 : ℕ) = idx := by have := congrArg Payment.Statement.appendIndex hps; simpa [Withdrawal.pay] using this
      have hfr : Withdrawal.pay.frontier = fr := by have := congrArg Payment.Statement.frontier hps; simpa [Withdrawal.pay] using this
      unfold payOf; dsimp only
      rw [← htr, ← hass, ← hfee, ← hamt, ← hanc', ← hnf', ← hrec', ← hch', ← hnr', ← hidx, ← hfr, ← haft']
      rfl
  cases hp : Withdrawal.pay with
  | mk st pool domain payout destination livePool liveDomain seq next cur =>
    have hst' : (payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys)).toStatement = st := by simpa [hp] using hst
    have hseq : (5 : ℕ) = seq := by have := congrArg Payment.Public.sequenceNumber hp; simpa [Withdrawal.pay] using this
    have hnxt : (6 : ℕ) = next := by have := congrArg Payment.Public.next hp; simpa [Withdrawal.pay] using this
    cases hq : payOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) with
    | mk st2 pool2 domain2 payout2 destination2 livePool2 liveDomain2 seq2 next2 cur2 =>
      have hst2 : st2 = st := by simpa [hq] using hst'
      have hpool : pool2 = pool := by have := congrArg Payment.Public.pool hq; simpa [payOf, hp] using this.symm
      have hdom : domain2 = domain := by have := congrArg Payment.Public.domain hq; simpa [payOf, hp] using this.symm
      have hpo : payout2 = payout := by have := congrArg Payment.Public.payout hq; simpa [payOf, hp] using this.symm
      have hdst : destination2 = destination := by have := congrArg Payment.Public.destination hq; simpa [payOf, hp] using this.symm
      have hlp : livePool2 = livePool := by have := congrArg Payment.Public.livePool hq; simpa [payOf, hp] using this.symm
      have hld : liveDomain2 = liveDomain := by have := congrArg Payment.Public.liveDomain hq; simpa [payOf, hp] using this.symm
      have hsq : seq2 = seq := by have := congrArg Payment.Public.sequenceNumber hq; rw [← hseq]; simpa [payOf] using this.symm
      have hnx : next2 = next := by have := congrArg Payment.Public.next hq; rw [← hnxt]; simpa [payOf] using this.symm
      have hcr : cur2 = cur := by have := congrArg Payment.Public.current hq; simpa [payOf, hp] using this.symm
      subst hst2 hpool hdom hpo hdst hlp hld hsq hnx hcr
      rfl

theorem requestOf_publishPin3_testKeys :
    requestOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.request := by
  unfold requestOf Withdrawal.request
  congr 1
  exact payOf_publishPin3_testKeys

theorem familyOf_publishPin3_testKeys :
    familyOf (publishPin3 withdrawalSchedule Withdrawal.testKeys) = Withdrawal.family := by
  funext u
  exact requestOf_publishPin3_testKeys

end FrozenAgreement

#print axioms sentinelGood_testKeys
#print axioms payOf_publishPin3_testKeys
#print axioms requestOf_publishPin3_testKeys
#print axioms familyOf_publishPin3_testKeys
end V2Model.Model5.ParametricWithdrawal
