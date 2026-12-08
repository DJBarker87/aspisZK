import R2LBridgeGuard3Column
import R2LBridgeGuard3Reduce

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def scheduledW (pivots columns : Fin 1272 → Fin 1272 → FieldInstance54.M31) (d : Fin 1272) :
    Fin 1272 → FieldInstance54.M31 :=
  (List.finRange d.val).foldl (fun v (p : Fin d.val) =>
    fun j => if p.val ≤ j.val then v j - v ⟨p.val, by omega⟩ * pivots ⟨p.val, by omega⟩ j else v j)
    (columns d)

theorem scheduledW_congr (pivots1 pivots2 columns : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (d : Fin 1272) (h : ∀ p : Fin 1272, p.val < d.val → pivots1 p = pivots2 p) :
    scheduledW pivots1 columns d = scheduledW pivots2 columns d := by
  unfold scheduledW
  apply foldl_congr_eq
  intro v p _
  funext j
  by_cases hle : p.val ≤ j.val
  · rw [if_pos hle, if_pos hle, h ⟨p.val, by omega⟩ p.isLt]
  · rw [if_neg hle, if_neg hle]

def scheduledPrefixOk (columns pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31) (m : Nat) : Prop :=
  ∀ d : Fin 1272, d.val < m →
    let w := scheduledW pivots columns d
    w d ≠ 0 ∧ pivots d = fun j => if d.val ≤ j.val then (w d)⁻¹ * w j else w j

theorem scheduledPrefixOk_unique (columns pivots1 pivots2 : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (m : Nat) (h1 : scheduledPrefixOk columns pivots1 m) (h2 : scheduledPrefixOk columns pivots2 m) :
    ∀ d : Fin 1272, d.val < m → pivots1 d = pivots2 d := by
  intro d hd
  have aux : ∀ n (hn : n < 1272), n < m → pivots1 ⟨n, hn⟩ = pivots2 ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hm
      have hw : scheduledW pivots1 columns ⟨n, hn⟩ = scheduledW pivots2 columns ⟨n, hn⟩ :=
        scheduledW_congr pivots1 pivots2 columns ⟨n, hn⟩ (fun p hp => ih p.val hp p.isLt (Nat.lt_trans hp hm))
      rw [(h1 ⟨n, hn⟩ hm).2, (h2 ⟨n, hn⟩ hm).2, hw]
  exact aux d.val d.isLt hd

theorem scheduledPrefixOk_not_chart (columns pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (m : Nat) (hm : m < 1272) (hpref : scheduledPrefixOk columns pivots m)
    (hzero : scheduledW pivots columns ⟨m, hm⟩ ⟨m, hm⟩ = 0) :
    ¬ PTOP.EndLink.scheduledChart columns := by
  rintro ⟨pivots', h'⟩
  have hpref' : scheduledPrefixOk columns pivots' m := fun d _ => h' d
  have heq := scheduledPrefixOk_unique columns pivots pivots' m hpref hpref'
  have hw := scheduledW_congr pivots pivots' columns ⟨m, hm⟩ heq
  have h1 : scheduledW pivots' columns ⟨m, hm⟩ ⟨m, hm⟩ ≠ 0 := (h' ⟨m, hm⟩).1
  exact h1 (by rw [← hw]; exact hzero)

theorem scheduledPrefix_zeros (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (start len : Nat) (h : start + len ≤ 1272)
    (hdiag : ∀ p : Fin 1272, start ≤ p.val → p.val < start + len → pivots p p = 1)
    (v : Fin 1272 → FieldInstance54.M31) (k : Fin 1272) (hk1 : start ≤ k.val) (hk2 : k.val < start + len) :
    scheduledPrefix pivots v start len h k = 0 := by
  induction len generalizing start v with
  | zero => omega
  | succ len ih =>
    unfold scheduledPrefix
    by_cases hks : k.val = start
    · have hstep0 : scheduledStep pivots v start (by omega) k = 0 := by
        unfold scheduledStep
        have hkeq : k = ⟨start, by omega⟩ := Fin.ext hks
        rw [if_pos (by omega)]
        rw [show pivots ⟨start, by omega⟩ k = 1 from
          (congrArg (pivots ⟨start, by omega⟩) hkeq).trans (hdiag ⟨start, by omega⟩ (le_refl _) (by omega))]
        rw [show v k = v ⟨start, by omega⟩ from congrArg v hkeq, mul_one, sub_self]
      have hpres : ∀ (s l : Nat) (hsl : s + l ≤ 1272) (w : Fin 1272 → FieldInstance54.M31),
          k.val < s → scheduledPrefix pivots w s l hsl k = w k := by
        intro s l
        induction l generalizing s with
        | zero => intro _ _ _; rfl
        | succ l ihl =>
          intro hsl w hlt
          unfold scheduledPrefix
          rw [ihl (s + 1) (by omega) _ (by omega)]
          unfold scheduledStep
          rw [if_neg (by omega)]
      rw [hpres (start + 1) len (by omega) _ (by omega), hstep0]
    · exact ih (start + 1) (by omega) (fun p h1 h2 => hdiag p (by omega) (by omega)) _ (by omega) (by omega)

theorem scheduledW_zeros (columns pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (m : Nat) (hpref : scheduledPrefixOk columns pivots m)
    (d : Fin 1272) (hd : d.val = m) (k : Fin 1272) (hk : k.val < m) :
    scheduledW pivots columns d k = 0 := by
  have hdiag : ∀ p : Fin 1272, 0 ≤ p.val → p.val < m → pivots p p = 1 := by
    intro p _ hpm
    obtain ⟨hnz, hpiv⟩ := hpref p hpm
    rw [hpiv]
    dsimp only
    rw [if_pos (le_refl _), inv_mul_cancel₀ hnz]
  unfold scheduledW
  rw [← scheduledPrefix_eq_foldl pivots (columns d) d.val (by omega)]
  exact scheduledPrefix_zeros pivots 0 d.val (by omega)
    (fun p h1 h2 => hdiag p h1 (by omega)) (columns d) k (Nat.zero_le _) (by omega)

theorem coverage_minor_loop_invariant {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (active : Array U16 64#usize)
    (hactive : ∀ (r : Usize) (hr : r.val < 1024),
      ((active[(inactiveWord r).val]! &&&
        U16.wrapping_shl 1#u16 (UScalar.ofNatCore (r.val % 16) (by
          change r.val % 16 < 2 ^ 32; have := Nat.mod_lt r.val (by decide : 0 < 16); omega))) = 0#u16) ↔
        PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨r.val, hr⟩)
    (fuel : Nat) (matrix : CoverageMatrix) (diagonal : prover.GuardBasis) (j : Usize)
    (pivots : Fin 1272 → Fin 1272 → FieldInstance54.M31)
    (hfuel : j.val + fuel = 1272)
    (hpref : scheduledPrefixOk (PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha)) pivots j.val)
    (cmat : ∀ p, p < j.val → ∀ k, k < 1344 → CanonM31 (coverageRead matrix[p]! k))
    (hpiv : ∀ (p : Fin 1272), p.val < j.val → ∀ coord : Fin 1272,
      absM31 (coverageRead matrix[p.val]! coord.val) = pivots p coord)
    (hdiag : j.val % 112 ≠ 0 →
      diagonal.rank.val = j.val % 112 ∧
      ∀ k, k < 112 → diagonal.used[k]! = decide (k < j.val % 112)) :
    ∃ matOut, coverageMinorModel alpha active fuel matrix diagonal j true =
      ok (decide (PTOP.EndLink.scheduledChart
        (PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha))), matOut) := by
  let cols := PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha)
  induction fuel generalizing matrix diagonal j pivots with
  | zero =>
    have hj1272 : j.val = 1272 := by omega
    have hchart : PTOP.EndLink.scheduledChart
        (PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha)) :=
      ⟨pivots, fun d => hpref d (by have := d.isLt; omega)⟩
    refine ⟨matrix, ?_⟩
    simp only [coverageMinorModel, decide_eq_true hchart]
  | succ fuel ih =>
    have hjlt : j.val < 1272 := by omega
    let d : Fin 1272 := ⟨j.val, hjlt⟩
    let block := coverageBlock j
    let localIndex := coverageOffset j
    have hblk : block.val = j.val / 112 := (coverage_block_spec j).2
    have hloc : localIndex.val = j.val % 112 := (coverage_offset_spec j).2
    have hblk_lt : block.val < 12 := by omega
    let n : Usize := if block = 11#usize then 40#usize else 112#usize
    have hn_le : n.val ≤ 112 := by
      dsimp only [n]; split <;> decide
    have hloc_lt_n : localIndex.val < n.val := by
      dsimp only [n]
      by_cases h11 : block = 11#usize
      · have h11v : block.val = 11 := by rw [h11]; rfl
        rw [if_pos h11]; change localIndex.val < 40; omega
      · rw [if_neg h11]; change localIndex.val < 112; omega
    have hloc_lt112 : localIndex.val < 112 := by omega
    let diagonal1 := if localIndex = 0#usize then emptyCoverageBasis else diagonal
    have hdiag1 : diagonal1.rank.val = localIndex.val ∧
        ∀ k, k < 112 → diagonal1.used[k]! = decide (k < localIndex.val) := by
      by_cases hz : localIndex = 0#usize
      · have hzv : localIndex.val = 0 := by rw [hz]; rfl
        simp only [diagonal1, hz, ite_true, emptyCoverageBasis, hzv]
        refine ⟨trivial, fun k hk => ?_⟩
        rw [array_repeat_read 112#usize false k hk]
        simp
      · have hnz : j.val % 112 ≠ 0 := by rw [← hloc]; exact fun h => hz (UScalar.eq_of_val_eq h)
        simp only [diagonal1, hz, ite_false, hloc]
        exact hdiag hnz
    obtain ⟨col, hcol, ccol, ecol, _⟩ := coverage_column_bridge platform payload alpha ca active hactive d
    obtain ⟨col1, hred, ccol1, ered⟩ := coverage_reduce_field platform col matrix j (by omega) ccol cmat pivots hpiv
    have ered_w : ∀ coord : Fin 1272, absM31 (coverageRead col1 coord.val) = scheduledW pivots cols d coord := by
      intro coord
      rw [ered coord]
      unfold scheduledW
      have hfn : (fun i : Fin 1272 => absM31 (coverageRead col i.val)) = cols d := funext ecol
      rw [hfn]
    let row := col1[block.val]!
    let factor := row[localIndex.val]!
    have crow : ∀ k, k < 112 → CanonM31 row[k]! := by
      intro k hk
      have := ccol1 (112 * block.val + k) (by omega)
      simpa only [coverageRead, show (112 * block.val + k) / 112 = block.val by omega,
        show (112 * block.val + k) % 112 = k by omega] using this
    have hfac_eq : factor = coverageRead col1 j.val := by
      simp only [factor, row, coverageRead, hblk, hloc]
    have cfac : CanonM31 factor := crow localIndex.val (by omega)
    have hfac_abs : absM31 factor = scheduledW pivots cols d d := by
      rw [hfac_eq]; exact ered_w d
    have hzeros : ∀ k, k < localIndex.val → row[k]! = aspis_core.field.M31.ZERO := by
      intro k hk
      have hcoord : 112 * block.val + k < 1272 := by omega
      have hltj : 112 * block.val + k < j.val := by omega
      have hz := scheduledW_zeros cols pivots j.val hpref d rfl ⟨112 * block.val + k, hcoord⟩ hltj
      have hread : absM31 row[k]! = 0 := by
        have := ered_w ⟨112 * block.val + k, hcoord⟩
        simpa only [coverageRead, show (112 * block.val + k) / 112 = block.val by omega,
          show (112 * block.val + k) % 112 = k by omega, hz] using this
      exact (canon_absM31_eq_zero_iff row[k]! (crow k (by omega))).mp hread
    have hnext : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
      rw [I2.wrap_add_small platform j 1#usize (by change j.val + 1 < 65536; omega)]; rfl
    by_cases hwnz : scheduledW pivots cols d d ≠ 0
    · have hfnz : factor ≠ aspis_core.field.M31.ZERO :=
        fun h => hwnz (hfac_abs ▸ (canon_absM31_eq_zero_iff factor cfac).mpr h)
      have hunused : diagonal1.used[localIndex.val]! = false := by
        rw [hdiag1.2 localIndex.val (by omega)]; simp
      obtain ⟨norm, hins, hnorm⟩ := guard_insert_at_slot_nonzero platform n localIndex hn_le hloc_lt_n
        diagonal1 row crow hzeros hunused hfnz
      let diag2 : prover.GuardBasis :=
        { columns := diagonal1.columns.set localIndex norm,
          used := diagonal1.used.set localIndex true,
          rank := Usize.wrapping_add diagonal1.rank 1#usize }
      have hrank2 : diag2.rank = Usize.wrapping_add localIndex 1#usize := by
        apply UScalar.eq_of_val_eq
        rw [I2.wrap_add_small platform diagonal1.rank 1#usize (by rw [hdiag1.1]; change localIndex.val + 1 < 65536; omega),
          I2.wrap_add_small platform localIndex 1#usize (by change localIndex.val + 1 < 65536; omega), hdiag1.1]
      have hused2 : diag2.used[localIndex.val]! = true := by
        exact Array.getElem!_Nat_set_eq diagonal1.used localIndex localIndex.val true
          ⟨rfl, by rw [Array.length, diagonal1.used.property]; change localIndex.val < 112; exact hloc_lt112⟩
      obtain ⟨inv, hinv, cinv, einv⟩ : ∃ inv, aspis_core.field.M31.inv factor = ok inv ∧
          CanonM31 inv ∧ absM31 inv = (absM31 factor)⁻¹ := by
        have := guard_pivot_inverse_nonzero row localIndex hloc_lt112 cfac hfnz
        simpa only [guard_pivot_inverse_spec, hloc_lt112, ite_true] using this
      let col2 := col1.set block norm
      have ccol2 : ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (col2[r]!)[k]! := by
        intro r k hr hk
        by_cases hrb : r = block.val
        · have heq : col2[r]! = norm :=
            Array.getElem!_Nat_set_eq col1 block r norm
              ⟨hrb.symm, by rw [Array.length, col1.property]; change r < 12; exact hr⟩
          rw [heq]; exact (hnorm k hk).1
        · have heq : col2[r]! = col1[r]! :=
            Array.getElem!_Nat_set_ne col1 block r norm (Ne.symm hrb)
          rw [heq]
          have := ccol1 (112 * r + k) (by omega)
          simpa only [coverageRead, show (112 * r + k) / 112 = r by omega,
            show (112 * r + k) % 112 = k by omega] using this
      obtain ⟨normalized, htail, htail_post⟩ := guard3_normalize_tail_field platform col2 inv
        (Usize.wrapping_add block 1#usize) ccol2 cinv
      have hblk1 : (Usize.wrapping_add block 1#usize).val = block.val + 1 := by
        rw [I2.wrap_add_small platform block 1#usize (by change block.val + 1 < 65536; omega)]; rfl
      let matrix1 := matrix.set j normalized
      have hact : coverageMinorAction alpha active matrix diagonal j = ok (matrix1, diag2, true) := by
        unfold coverageMinorAction
        dsimp only
        rw [hcol, bind_ok, hred, bind_ok, I2.idx_ok29 col1 block hblk_lt, bind_ok,
          I2.idx_ok29 row localIndex hloc_lt112, bind_ok, guard_index_mut_ok col1 block hblk_lt, bind_ok]
        dsimp! only
        rw [hins, bind_ok]
        dsimp! only
        rw [guard_m31_ne_raw, bind_ok, decide_eq_true hfnz, if_pos rfl,
          I2.idx_ok29 diag2.used localIndex hloc_lt112, bind_ok, hused2, if_pos rfl]
        have hrank2' : Usize.wrapping_add diagonal1.rank 1#usize = Usize.wrapping_add (coverageOffset j) 1#usize := hrank2
        simp only [hrank2', decide_true, bind_ok]
        dsimp! only
        rw [if_pos rfl, hinv, bind_ok, htail, bind_ok,
          guard_update_ok matrix j normalized hjlt, bind_ok]
        simp only [matrix1, diag2, hrank2']
      let pivD : Fin 1272 → FieldInstance54.M31 :=
        fun coord => if d.val ≤ coord.val then (scheduledW pivots cols d d)⁻¹ * scheduledW pivots cols d coord
          else scheduledW pivots cols d coord
      let pivots1 : Fin 1272 → Fin 1272 → FieldInstance54.M31 := Function.update pivots d pivD
      have hdv : d.val = j.val := rfl
      have hpref1 : scheduledPrefixOk cols pivots1 (Usize.wrapping_add j 1#usize).val := by
        intro e he
        rw [hnext] at he
        have hw_eq : scheduledW pivots1 cols e = scheduledW pivots cols e :=
          scheduledW_congr pivots1 pivots cols e (fun p hp => by
            have hne : p ≠ d := fun h => by subst h; omega
            exact Function.update_of_ne hne pivD pivots)
        dsimp only [pivots1]
        rw [hw_eq]
        by_cases hed : e.val < j.val
        · have hne : e ≠ d := fun h => by subst h; omega
          rw [Function.update_of_ne hne pivD pivots]
          exact hpref e hed
        · have heq : e = d := Fin.ext (by omega)
          subst heq
          refine ⟨hwnz, ?_⟩
          exact Function.update_self d pivD pivots
      have cmat1 : ∀ p, p < (Usize.wrapping_add j 1#usize).val → ∀ k, k < 1344 →
          CanonM31 (coverageRead matrix1[p]! k) := by
        intro p hp k hk
        rw [hnext] at hp
        by_cases hpj : p = j.val
        · have heq : matrix1[p]! = normalized :=
            Array.getElem!_Nat_set_eq matrix j p normalized
              ⟨hpj.symm, by rw [Array.length, matrix.property]; change p < 1272; omega⟩
          rw [heq]
          exact (htail_post (k / 112) (k % 112) (by omega) (Nat.mod_lt k (by decide))).1
        · have heq : matrix1[p]! = matrix[p]! :=
            Array.getElem!_Nat_set_ne matrix j p normalized (Ne.symm hpj)
          rw [heq]; exact cmat p (by omega) k hk
      have hpiv1 : ∀ (p : Fin 1272), p.val < (Usize.wrapping_add j 1#usize).val → ∀ coord : Fin 1272,
          absM31 (coverageRead matrix1[p.val]! coord.val) = pivots1 p coord := by
        intro p hp coord
        rw [hnext] at hp
        dsimp only [pivots1]
        by_cases hpj : p.val = j.val
        · have hpd : p = d := Fin.ext hpj
          subst hpd
          have heq : matrix1[d.val]! = normalized :=
            Array.getElem!_Nat_set_eq matrix j d.val normalized
              ⟨rfl, by rw [Array.length, matrix.property]; change j.val < 1272; exact hjlt⟩
          rw [heq, Function.update_self]
          have hpost := (htail_post (coord.val / 112) (coord.val % 112) (by omega) (Nat.mod_lt coord.val (by decide))).2
          unfold coverageRead pivD
          rw [hpost, hblk1]
          by_cases hgt : block.val + 1 ≤ coord.val / 112
          · have hge : d.val ≤ coord.val := by omega
            have hne : coord.val / 112 ≠ block.val := by omega
            have hcol2_eq : col2[coord.val / 112]! = col1[coord.val / 112]! :=
              Array.getElem!_Nat_set_ne col1 block (coord.val / 112) norm hne.symm
            rw [if_pos hgt, if_pos hge, hcol2_eq, einv, hfac_abs, mul_comm]
            have := ered_w coord
            simpa only [coverageRead] using congrArg ((scheduledW pivots cols d d)⁻¹ * ·) this
          · rw [if_neg hgt]
            by_cases heqb : coord.val / 112 = block.val
            · have hcol2_eq : col2[coord.val / 112]! = norm :=
                Array.getElem!_Nat_set_eq col1 block (coord.val / 112) norm
                  ⟨heqb.symm, by rw [Array.length, col1.property]; change coord.val / 112 < 12; omega⟩
              rw [hcol2_eq, (hnorm (coord.val % 112) (Nat.mod_lt coord.val (by decide))).2]
              have hmod_lt_n : coord.val % 112 < n.val := by
                dsimp only [n]
                by_cases h11 : block = 11#usize
                · have h11v : block.val = 11 := by rw [h11]; rfl
                  rw [if_pos h11]; change coord.val % 112 < 40; have := coord.isLt; omega
                · rw [if_neg h11]; exact Nat.mod_lt coord.val (by decide)
              have hge_iff : localIndex.val ≤ coord.val % 112 ↔ d.val ≤ coord.val := by omega
              have hrow_eq : absM31 row[coord.val % 112]! = scheduledW pivots cols d coord := by
                have := ered_w coord
                simpa only [coverageRead, heqb, row] using this
              by_cases hge : d.val ≤ coord.val
              · rw [if_pos ⟨hge_iff.mpr hge, hmod_lt_n⟩, if_pos hge, hrow_eq, hfac_abs]
              · rw [if_neg (fun ⟨h, _⟩ => hge (hge_iff.mp h)), if_neg hge, hrow_eq]
            · have hlt : ¬ d.val ≤ coord.val := by omega
              have hcol2_eq : col2[coord.val / 112]! = col1[coord.val / 112]! :=
                Array.getElem!_Nat_set_ne col1 block (coord.val / 112) norm (Ne.symm heqb)
              rw [if_neg hlt, hcol2_eq]
              exact ered_w coord
        · have hne : p ≠ d := fun h => hpj (congrArg Fin.val h)
          have heq : matrix1[p.val]! = matrix[p.val]! :=
            Array.getElem!_Nat_set_ne matrix j p.val normalized (Ne.symm hpj)
          rw [heq, Function.update_of_ne hne pivD pivots]
          exact hpiv p (by omega) coord
      have hdiag2 : (Usize.wrapping_add j 1#usize).val % 112 ≠ 0 →
          diag2.rank.val = (Usize.wrapping_add j 1#usize).val % 112 ∧
          ∀ k, k < 112 → diag2.used[k]! = decide (k < (Usize.wrapping_add j 1#usize).val % 112) := by
        intro hmodnz
        rw [hnext] at hmodnz ⊢
        have hloc1 : (j.val + 1) % 112 = localIndex.val + 1 := by omega
        rw [hloc1]
        refine ⟨?_, ?_⟩
        · rw [hrank2, I2.wrap_add_small platform localIndex 1#usize (by change localIndex.val + 1 < 65536; omega)]; rfl
        · intro k hk
          by_cases hkl : k = localIndex.val
          · subst hkl; rw [hused2]; simp
          · have heq : diag2.used[k]! = diagonal1.used[k]! :=
              Array.getElem!_Nat_set_ne diagonal1.used localIndex k true (Ne.symm hkl)
            rw [heq, hdiag1.2 k hk]
            by_cases hlt : k < localIndex.val <;> simp [hlt, show k < localIndex.val + 1 ↔ k < localIndex.val by omega]
      obtain ⟨matOut, hrec⟩ := ih matrix1 diag2 (Usize.wrapping_add j 1#usize) pivots1
        (by omega) hpref1 cmat1 hpiv1 hdiag2
      refine ⟨matOut, ?_⟩
      simp only [coverageMinorModel, hjlt, and_self, ite_true, hact, bind_ok]
      dsimp! only
      exact hrec
    · have hwz : scheduledW pivots cols d d = 0 := by by_contra h; exact hwnz h
      have hfz : factor = aspis_core.field.M31.ZERO :=
        (canon_absM31_eq_zero_iff factor cfac).mp (hfac_abs.trans hwz)
      have hunused : ∀ k, localIndex.val ≤ k → k < n.val → diagonal1.used[k]! = false := by
        intro k h1 h2
        rw [hdiag1.2 k (by omega)]
        simp [show ¬ k < localIndex.val by omega]
      obtain ⟨⟨diag2, reduced⟩, hins⟩ := guard_insert_at_slot_zero platform n localIndex hn_le hloc_lt_n
        diagonal1 row crow hzeros hunused
      have hact : coverageMinorAction alpha active matrix diagonal j = ok (matrix, diag2, false) := by
        unfold coverageMinorAction
        dsimp only
        rw [hcol, bind_ok, hred, bind_ok, I2.idx_ok29 col1 block hblk_lt, bind_ok,
          I2.idx_ok29 row localIndex hloc_lt112, bind_ok, guard_index_mut_ok col1 block hblk_lt, bind_ok]
        dsimp! only
        rw [hins, bind_ok]
        dsimp! only
        rw [guard_m31_ne_raw, bind_ok, show row[localIndex.val]! = aspis_core.field.M31.ZERO from hfz]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, bind_ok]
        dsimp! only
        simp only [Bool.false_eq_true, ite_false, bind_ok]
      have hnotchart : ¬ PTOP.EndLink.scheduledChart
          (PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha)) :=
        scheduledPrefixOk_not_chart cols pivots j.val hjlt hpref hwz
      refine ⟨matrix, ?_⟩
      simp only [coverageMinorModel, hjlt, and_self, ite_true, hact, bind_ok, decide_eq_false hnotchart]
      dsimp! only
      cases fuel <;> simp only [coverageMinorModel, Bool.false_eq_true, and_false, ite_false]

theorem coverage_minor_bridge {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (active : Array U16 64#usize)
    (hactive : ∀ (r : Usize) (hr : r.val < 1024),
      ((active[(inactiveWord r).val]! &&&
        U16.wrapping_shl 1#u16 (UScalar.ofNatCore (r.val % 16) (by
          change r.val % 16 < 2 ^ 32; have := Nat.mod_lt r.val (by decide : 0 < 16); omega))) = 0#u16) ↔
        PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨r.val, hr⟩) :
    ∃ matOut, coverageMinorModel alpha active 1272 zeroCoverageMatrix emptyCoverageBasis 0#usize true =
      ok (decide (PTOP.EndLink.scheduledChart
        (PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha))), matOut) :=
  coverage_minor_loop_invariant platform payload alpha ca active hactive 1272
    zeroCoverageMatrix emptyCoverageBasis 0#usize (fun _ _ => 0)
    (by change 0 + 1272 = 1272; rfl)
    (fun d hd => by change d.val < 0 at hd; omega)
    (fun p hp => by change p < 0 at hp; omega)
    (fun p hp => by change p.val < 0 at hp; omega)
    (fun h => absurd rfl h)

#print axioms coverage_minor_loop_invariant
#print axioms coverage_minor_bridge
end PTOP.R2L.C
end
