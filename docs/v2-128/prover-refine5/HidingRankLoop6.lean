import HidingElimRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ZK3.Concrete V2.ZK3.StrictRank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem bind_ok' {α β : Type} (x : α) (f : α → Result β) :
    (do let a ← Result.ok x; f a) = f x := bind_ok x f

private theorem let_triple_eq {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → δ) :
    (let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem let_pair_eq {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

private theorem array_to_slice_mut_val {α : Type} {n : Usize} (a : Array α n) :
    (Array.to_slice_mut a).1.val = a.val := by
  simp [Array.to_slice_mut]

private theorem array_to_slice_mut_back_val {α : Type} {n : Usize} (a : Array α n) (sl : Slice α)
    (h : sl.val.length = n.val) :
    ((Array.to_slice_mut a).2 sl).val = sl.val := by
  simp [Array.to_slice_mut, Array.from_slice, h]

theorem ranks_joint_g_loop6_refines (p : Points)
    (relation_weights : Slice Quintic) (hrw_len : relation_weights.val.length = 1024)
    (hrw_c : ∀ j (hj : j < relation_weights.val.length), CanonF (relation_weights.val[j]'hj))
    (hrw_v : ∀ j : Fin 1024,
      algebraMap F G (absF (relation_weights.val[j.val]'(by omega))) = dualWeight p j.val)
    (g_ext : Array Decic 3#usize)
    (hg_c : ∀ k : Fin 3, CanonG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)))
    (hg_v : ∀ k : Fin 3, absG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt)) = p.g k)
    (alpha : Array Decic 2#usize)
    (ha0 : absG (alpha.val[0]'(by rw [alpha.property]; decide)) = p.alpha)
    (pa : Array Decic 4#usize)
    (hpa_c : ∀ k : Fin 4, CanonG (pa.val[k.val]'(by rw [pa.property]; exact k.isLt)))
    (hpa_v : ∀ k : Fin 4, absG (pa.val[k.val]'(by rw [pa.property]; exact k.isLt)) =
      (absG (alpha.val[0]'(by rw [alpha.property]; decide))) ^ k.val)
    (next_v : alloc.vec.Vec Decic) (hnext_l : next_v.val.length = 256)
    (hnext_c : ∀ i (hi : i < next_v.val.length), CanonG (next_v.val[i]'hi))
    (hnext_dual : ∀ i (hi : i < 256), absG (next_v.val[i]'(by omega)) = dual p i) :
    let targetM (r : Fin 600) (c : Fin 3072) : F := jointRowScale r * jointMatrix p (jointRowPerm r) c
    ∀ (rem : ℕ) (d : Usize) (_ : d.val + rem = 7)
      (cur : alloc.vec.Vec Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (row_idx : Usize) (hri : row_idx.val = 572 + 4 * d.val)
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c = if r.val < row_idx.val then targetM r c else 0)
      (buf_f : Array Quintic 1024#usize) (buf_g : Array Decic 1024#usize),
      ∃ m5 : alloc.vec.Vec Quintic,
        f5w24_rank.ranks_joint_g_loop6 { start := d, «end» := 7#usize } relation_weights g_ext cur row_idx buf_f buf_g pa next_v =
          Result.ok (m5, 600#usize) ∧
        ∃ hm5_l : m5.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m5.val.length), CanonF (m5.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m5.val hm5_l r c = targetM r c := by
  intro targetM
  intro rem; induction rem with
  | zero =>
    intro d hd cur hcur_l hcur_c row_idx hri hcur_v buf_f buf_g
    have hde : d = 7#usize := UScalar.val_eq_imp _ _ (by change d.val = 7; omega)
    have hre : row_idx = 600#usize := UScalar.val_eq_imp _ _ (by change row_idx.val = 600; omega)
    subst hde; subst hre
    refine ⟨cur, ?_, hcur_l, hcur_c, fun r c => (hcur_v r c).trans (ite_eq_left r.isLt)⟩
    unfold f5w24_rank.ranks_joint_g_loop6; rw [loop]; dsimp only
    unfold f5w24_rank.ranks_joint_g_loop6.body; dsimp only; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro d hd cur hcur_l hcur_c row_idx hri hcur_v buf_f buf_g
    have hdlt : d.val < 7 := by omega
    let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt' d 7#usize (by change d.val < 7; exact hdlt) (by decide)
    -- Part A: fill buf_f with 4 * L p (148 + 2*d)
    obtain ⟨slf_z, hslf_ok, hslf_v⟩ := slice_fill_ok' Quintic.Insts.CoreCloneClone (fun _ => rfl)
      (Array.to_slice_mut buf_f).1 Quintic.ZERO (by rw [array_to_slice_mut_val, buf_f.property]; decide)
    let bf_z := (Array.to_slice_mut buf_f).2 slf_z
    have hbf_zv : bf_z.val = List.replicate 1024 Quintic.ZERO := by
      rw [array_to_slice_mut_back_val buf_f slf_z (by rw [hslf_v, List.length_replicate, array_to_slice_mut_val, buf_f.property]), hslf_v, array_to_slice_mut_val, buf_f.property]; rfl
    have hperm_val : ∀ (t : Usize) (ht : t.val < 4),
        Array.index_usize weights.PERM t = Result.ok (weights.PERM.val[t.val]'(by rw [weights.PERM.property]; exact ht)) ∧
        (weights.PERM.val[t.val]'(by rw [weights.PERM.property]; exact ht)).val = (4 - t.val) % 4 := fun t ht =>
      ⟨arr_idx' weights.PERM t (by rw [weights.PERM.property]; exact ht), by
        rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3) with h | h | h | h <;>
          simp [h, weights.PERM]⟩
    have hfill_f : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 1024) (bf : Array Quintic 1024#usize)
        (hbf_c : ∀ idx : Fin 1024, CanonF (bf.val[idx.val]'(by rw [bf.property]; exact idx.isLt)))
        (hbf_v : ∀ idx : Fin 1024, algebraMap F G (absF (bf.val[idx.val]'(by rw [bf.property]; exact idx.isLt))) =
          if idx.val < j.val then algebraMap F G 4 * L p (148 + 2 * d.val) idx.val else 0),
        ∃ bf_o : Array Quintic 1024#usize,
          f5w24_rank.ranks_joint_g_loop6_loop0 { start := j, «end» := 1024#usize } relation_weights bf d = Result.ok bf_o ∧
          (∀ idx : Fin 1024, CanonF (bf_o.val[idx.val]'(by rw [bf_o.property]; exact idx.isLt))) ∧
          ∀ idx : Fin 1024, algebraMap F G (absF (bf_o.val[idx.val]'(by rw [bf_o.property]; exact idx.isLt))) =
            algebraMap F G 4 * L p (148 + 2 * d.val) idx.val := by
      intro rj; induction rj with
      | zero =>
        intro j hj bf hbf_c hbf_v
        have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
        subst hje; refine ⟨bf, ?_, hbf_c, fun idx => (hbf_v idx).trans (ite_eq_left idx.isLt)⟩
        unfold f5w24_rank.ranks_joint_g_loop6_loop0; rw [loop]; dsimp only
        unfold f5w24_rank.ranks_joint_g_loop6_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rj ihj =>
        intro j hj bf hbf_c hbf_v
        have hjlt : j.val < 1024 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnextj := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
        have hinner_t : ∀ (rt : ℕ) (t : Usize) (_ : t.val + rt = 4) (bf' : Array Quintic 1024#usize)
            (hbf'_c : ∀ idx : Fin 1024, CanonF (bf'.val[idx.val]'(by rw [bf'.property]; exact idx.isLt)))
            (hbf'_v : ∀ idx : Fin 1024, algebraMap F G (absF (bf'.val[idx.val]'(by rw [bf'.property]; exact idx.isLt))) =
              if idx.val < j.val then algebraMap F G 4 * L p (148 + 2 * d.val) idx.val
              else if idx.val = j.val ∧ (j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t.val) then
                algebraMap F G 4 * L p (148 + 2 * d.val) idx.val
              else 0),
            ∃ bf_m : Array Quintic 1024#usize,
              f5w24_rank.ranks_joint_g_loop6_loop0_loop0 { start := t, «end» := 4#usize } relation_weights bf' d j = Result.ok bf_m ∧
              (∀ idx : Fin 1024, CanonF (bf_m.val[idx.val]'(by rw [bf_m.property]; exact idx.isLt))) ∧
              ∀ idx : Fin 1024, algebraMap F G (absF (bf_m.val[idx.val]'(by rw [bf_m.property]; exact idx.isLt))) =
                if idx.val < j1.val then algebraMap F G 4 * L p (148 + 2 * d.val) idx.val else 0 := by
          intro rt; induction rt with
          | zero =>
            intro t ht bf' hbf'_c hbf'_v
            have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
            subst hte; refine ⟨bf', ?_, hbf'_c, fun idx => ?_⟩
            · unfold f5w24_rank.ranks_joint_g_loop6_loop0_loop0; rw [loop]; dsimp only
              unfold f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
            · rw [hbf'_v idx]
              by_cases hlt : idx.val < j.val
              · rw [ite_eq_left hlt, ite_eq_left (by change idx.val < j.val + 1; omega)]
              · rw [ite_eq_right hlt]
                by_cases heq : idx.val = j.val
                · by_cases hrng : j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4
                  · rw [ite_eq_left ⟨heq, hrng.1, hrng.2, Nat.mod_lt _ (by decide)⟩, ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                  · rw [ite_eq_right (fun h => hrng ⟨h.2.1, h.2.2.1⟩), ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                    unfold L; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                      show (148 + 2 * d.val - 148) / 2 = d.val by omega, heq, ite_eq_right hrng, mul_zero]
                · rw [ite_eq_right (fun h => heq h.1), ite_eq_right (by change ¬ idx.val < j.val + 1; omega)]
          | succ rt iht =>
            intro t ht bf' hbf'_c hbf'_v
            have htlt : t.val < 4 := by omega
            let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
            have hnextt := usize_range_next_lt' t 4#usize (by change t.val < 4; exact htlt) (by decide)
            obtain ⟨jm, hjm_ok, hjm_v⟩ := usize_rem_ok' j 4#usize (by decide)
            obtain ⟨hp_ok, hp_v⟩ := hperm_val t htlt
            let sum_u := Usize.wrapping_add jm (weights.PERM.val[t.val]'(by rw [weights.PERM.property]; exact htlt))
            have hsum_v : sum_u.val = j.val % 4 + (4 - t.val) % 4 := by
              rw [usize_add_ok' _ _ (by rw [hjm_v, hp_v]; change j.val % 4 + (4 - t.val) % 4 ≤ 2 ^ 30; omega), hjm_v, hp_v]; rfl
            have huniq := perm_sum_unique (j.val % 4) d.val (Nat.mod_lt _ (by decide)) hdlt t.val htlt
            by_cases hhit : sum_u = d
            · have hhit_v : j.val % 4 + (4 - t.val) % 4 = d.val := by rw [← hsum_v, hhit]
              obtain ⟨hlo, hhi, hteq⟩ := huniq.mp hhit_v
              obtain ⟨jd, hjd_ok, hjd_v⟩ := usize_div_ok' j 4#usize (by decide)
              let rw_idx := Usize.wrapping_add (Usize.wrapping_mul jd 4#usize) t
              have hrwi_v : rw_idx.val = 4 * (j.val / 4) + t.val := by
                have h1 : (Usize.wrapping_mul jd 4#usize).val = jd.val * 4 := usize_mul_ok' jd 4#usize (by rw [hjd_v]; change j.val / 4 * 4 ≤ 2 ^ 30; omega)
                rw [usize_add_ok' _ t (by rw [h1, hjd_v]; change j.val / 4 * 4 + t.val ≤ 2 ^ 30; omega), h1, hjd_v]; change j.val / 4 * 4 + t.val = 4 * (j.val / 4) + t.val; omega
              have hgrw := sl_idx' relation_weights rw_idx (by omega)
              let qrw := relation_weights.val[rw_idx.val]'(by omega)
              obtain ⟨bf'', hup_b, hbf''v⟩ := arr_upd' bf' j qrw (by rw [bf'.property]; exact hjlt)
              have hqrw_L : algebraMap F G (absF qrw) = algebraMap F G 4 * L p (148 + 2 * d.val) j.val := by
                have h1 := hrw_v ⟨rw_idx.val, by omega⟩
                change algebraMap F G (absF qrw) = dualWeight p rw_idx.val at h1
                rw [h1, hrwi_v, hteq]
                unfold L; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                  show (148 + 2 * d.val - 148) / 2 = d.val by omega, ite_eq_left ⟨hlo, hhi⟩]
                have h4g : algebraMap F G 4 = (4 : G) := map_ofNat (algebraMap F G) 4
                rw [h4g, div_eq_mul_inv, mul_left_comm, four_inv_mul_four_g, mul_one]
              obtain ⟨bf_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bf''
                (fun idx => by
                  simp only [hbf''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self]; exact hrw_c rw_idx.val (by omega)
                  · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hbf'_c idx)
                (fun idx => by
                  simp only [hbf''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self, hqrw_L, Nat.lt_irrefl, ↓reduceIte, true_and]
                    rw [ite_eq_left ⟨hlo, hhi, by change (j.val % 4 + 8 - d.val) % 4 < t.val + 1; omega⟩]
                  · rw [List.getElem_set_ne (Ne.symm hi) _, hbf'_v idx]
                    by_cases hlt : idx.val < j.val
                    · rw [ite_eq_left hlt, ite_eq_left hlt]
                    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1)])
              refine ⟨bf_m, ?_, hc1, hv1⟩
              have hbodyt : f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body relation_weights d j { start := t, «end» := 4#usize } bf' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bf'')) := by
                unfold f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjm_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_left hhit, hjd_ok, bind_ok, bind_lift, bind_lift]
                dsimp only [rw_idx] at hgrw; rw [hgrw, bind_ok]; dsimp only [qrw] at hup_b; rw [hup_b, bind_ok]
              unfold f5w24_rank.ranks_joint_g_loop6_loop0_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
            · have hne_v : j.val % 4 + (4 - t.val) % 4 ≠ d.val := fun h => hhit (UScalar.val_eq_imp _ _ (by omega))
              obtain ⟨bf_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bf' hbf'_c (fun idx => by
                rw [hbf'_v idx]
                by_cases hlt : idx.val < j.val; · rw [ite_eq_left hlt, ite_eq_left hlt]
                · rw [ite_eq_right hlt, ite_eq_right hlt]
                  have hiff : (idx.val = j.val ∧ j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t.val) ↔
                      (idx.val = j.val ∧ j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t1.val) := by
                    change _ ↔ (_ ∧ _ ∧ _ ∧ _ < t.val + 1)
                    constructor
                    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a2, a3, by omega⟩
                    · rintro ⟨a1, a2, a3, a4⟩
                      refine ⟨a1, a2, a3, ?_⟩
                      by_cases hteq : (j.val % 4 + 8 - d.val) % 4 = t.val
                      · exact absurd (huniq.mpr ⟨a2, a3, hteq.symm⟩) hne_v
                      · omega
                  by_cases h : idx.val = j.val ∧ j.val % 4 ≤ d.val ∧ d.val < j.val % 4 + 4 ∧ (j.val % 4 + 8 - d.val) % 4 < t.val
                  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
              refine ⟨bf_m, ?_, hc1, hv1⟩
              have hbodyt : f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body relation_weights d j { start := t, «end» := 4#usize } bf' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bf')) := by
                unfold f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjm_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_right hhit]
              unfold f5w24_rank.ranks_joint_g_loop6_loop0_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
        obtain ⟨bf_m, hbf_m_ok, hbfm_c, hbfm_v⟩ := hinner_t 4 0#usize (by decide) bf hbf_c (fun idx => by rw [hbf_v idx]; simp)
        obtain ⟨bf_o, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 1024; omega) bf_m hbfm_c hbfm_v
        refine ⟨bf_o, ?_, hc1, hv1⟩
        have hbodyj : f5w24_rank.ranks_joint_g_loop6_loop0.body relation_weights d { start := j, «end» := 1024#usize } bf =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, bf_m)) := by
          unfold f5w24_rank.ranks_joint_g_loop6_loop0.body
          rw [hnextj, prod_bind_ok]; dsimp only; rw [hbf_m_ok, bind_ok]
        unfold f5w24_rank.ranks_joint_g_loop6_loop0; rw [loop]; dsimp only
        rw [hbodyj, bind_ok]; exact hrest
    obtain ⟨bf_o, hbfo_ok, hbfo_c, hbfo_v⟩ := hfill_f 1024 0#usize (by decide) bf_z
      (fun idx => by simp only [hbf_zv, List.getElem_replicate]; exact quintic_zero_canon) (fun idx => by simp only [hbf_zv, List.getElem_replicate, quintic_zero_abs, map_zero]; rw [ite_eq_right (by simp)])
    have hdm1 : (alloc.vec.Vec.deref_mut cur).1.val = cur.val := rfl
    obtain ⟨s1, ri1, hpbf_ok, hri1_v, hs1_l, hs1_c, hs1_v⟩ :=
      push_batch_f_refines (alloc.vec.Vec.deref_mut cur).1 (by rw [hdm1]; exact hcur_l)
        (fun idx hidx => by simpa only [hdm1] using hcur_c idx (by simpa only [hdm1] using hidx))
        row_idx (by omega)
        (fun r hr1 hr2 c => by
          have : flatMat 600 3072 (alloc.vec.Vec.deref_mut cur).1.val (by rw [hdm1]; exact hcur_l) r c =
              flatMat 600 3072 cur.val hcur_l r c := rfl
          rw [this, hcur_v r c, ite_eq_right (by omega)])
        bf_o hbfo_c g_ext hg_c
    let cur1 := (alloc.vec.Vec.deref_mut cur).2 s1
    have hcur1_val : cur1.val = s1.val := rfl
    have hcur1_l : cur1.val.length = 600 * 3072 := by rw [hcur1_val]; exact hs1_l
    have hcur1_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur1.val hcur1_l r c = if r.val < ri1.val then targetM r c else 0 := fun r c => by
      have hEq : flatMat 600 3072 cur1.val hcur1_l r c = flatMat 600 3072 s1.val hs1_l r c := by
        unfold flatMat; simp only [hcur1_val]
      rw [hEq, hs1_v r c]
      by_cases hlt : r.val < row_idx.val
      · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
        exact (hcur_v r c).trans (ite_eq_left hlt)
      · by_cases hmid : r.val < ri1.val
        · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
          dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrix]
          rw [ite_eq_left (show 572 ≤ r.val by omega)]; simp only [Equiv.coe_fn_mk, show ¬ r.val < 276 by omega, ↓reduceDIte, ↓reduceIte]
          rw [hg_v ⟨c.val / 1024, by omega⟩, hbfo_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩,
              ← mul_assoc, mul_comm (p.g _) (algebraMap F G 4), mul_assoc, coord_smul_four,
              show (r.val - 276) / 2 = 148 + 2 * d.val by omega, show r.val - row_idx.val = r.val % 2 by omega]
        · rw [dite_eq_right (by omega), ite_eq_right hmid]
          exact (hcur_v r c).trans (ite_eq_right hlt)
    -- Part B: fill buf_g with 4 * L p (148 + 2*d + 1)
    obtain ⟨slg_z, hslg_ok, hslg_v⟩ := slice_fill_ok' Decic.Insts.CoreCloneClone (fun _ => rfl)
      (Array.to_slice_mut buf_g).1 Decic.ZERO (by rw [array_to_slice_mut_val, buf_g.property]; decide)
    let bg_z := (Array.to_slice_mut buf_g).2 slg_z
    have hbg_zv : bg_z.val = List.replicate 1024 Decic.ZERO := by
      rw [array_to_slice_mut_back_val buf_g slg_z (by rw [hslg_v, List.length_replicate, array_to_slice_mut_val, buf_g.property]), hslg_v, array_to_slice_mut_val, buf_g.property]; rfl
    have hfill_g : ∀ (rj : ℕ) (j : Usize) (_ : j.val + rj = 1024) (bg : Array Decic 1024#usize)
        (hbg_c : ∀ idx : Fin 1024, CanonG (bg.val[idx.val]'(by rw [bg.property]; exact idx.isLt)))
        (hbg_v : ∀ idx : Fin 1024, absG (bg.val[idx.val]'(by rw [bg.property]; exact idx.isLt)) =
          if idx.val < j.val then algebraMap F G 4 * L p (148 + 2 * d.val + 1) idx.val else 0),
        ∃ bg_o : Array Decic 1024#usize,
          f5w24_rank.ranks_joint_g_loop6_loop1 { start := j, «end» := 1024#usize } bg pa next_v d = Result.ok bg_o ∧
          (∀ idx : Fin 1024, CanonG (bg_o.val[idx.val]'(by rw [bg_o.property]; exact idx.isLt))) ∧
          ∀ idx : Fin 1024, absG (bg_o.val[idx.val]'(by rw [bg_o.property]; exact idx.isLt)) =
            algebraMap F G 4 * L p (148 + 2 * d.val + 1) idx.val := by
      intro rj; induction rj with
      | zero =>
        intro j hj bg hbg_c hbg_v
        have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
        subst hje; refine ⟨bg, ?_, hbg_c, fun idx => (hbg_v idx).trans (ite_eq_left idx.isLt)⟩
        unfold f5w24_rank.ranks_joint_g_loop6_loop1; rw [loop]; dsimp only
        unfold f5w24_rank.ranks_joint_g_loop6_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      | succ rj ihj =>
        intro j hj bg hbg_c hbg_v
        have hjlt : j.val < 1024 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnextj := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
        have hinner_t : ∀ (rt : ℕ) (t : Usize) (_ : t.val + rt = 4) (bg' : Array Decic 1024#usize)
            (hbg'_c : ∀ idx : Fin 1024, CanonG (bg'.val[idx.val]'(by rw [bg'.property]; exact idx.isLt)))
            (hbg'_v : ∀ idx : Fin 1024, absG (bg'.val[idx.val]'(by rw [bg'.property]; exact idx.isLt)) =
              if idx.val < j.val then algebraMap F G 4 * L p (148 + 2 * d.val + 1) idx.val
              else if idx.val = j.val ∧ ((j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val) then
                algebraMap F G 4 * L p (148 + 2 * d.val + 1) idx.val
              else 0),
            ∃ bg_m : Array Decic 1024#usize,
              f5w24_rank.ranks_joint_g_loop6_loop1_loop0 { start := t, «end» := 4#usize } bg' pa next_v d j = Result.ok bg_m ∧
              (∀ idx : Fin 1024, CanonG (bg_m.val[idx.val]'(by rw [bg_m.property]; exact idx.isLt))) ∧
              ∀ idx : Fin 1024, absG (bg_m.val[idx.val]'(by rw [bg_m.property]; exact idx.isLt)) =
                if idx.val < j1.val then algebraMap F G 4 * L p (148 + 2 * d.val + 1) idx.val else 0 := by
          intro rt; induction rt with
          | zero =>
            intro t ht bg' hbg'_c hbg'_v
            have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
            subst hte; refine ⟨bg', ?_, hbg'_c, fun idx => ?_⟩
            · unfold f5w24_rank.ranks_joint_g_loop6_loop1_loop0; rw [loop]; dsimp only
              unfold f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
            · rw [hbg'_v idx]
              by_cases hlt : idx.val < j.val
              · rw [ite_eq_left hlt, ite_eq_left (by change idx.val < j.val + 1; omega)]
              · rw [ite_eq_right hlt]
                by_cases heq : idx.val = j.val
                · by_cases hrng : (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4
                  · rw [ite_eq_left ⟨heq, hrng.1, hrng.2, Nat.mod_lt _ (by decide)⟩, ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                  · rw [ite_eq_right (fun h => hrng ⟨h.2.1, h.2.2.1⟩), ite_eq_left (show idx.val < j1.val by change idx.val < j.val + 1; omega)]
                    unfold L; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      show (148 + 2 * d.val + 1 - 148) / 2 = d.val by omega, heq, ite_eq_right hrng, mul_zero]
                · rw [ite_eq_right (fun h => heq h.1), ite_eq_right (by change ¬ idx.val < j.val + 1; omega)]
          | succ rt iht =>
            intro t ht bg' hbg'_c hbg'_v
            have htlt : t.val < 4 := by omega
            let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
            have hnextt := usize_range_next_lt' t 4#usize (by change t.val < 4; exact htlt) (by decide)
            obtain ⟨jd4, hjd4_ok, hjd4_v⟩ := usize_div_ok' j 4#usize (by decide)
            obtain ⟨js, hjs_ok, hjs_v⟩ := usize_rem_ok' jd4 4#usize (by decide)
            obtain ⟨hp_ok, hp_v⟩ := hperm_val t htlt
            let sum_u := Usize.wrapping_add js (weights.PERM.val[t.val]'(by rw [weights.PERM.property]; exact htlt))
            have hsum_v : sum_u.val = (j.val / 4) % 4 + (4 - t.val) % 4 := by
              rw [usize_add_ok' _ _ (by rw [hjs_v, hjd4_v, hp_v]; change j.val / 4 % 4 + (4 - t.val) % 4 ≤ 2 ^ 30; omega), hjs_v, hjd4_v, hp_v]; rfl
            have huniq := perm_sum_unique ((j.val / 4) % 4) d.val (Nat.mod_lt _ (by decide)) hdlt t.val htlt
            by_cases hhit : sum_u = d
            · have hhit_v : (j.val / 4) % 4 + (4 - t.val) % 4 = d.val := by rw [← hsum_v, hhit]
              obtain ⟨hlo, hhi, hteq⟩ := huniq.mp hhit_v
              obtain ⟨jm4, hjm4_ok, hjm4_v⟩ := usize_rem_ok' j 4#usize (by decide)
              have hga := arr_idx' pa jm4 (by rw [pa.property, hjm4_v]; exact Nat.mod_lt _ (by decide))
              obtain ⟨jd16, hjd16_ok, hjd16_v⟩ := usize_div_ok' j 16#usize (by decide)
              let nx_idx := Usize.wrapping_add (Usize.wrapping_mul jd16 4#usize) t
              have hnxi_v : nx_idx.val = 4 * (j.val / 16) + t.val := by
                have h1 : (Usize.wrapping_mul jd16 4#usize).val = jd16.val * 4 := usize_mul_ok' jd16 4#usize (by rw [hjd16_v]; change j.val / 16 * 4 ≤ 2 ^ 30; omega)
                rw [usize_add_ok' _ t (by rw [h1, hjd16_v]; change j.val / 16 * 4 + t.val ≤ 2 ^ 30; omega), h1, hjd16_v]; change j.val / 16 * 4 + t.val = 4 * (j.val / 16) + t.val; omega
              have hgnx := vec_idx' next_v nx_idx (by rw [hnxi_v]; omega)
              obtain ⟨d2, hd2_ok, cd2, ad2⟩ := g_mul _ _ (hpa_c ⟨jm4.val, by rw [hjm4_v]; exact Nat.mod_lt _ (by decide)⟩) (hnext_c nx_idx.val (by rw [hnxi_v]; omega))
              obtain ⟨bg'', hup_b, hbg''v⟩ := arr_upd' bg' j d2 (by rw [bg'.property]; exact hjlt)
              have hd2_L : absG d2 = algebraMap F G 4 * L p (148 + 2 * d.val + 1) j.val := by
                rw [ad2, hpa_v ⟨jm4.val, by rw [hjm4_v]; exact Nat.mod_lt _ (by decide)⟩, ha0]
                simp only [hjm4_v, show (4#usize).val = 4 from rfl, hnxi_v]
                rw [hnext_dual (4 * (j.val / 16) + t.val) (by omega), hteq]
                unfold L; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  show (148 + 2 * d.val + 1 - 148) / 2 = d.val by omega, ite_eq_left ⟨hlo, hhi⟩,
                  show j.val / 4 / 4 = j.val / 16 by omega]
                rw [map_ofNat (algebraMap F G) 4, div_eq_mul_inv]
                rw [mul_comm (4 : G) _, mul_assoc, mul_comm (4 : G)⁻¹, four_inv_mul_four_g, mul_one]
              obtain ⟨bg_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bg''
                (fun idx => by
                  simp only [hbg''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self]; exact cd2
                  · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hbg'_c idx)
                (fun idx => by
                  simp only [hbg''v]
                  by_cases hi : idx.val = j.val
                  · simp only [hi, List.getElem_set_self, hd2_L, Nat.lt_irrefl, ↓reduceIte, true_and]
                    rw [ite_eq_left ⟨hlo, hhi, by change ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val + 1; omega⟩]
                  · rw [List.getElem_set_ne (Ne.symm hi) _, hbg'_v idx]
                    by_cases hlt : idx.val < j.val
                    · rw [ite_eq_left hlt, ite_eq_left hlt]
                    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1)])
              refine ⟨bg_m, ?_, hc1, hv1⟩
              have hbodyt : f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body pa next_v d j { start := t, «end» := 4#usize } bg' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bg'')) := by
                unfold f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjd4_ok, bind_ok, hjs_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_left hhit, hjm4_ok, bind_ok, hga, bind_ok, hjd16_ok, bind_ok, bind_lift, bind_lift]
                dsimp only [nx_idx] at hgnx; rw [hgnx, bind_ok, hd2_ok, bind_ok, hup_b, bind_ok]
              unfold f5w24_rank.ranks_joint_g_loop6_loop1_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
            · have hne_v : (j.val / 4) % 4 + (4 - t.val) % 4 ≠ d.val := fun h => hhit (UScalar.val_eq_imp _ _ (by omega))
              obtain ⟨bg_m, hrest, hc1, hv1⟩ := iht t1 (by change t.val + 1 + rt = 4; omega) bg' hbg'_c (fun idx => by
                rw [hbg'_v idx]
                by_cases hlt : idx.val < j.val; · rw [ite_eq_left hlt, ite_eq_left hlt]
                · rw [ite_eq_right hlt, ite_eq_right hlt]
                  have hiff : (idx.val = j.val ∧ (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val) ↔
                      (idx.val = j.val ∧ (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t1.val) := by
                    change _ ↔ (_ ∧ _ ∧ _ ∧ _ < t.val + 1)
                    constructor
                    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a2, a3, by omega⟩
                    · rintro ⟨a1, a2, a3, a4⟩
                      refine ⟨a1, a2, a3, ?_⟩
                      by_cases hteq : ((j.val / 4) % 4 + 8 - d.val) % 4 = t.val
                      · exact absurd (huniq.mpr ⟨a2, a3, hteq.symm⟩) hne_v
                      · omega
                  by_cases h : idx.val = j.val ∧ (j.val / 4) % 4 ≤ d.val ∧ d.val < (j.val / 4) % 4 + 4 ∧ ((j.val / 4) % 4 + 8 - d.val) % 4 < t.val
                  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
              refine ⟨bg_m, ?_, hc1, hv1⟩
              have hbodyt : f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body pa next_v d j { start := t, «end» := 4#usize } bg' =
                  Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, bg')) := by
                unfold f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body
                rw [hnextt, prod_bind_ok]; dsimp only
                rw [hjd4_ok, bind_ok, hjs_ok, bind_ok, hp_ok, bind_ok, bind_lift]
                dsimp only [sum_u] at hhit; rw [ite_eq_right hhit]
              unfold f5w24_rank.ranks_joint_g_loop6_loop1_loop0; rw [loop]; dsimp only
              rw [hbodyt, bind_ok]; exact hrest
        obtain ⟨bg_m, hbg_m_ok, hbgm_c, hbgm_v⟩ := hinner_t 4 0#usize (by decide) bg hbg_c (fun idx => by rw [hbg_v idx]; simp)
        obtain ⟨bg_o, hrest, hc1, hv1⟩ := ihj j1 (by change j.val + 1 + rj = 1024; omega) bg_m hbgm_c hbgm_v
        refine ⟨bg_o, ?_, hc1, hv1⟩
        have hbodyj : f5w24_rank.ranks_joint_g_loop6_loop1.body pa next_v d { start := j, «end» := 1024#usize } bg =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, bg_m)) := by
          unfold f5w24_rank.ranks_joint_g_loop6_loop1.body
          rw [hnextj, prod_bind_ok]; dsimp only; rw [hbg_m_ok, bind_ok]
        unfold f5w24_rank.ranks_joint_g_loop6_loop1; rw [loop]; dsimp only
        rw [hbodyj, bind_ok]; exact hrest
    obtain ⟨bg_o, hbgo_ok, hbgo_c, hbgo_v⟩ := hfill_g 1024 0#usize (by decide) bg_z
      (fun idx => by simp only [hbg_zv, List.getElem_replicate]; exact g_zero_canon) (fun idx => by simp only [hbg_zv, List.getElem_replicate]; exact g_zero_abs)
    have hdm2 : (alloc.vec.Vec.deref_mut cur1).1.val = cur1.val := rfl
    obtain ⟨s2, ri2, hpbg_ok, hri2_v, hs2_l, hs2_c, hs2_v⟩ :=
      push_batch_g_refines (alloc.vec.Vec.deref_mut cur1).1 (by rw [hdm2]; exact hcur1_l)
        (fun idx hidx => by simpa only [hdm2, hcur1_val] using hs1_c idx (by simpa only [hdm2, hcur1_val] using hidx))
        ri1 (by omega)
        (fun r hr1 hr2 c => by
          have : flatMat 600 3072 (alloc.vec.Vec.deref_mut cur1).1.val (by rw [hdm2]; exact hcur1_l) r c =
              flatMat 600 3072 cur1.val hcur1_l r c := rfl
          rw [this, hcur1_v r c, ite_eq_right (by omega)])
        bg_o hbgo_c g_ext hg_c
    let cur2 := (alloc.vec.Vec.deref_mut cur1).2 s2
    have hcur2_val : cur2.val = s2.val := rfl
    have hcur2_l : cur2.val.length = 600 * 3072 := by rw [hcur2_val]; exact hs2_l
    have hcur2_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur2.val hcur2_l r c = if r.val < ri2.val then targetM r c else 0 := fun r c => by
      have hEq : flatMat 600 3072 cur2.val hcur2_l r c = flatMat 600 3072 s2.val hs2_l r c := by
        unfold flatMat; simp only [hcur2_val]
      rw [hEq, hs2_v r c]
      by_cases hlt : r.val < ri1.val
      · rw [dite_eq_right (by omega), ite_eq_left (by omega)]
        exact (hcur1_v r c).trans (ite_eq_left hlt)
      · by_cases hmid : r.val < ri2.val
        · rw [dite_eq_left ⟨by omega, by omega⟩, ite_eq_left hmid]
          dsimp only [targetM, jointRowScale, jointRowPerm, jointMatrix]
          rw [ite_eq_left (show 572 ≤ r.val by omega)]; simp only [Equiv.coe_fn_mk, show ¬ r.val < 276 by omega, ↓reduceDIte, ↓reduceIte]
          rw [hg_v ⟨c.val / 1024, by omega⟩, hbgo_v ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩,
              ← mul_assoc, mul_comm (p.g _) (algebraMap F G 4), mul_assoc, coord_smul_four,
              show (r.val - 276) / 2 = 148 + 2 * d.val + 1 by omega, show r.val - ri1.val = r.val % 2 by omega]
        · rw [dite_eq_right (by omega), ite_eq_right hmid]
          exact (hcur1_v r c).trans (ite_eq_right hlt)
    obtain ⟨m5, hrest, hm5_l, hm5_c, hm5_v⟩ :=
      ih d1 (by change d.val + 1 + rem = 7; omega) cur2 hcur2_l
        (fun idx hidx => by simpa only [hcur2_val] using hs2_c idx (by simpa only [hcur2_val] using hidx))
        ri2 (by change ri2.val = 572 + 4 * (d.val + 1); omega) hcur2_v bf_o bg_o
    refine ⟨m5, ?_, hm5_l, hm5_c, hm5_v⟩
    have hbody : f5w24_rank.ranks_joint_g_loop6.body relation_weights g_ext pa next_v
        { start := d, «end» := 7#usize } cur row_idx buf_f buf_g =
        Result.ok (ControlFlow.cont ({ start := d1, «end» := 7#usize }, cur2, ri2, bf_o, bg_o)) := by
      unfold f5w24_rank.ranks_joint_g_loop6.body
      rw [hnext, prod_bind_ok]; dsimp only
      rw [bind_lift]
      have hslf_ok' : core.slice.Slice.fill Quintic.Insts.CoreCloneClone buf_f.to_slice Quintic.ZERO = Result.ok slf_z := hslf_ok
      have hslg_ok' : core.slice.Slice.fill Decic.Insts.CoreCloneClone buf_g.to_slice Decic.ZERO = Result.ok slg_z := hslg_ok
      change (do let sl1 ← core.slice.Slice.fill Quintic.Insts.CoreCloneClone buf_f.to_slice Quintic.ZERO
                 let buf_f2 ← f5w24_rank.ranks_joint_g_loop6_loop0 { start := 0#usize, «end» := 1024#usize } relation_weights (buf_f.from_slice sl1) d
                 let (s2, back) ← lift cur.deref_mut
                 let (s3, row_idx1) ← f5w24_rank.ranks_joint_g.push_batch_f s2 row_idx buf_f2 g_ext
                 let (s4, back1) ← lift (Array.to_slice_mut buf_g)
                 let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone s4 Decic.ZERO
                 let buf_g2 ← f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (back1 s5) pa next_v d
                 let (s6, back2) ← lift (back s3).deref_mut
                 let (s7, row_idx2) ← f5w24_rank.ranks_joint_g.push_batch_g s6 row_idx1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, buf_f2, buf_g2))) = _
      rw [hslf_ok']; refine (bind_ok slf_z _).trans ?_
      dsimp only [bf_z] at hbfo_ok
      rw [show buf_f.from_slice slf_z = (Array.to_slice_mut buf_f).2 slf_z from rfl, hbfo_ok]
      refine (bind_ok bf_o _).trans ?_; refine (bind_lift _ _).trans ?_
      have hpbf_ok' : f5w24_rank.ranks_joint_g.push_batch_f cur.slice row_idx bf_o g_ext = Result.ok (s1, ri1) := hpbf_ok
      change (do let (s3, row_idx1) ← f5w24_rank.ranks_joint_g.push_batch_f cur.slice row_idx bf_o g_ext
                 let (s4, back1) ← lift (Array.to_slice_mut buf_g)
                 let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone s4 Decic.ZERO
                 let buf_g2 ← f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (back1 s5) pa next_v d
                 let (s6, back2) ← lift (cur.deref_mut.2 s3).deref_mut
                 let (s7, row_idx2) ← f5w24_rank.ranks_joint_g.push_batch_g s6 row_idx1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, bf_o, buf_g2))) = _
      rw [hpbf_ok']; refine (bind_ok (s1, ri1) _).trans ?_
      change (do let (s4, back1) ← lift (Array.to_slice_mut buf_g)
                 let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone s4 Decic.ZERO
                 let buf_g2 ← f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (back1 s5) pa next_v d
                 let (s6, back2) ← lift cur1.deref_mut
                 let (s7, row_idx2) ← f5w24_rank.ranks_joint_g.push_batch_g s6 ri1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, bf_o, buf_g2))) = _
      refine (bind_lift _ _).trans ?_
      change (do let s5 ← core.slice.Slice.fill Decic.Insts.CoreCloneClone buf_g.to_slice Decic.ZERO
                 let buf_g2 ← f5w24_rank.ranks_joint_g_loop6_loop1 { start := 0#usize, «end» := 1024#usize } (buf_g.from_slice s5) pa next_v d
                 let (s6, back2) ← lift cur1.deref_mut
                 let (s7, row_idx2) ← f5w24_rank.ranks_joint_g.push_batch_g s6 ri1 buf_g2 g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), back2 s7, row_idx2, bf_o, buf_g2))) = _
      rw [hslg_ok']; refine (bind_ok slg_z _).trans ?_
      dsimp only [bg_z] at hbgo_ok
      rw [show buf_g.from_slice slg_z = (Array.to_slice_mut buf_g).2 slg_z from rfl, hbgo_ok]
      refine (bind_ok bg_o _).trans ?_; refine (bind_lift _ _).trans ?_
      have hpbg_ok' : f5w24_rank.ranks_joint_g.push_batch_g cur1.slice ri1 bg_o g_ext = Result.ok (s2, ri2) := hpbg_ok
      change (do let (s7, row_idx2) ← f5w24_rank.ranks_joint_g.push_batch_g cur1.slice ri1 bg_o g_ext
                 Result.ok (ControlFlow.cont (({ start := d1, «end» := 7#usize } : core.ops.range.Range Usize), cur1.deref_mut.2 s7, row_idx2, bf_o, bg_o))) = _
      rw [hpbg_ok']
      exact bind_ok (s2, ri2) _
    unfold f5w24_rank.ranks_joint_g_loop6; rw [loop]; dsimp only
    rw [hbody, bind_ok]; exact hrest

end
end V2.ProverRefine4
