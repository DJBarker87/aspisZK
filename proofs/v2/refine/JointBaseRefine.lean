import ExtColRefine

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

def DenseVal (s : DenseDot) (n : ℕ) (v : F) : Prop :=
  (∀ i < 5, (limb s.sums i).val ≤ n * Refine.cap) ∧
  eval5 (limb s.sums 0).val (limb s.sums 1).val (limb s.sums 2).val
    (limb s.sums 3).val (limb s.sums 4).val = v

theorem dense_init : ∃ s, DenseDot.new = Result.ok s ∧ DenseVal s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64⟩, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0; simp [eval5]

theorem dense_step {s : DenseDot} {n : ℕ} {v : F} (hs : DenseVal s n v)
    (room : (n + 1) * Refine.cap < 18446744073709551616)
    {x y : Quintic} (cx : CanonF x) (cy : CanonF y) :
    ∃ t, DenseDot.push s x y = Result.ok t ∧ DenseVal t (n + 1) (v + absF x * absF y) := by
  obtain ⟨r, er, a, b, c, d, e, ha, hb, hc, hd, he, val⟩ := raw_product x y cx cy
  let s0 := limb s.sums 0; let s1 := limb s.sums 1; let s2 := limb s.sums 2
  let s3 := limb s.sums 3; let s4 := limb s.sums 4
  let w0 := U64.wrapping_add s0 (limb r 0)
  let w1 := U64.wrapping_add s1 (limb r 1)
  let w2 := U64.wrapping_add s2 (limb r 2)
  let w3 := U64.wrapping_add s3 (limb r 3)
  let w4 := U64.wrapping_add s4 (limb r 4)
  have heta : s.sums = five s0 s1 s2 s3 s4 := (expand_five s.sums).symm
  have hrun : DenseDot.push s x y = Result.ok ⟨five w0 w1 w2 w3 w4⟩ := by
    simp only [DenseDot.push, er, bind_ok, bind_lift, idx0, idx1, idx2, idx3, idx4]
    rw [heta]
    simp [five, Array.update, Array.make, limb, s0, s1, s2, s3, s4, w0, w1, w2, w3, w4]
  have fits {i : ℕ} {z : M} (hi : i < 5) (h : Fits (limb r i) Refine.cap z) :
      Fits (U64.wrapping_add (limb s.sums i) (limb r i)) ((n + 1) * Refine.cap)
        ((limb s.sums i).val + z) := by
    rw [Nat.succ_mul] at room ⊢
    exact sum_fit ⟨hs.1 i hi, rfl⟩ h room
  have f0 := fits (by decide) ha
  have f1 := fits (by decide) hb
  have f2 := fits (by decide) hc
  have f3 := fits (by decide) hd
  have f4 := fits (by decide) he
  refine ⟨⟨five w0 w1 w2 w3 w4⟩, hrun, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact f0.1
    · exact f1.1
    · exact f2.1
    · exact f3.1
    · exact f4.1
  · change eval5 w0.val w1.val w2.val w3.val w4.val = v + absF x * absF y
    rw [f0.2, f1.2, f2.2, f3.2, f4.2, eval5_add, val, hs.2]

theorem dense_done {s : DenseDot} {n : ℕ} {v : F} (hs : DenseVal s n v) :
    ∃ q, DenseDot.finish s = Result.ok q ∧ CanonF q ∧ absF q = v := by
  obtain ⟨q, eq, cq, vq⟩ := dense_finish s
  refine ⟨q, eq, cq, ?_⟩
  rw [vq, ← hs.2]

def openingWord (bs : Bytes) (i : Fin 21) (l : Lane) (col : Col) : F :=
  if col.val < 27 then
    algebraMap M F (Payload.word bs (928 * i.val + 128 * l.val + 4 * col.val) : M)
  else if col.val < 29 then
    readExtAt bs (928 * i.val + 512 + 40 * l.val + 20 * (col.val - 27))
  else
    readExtAt bs (928 * i.val + 108 + 128 * l.val)

theorem wordsOK_opening_word {bs : Bytes} (i : Fin 21) (off : ℕ)
    (h4 : off % 4 = 0) (hlt : off + 4 ≤ 672)
    (hok : wordsOK (slice bs (928 * i.val) 672) 672) :
    Payload.word bs (928 * i.val + off) < p := by
  have hget : ∀ d < 4, (slice bs (928 * i.val) 672)[off + d]? = bs[928 * i.val + off + d]? := by
    intro d hd
    rw [slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  have hw : Payload.word (slice bs (928 * i.val) 672) off = Payload.word bs (928 * i.val + off) := by
    have h0 : (slice bs (928 * i.val) 672)[off]? = bs[928 * i.val + off]? := by simpa using hget 0 (by omega)
    simp only [Payload.word, h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
  rw [← hw]
  have hk : off / 4 < 672 / 4 := by omega
  have h1 := hok.2 (off / 4) hk
  rwa [show 4 * (off / 4) = off by omega] at h1

def DotsPairOK (n : ℕ) (vLo vHi : Fin 4 → F)
    (dots_lo dots_hi : Array DenseDot 4#usize) : Prop :=
  ∀ k : Fin 4, ∃ dlo dhi,
    dots_lo.val[k.val]? = some dlo ∧ dots_hi.val[k.val]? = some dhi ∧
    DenseVal dlo n (vLo k) ∧ DenseVal dhi n (vHi k)

theorem joint_base_loop0_inner_refines
    (v : Array Quintic 4#usize) (hv : ∀ k : Fin 4, ∃ q, v.val[k.val]? = some q ∧ CanonF q)
    (gj : Decic) (cgj : CanonG gj) :
    ∀ rem (k : Usize) (n : ℕ) (vLo vHi : Fin 4 → F)
      (dots_lo dots_hi : Array DenseDot 4#usize),
      k.val + rem = 4 →
      (n + 1) * Refine.cap < 18446744073709551616 →
      (∀ j : Fin 4, ∃ dlo dhi qj,
        dots_lo.val[j.val]? = some dlo ∧ dots_hi.val[j.val]? = some dhi ∧ v.val[j.val]? = some qj ∧
        (if j.val < k.val then
          DenseVal dlo (n + 1) (vLo j + absF gj.lo * absF qj) ∧
          DenseVal dhi (n + 1) (vHi j + absF gj.hi * absF qj)
        else
          DenseVal dlo n (vLo j) ∧ DenseVal dhi n (vHi j))) →
      ∃ dlo' dhi',
        joint_base_g_loop0_loop0 dots_lo dots_hi v gj k = Result.ok (dlo', dhi') ∧
        ∀ j : Fin 4, ∃ dlo dhi qj,
          dlo'.val[j.val]? = some dlo ∧ dhi'.val[j.val]? = some dhi ∧ v.val[j.val]? = some qj ∧
          DenseVal dlo (n + 1) (vLo j + absF gj.lo * absF qj) ∧
          DenseVal dhi (n + 1) (vHi j + absF gj.hi * absF qj) := by
  intro rem
  induction rem with
  | zero =>
    intro k n vLo vHi dots_lo dots_hi hkr _ hinv
    have hge : ¬ k < 4#usize := by change ¬ k.val < 4; omega
    unfold joint_base_g_loop0_loop0
    rw [loop]
    simp only [joint_base_g_loop0_loop0.body, hge, ↓reduceIte, bind_ok]
    refine ⟨dots_lo, dots_hi, rfl, fun j => ?_⟩
    obtain ⟨dlo, dhi, qj, h1, h2, h3, h4⟩ := hinv j
    exact ⟨dlo, dhi, qj, h1, h2, h3, by simpa [show j.val < k.val by omega] using h4⟩
  | succ rem ih =>
    intro k n vLo vHi dots_lo dots_hi hkr hroom hinv
    have hlt : k.val < 4 := by omega
    have hlt' : k < 4#usize := hlt
    have hsz : 4 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 4#usize
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [usize_wrap_add_eq k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    let idx : Fin 4 := ⟨k.val, hlt⟩
    obtain ⟨dlo, dhi, qk, hdlo, hdhi, hqk, hcur⟩ := hinv idx
    have hcur' : DenseVal dlo n (vLo idx) ∧ DenseVal dhi n (vHi idx) := by
      simpa [idx, Nat.lt_irrefl] using hcur
    obtain ⟨qk', hqk', cqk⟩ := hv idx
    have hqeq : qk' = qk := Option.some.inj (hqk'.symm.trans hqk)
    subst hqeq
    obtain ⟨dlo0, backLo, himLo, hdlo0, hbLo⟩ := array_index_mut_ok dots_lo k hlt
    have hdlo_eq : dlo0 = dlo := Option.some.inj (hdlo0.symm.trans hdlo)
    subst hdlo_eq
    obtain ⟨dhi0, backHi, himHi, hdhi0, hbHi⟩ := array_index_mut_ok dots_hi k hlt
    have hdhi_eq : dhi0 = dhi := Option.some.inj (hdhi0.symm.trans hdhi)
    subst hdhi_eq
    have hqk_idx := array_index_of_getElem? v k hqk
    obtain ⟨dd1, edd1, hdd1⟩ := dense_step hcur'.1 hroom cgj.1 cqk
    obtain ⟨dd3, edd3, hdd3⟩ := dense_step hcur'.2 hroom cgj.2 cqk
    let dots_lo1 := backLo dd1
    let dots_hi1 := backHi dd3
    have hinv' : ∀ j : Fin 4, ∃ dlo' dhi' qj,
        dots_lo1.val[j.val]? = some dlo' ∧ dots_hi1.val[j.val]? = some dhi' ∧ v.val[j.val]? = some qj ∧
        (if j.val < (Usize.wrapping_add k 1#usize).val then
          DenseVal dlo' (n + 1) (vLo j + absF gj.lo * absF qj) ∧
          DenseVal dhi' (n + 1) (vHi j + absF gj.hi * absF qj)
        else
          DenseVal dlo' n (vLo j) ∧ DenseVal dhi' n (vHi j)) := by
      intro j
      by_cases hjk : j.val = k.val
      · have hj : j = idx := Fin.ext hjk
        subst hj
        refine ⟨dd1, dd3, qk', (hbLo dd1).1, (hbHi dd3).1, hqk, ?_⟩
        rw [ite_eq_left (by omega)]
        exact ⟨hdd1, hdd3⟩
      · obtain ⟨dlo', dhi', qj, h1, h2, h3, h4⟩ := hinv j
        refine ⟨dlo', dhi', qj, by rw [(hbLo dd1).2 j.val hjk, h1],
          by rw [(hbHi dd3).2 j.val hjk, h2], h3, ?_⟩
        by_cases hltj : j.val < k.val
        · rw [ite_eq_left (by omega)]; simpa [hltj] using h4
        · rw [ite_eq_right (by omega)]; simpa [hltj] using h4
    obtain ⟨dloF, dhiF, hrec, hfin⟩ := ih (Usize.wrapping_add k 1#usize) n vLo vHi dots_lo1 dots_hi1
      (by omega) hroom hinv'
    have hbody : joint_base_g_loop0_loop0.body v gj dots_lo dots_hi k =
        Result.ok (ControlFlow.cont (dots_lo1, dots_hi1, Usize.wrapping_add k 1#usize)) := by
      simp only [joint_base_g_loop0_loop0.body, hlt', ↓reduceIte, himLo, hqk_idx, edd1,
        himHi, edd3, Aeneas.Std.uncurry, bind_ok, bind_lift, dots_lo1, dots_hi1]
    refine ⟨dloF, dhiF, ?_, hfin⟩
    unfold joint_base_g_loop0_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

theorem joint_base_loop0_refines
    (openings : Slice U8) (g : Array Decic 30#usize)
    (circle : Array (Array Quintic 21#usize) 4#usize)
    (hlen : openings.val.length = 19488)
    (hok : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val) 672) 672)
    (hg : ∀ j < 30, ∃ gj, g.val[j]? = some gj ∧ CanonG gj)
    (hcircle : ∀ k < 4, ∃ ck, circle.val[k]? = some ck ∧ ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q) :
    ∀ rem (j : Usize) (dots_lo dots_hi : Array DenseDot 4#usize) (vLo vHi : Fin 4 → F),
      1 ≤ j.val → j.val + rem = 27 →
      DotsPairOK (j.val - 1) vLo vHi dots_lo dots_hi →
      ∃ dlo' dhi',
        joint_base_g_loop0 openings g circle dots_lo dots_hi j = Result.ok (dlo', dhi') ∧
        DotsPairOK 26
          (fun k => vLo k + ∑ t ∈ Finset.range rem,
            let col := j.val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.lo * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0)
          (fun k => vHi k + ∑ t ∈ Finset.range rem,
            let col := j.val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.hi * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0)
          dlo' dhi' := by
  intro rem
  induction rem with
  | zero =>
    intro j dots_lo dots_hi vLo vHi hj1 hjr hdp
    have hge : ¬ j < BASE_COLS := by
      change ¬ j.val < BASE_COLS.val; unfold BASE_COLS; simp only [UScalar.ofNatCore_val_eq]; omega
    unfold joint_base_g_loop0
    rw [loop]
    simp only [joint_base_g_loop0.body, hge, ↓reduceIte, bind_ok]
    refine ⟨dots_lo, dots_hi, rfl, ?_⟩
    simpa [show j.val - 1 = 26 by omega] using hdp
  | succ rem ih =>
    intro j dots_lo dots_hi vLo vHi hj1 hjr hdp
    have hlt : j.val < 27 := by omega
    have hlt' : j < BASE_COLS := by
      change j.val < BASE_COLS.val; unfold BASE_COLS; simp only [UScalar.ofNatCore_val_eq]; exact hlt
    have hsz : 128 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 128#usize
    let i4j := Usize.wrapping_mul 4#usize j
    have hi4j : i4j.val = 4 * j.val := by
      rw [usize_wrap_mul_eq 4#usize j (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hj1' : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
      rw [usize_wrap_add_eq j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨v, ev, hv⟩ := lane_vals_f_refines 128#usize openings i4j circle hlen
      (by simp only [UScalar.ofNatCore_val_eq, hi4j]; omega)
      (by
        intro i hi l hl
        have h1 := wordsOK_opening_word ⟨i, hi⟩ (4 * j.val + l * 128) (by omega) (by omega) (hok ⟨i, hi⟩)
        simpa [UScalar.ofNatCore_val_eq, hi4j, Nat.add_assoc] using h1)
      hcircle
    obtain ⟨gj, hgj, cgj⟩ := hg j.val (by omega)
    have hgj_idx := array_index_of_getElem? g j hgj
    have hroom : (j.val - 1 + 1) * Refine.cap < 18446744073709551616 := by
      unfold Refine.cap; omega
    have hv_c : ∀ k : Fin 4, ∃ q, v.val[k.val]? = some q ∧ CanonF q := by
      intro k; obtain ⟨q, _, hq, _, cq, _⟩ := hv k; exact ⟨q, hq, cq⟩
    obtain ⟨dlo1, dhi1, hinner, hd1⟩ := joint_base_loop0_inner_refines v hv_c gj cgj 4 0#usize
      (j.val - 1) vLo vHi dots_lo dots_hi (by decide) hroom
      (by
        intro k
        obtain ⟨dlo, dhi, hdlo, hdhi, hvl, hvh⟩ := hdp k
        obtain ⟨qk, hqk, _⟩ := hv_c k
        exact ⟨dlo, dhi, qk, hdlo, hdhi, hqk, by simpa using And.intro hvl hvh⟩)
    let term (k : Fin 4) : F :=
      match circle.val[k.val]? with
      | some ck => ∑ i : Fin 21,
          match ck.val[i.val]? with
          | some c => absF c * hadamardF k
              (openingWord (bytes openings.val) i 0 ⟨j.val % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 1 ⟨j.val % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 2 ⟨j.val % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 3 ⟨j.val % 30, Nat.mod_lt _ (by decide)⟩)
          | none => 0
      | none => 0
    have hvk_eq : ∀ k : Fin 4, ∀ q, v.val[k.val]? = some q → absF q = term k := by
      intro k q hq
      obtain ⟨q', ck, hq', hck, _, vq'⟩ := hv k
      have hqe : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqe
      rw [vq']
      simp only [term, hck]
      apply Finset.sum_congr rfl; intro i _
      cases ck.val[i.val]? with
      | none => rfl
      | some c =>
        simp only [hadamardM_map_F, openingWord, show j.val % 30 = j.val from Nat.mod_eq_of_lt (by omega),
          hlt, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Lane).val = 3 by rfl,
          UScalar.ofNatCore_val_eq, hi4j]
        congr 2 <;> congr 2 <;> congr 1 <;> omega
    have hdp1 : DotsPairOK ((Usize.wrapping_add j 1#usize).val - 1)
        (fun k => vLo k + absF gj.lo * term k) (fun k => vHi k + absF gj.hi * term k) dlo1 dhi1 := by
      intro k
      obtain ⟨dlo, dhi, qk, h1, h2, h3, h4, h5⟩ := hd1 k
      rw [hvk_eq k qk h3] at h4 h5
      rw [show (Usize.wrapping_add j 1#usize).val - 1 = j.val - 1 + 1 by omega]
      exact ⟨dlo, dhi, h1, h2, h4, h5⟩
    obtain ⟨dloF, dhiF, hrec, hfin⟩ := ih (Usize.wrapping_add j 1#usize) dlo1 dhi1
      (fun k => vLo k + absF gj.lo * term k) (fun k => vHi k + absF gj.hi * term k)
      (by omega) (by omega) hdp1
    have hbody : joint_base_g_loop0.body openings g circle dots_lo dots_hi j =
        Result.ok (ControlFlow.cont (dlo1, dhi1, Usize.wrapping_add j 1#usize)) := by
      simp only [joint_base_g_loop0.body, hlt', ↓reduceIte, bind_lift, ev, hgj_idx, hinner,
        Aeneas.Std.uncurry, bind_ok, i4j]
    refine ⟨dloF, dhiF, ?_, ?_⟩
    · unfold joint_base_g_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      exact hrec
    · intro k
      obtain ⟨dlo, dhi, h1, h2, h3, h4⟩ := hfin k
      have hlo_eq : (vLo k + absF gj.lo * term k + ∑ t ∈ Finset.range rem,
            let col := (Usize.wrapping_add j 1#usize).val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.lo * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0) =
          vLo k + ∑ t ∈ Finset.range (rem + 1),
            let col := j.val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.lo * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0 := by
        rw [Finset.sum_range_succ']
        have hsum : (∑ t ∈ Finset.range rem,
            let col := (Usize.wrapping_add j 1#usize).val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.lo * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0) =
          ∑ t ∈ Finset.range rem,
            let col := j.val + (t + 1)
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.lo * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0 := by
          apply Finset.sum_congr rfl; intro t _
          dsimp only
          rw [show (Usize.wrapping_add j 1#usize).val + t = j.val + (t + 1) by omega]
        rw [hsum]
        simp only [Nat.add_zero, hgj, term]
        cases circle.val[k.val]? with
        | none => simp only [mul_zero, add_zero]
        | some ck => ring
      have hhi_eq : (vHi k + absF gj.hi * term k + ∑ t ∈ Finset.range rem,
            let col := (Usize.wrapping_add j 1#usize).val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.hi * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0) =
          vHi k + ∑ t ∈ Finset.range (rem + 1),
            let col := j.val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.hi * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0 := by
        rw [Finset.sum_range_succ']
        have hsum : (∑ t ∈ Finset.range rem,
            let col := (Usize.wrapping_add j 1#usize).val + t
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.hi * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0) =
          ∑ t ∈ Finset.range rem,
            let col := j.val + (t + 1)
            match g.val[col]?, circle.val[k.val]? with
            | some gj, some ck => absF gj.hi * ∑ i : Fin 21,
                match ck.val[i.val]? with
                | some c => absF c * hadamardF k
                    (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                    (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
                | none => 0
            | _, _ => 0 := by
          apply Finset.sum_congr rfl; intro t _
          dsimp only
          rw [show (Usize.wrapping_add j 1#usize).val + t = j.val + (t + 1) by omega]
        rw [hsum]
        simp only [Nat.add_zero, hgj, term]
        cases circle.val[k.val]? with
        | none => simp only [mul_zero, add_zero]
        | some ck => ring
      refine ⟨dlo, dhi, h1, h2, ?_, ?_⟩
      · dsimp only at h3 ⊢; rwa [← hlo_eq]
      · dsimp only at h4 ⊢; rwa [← hhi_eq]

theorem joint_base_loop1_refines
    (g : Array Decic 30#usize) (hg : ∀ j < 30, ∃ gj, g.val[j]? = some gj ∧ CanonG gj)
    (v_d v_h1 v_h2 : Array Quintic 4#usize)
    (hvd : ∀ k : Fin 4, ∃ q, v_d.val[k.val]? = some q ∧ CanonF q)
    (hvh1 : ∀ k : Fin 4, ∃ q, v_h1.val[k.val]? = some q ∧ CanonF q)
    (hvh2 : ∀ k : Fin 4, ∃ q, v_h2.val[k.val]? = some q ∧ CanonF q)
    (g27 g28 g29 : Decic) (hg27 : g.val[27]? = some g27) (hg28 : g.val[28]? = some g28)
    (hg29 : g.val[29]? = some g29) :
    ∀ rem (k : Usize) (vLo vHi : Fin 4 → F) (dots_lo dots_hi : Array DenseDot 4#usize),
      k.val + rem = 4 →
      (∀ j : Fin 4, ∃ dlo dhi qd qh1 qh2,
        dots_lo.val[j.val]? = some dlo ∧ dots_hi.val[j.val]? = some dhi ∧
        v_d.val[j.val]? = some qd ∧ v_h1.val[j.val]? = some qh1 ∧ v_h2.val[j.val]? = some qh2 ∧
        (if j.val < k.val then
          DenseVal dlo 29 (vLo j + absF g29.lo * absF qd + absF g27.lo * absF qh1 + absF g28.lo * absF qh2) ∧
          DenseVal dhi 29 (vHi j + absF g29.hi * absF qd + absF g27.hi * absF qh1 + absF g28.hi * absF qh2)
        else
          DenseVal dlo 26 (vLo j) ∧ DenseVal dhi 26 (vHi j))) →
      ∃ dlo' dhi',
        joint_base_g_loop1 g dots_lo dots_hi v_d v_h1 v_h2 k = Result.ok (dlo', dhi') ∧
        ∀ j : Fin 4, ∃ dlo dhi qd qh1 qh2,
          dlo'.val[j.val]? = some dlo ∧ dhi'.val[j.val]? = some dhi ∧
          v_d.val[j.val]? = some qd ∧ v_h1.val[j.val]? = some qh1 ∧ v_h2.val[j.val]? = some qh2 ∧
          DenseVal dlo 29 (vLo j + absF g29.lo * absF qd + absF g27.lo * absF qh1 + absF g28.lo * absF qh2) ∧
          DenseVal dhi 29 (vHi j + absF g29.hi * absF qd + absF g27.hi * absF qh1 + absF g28.hi * absF qh2) := by
  have cg27 : CanonG g27 := by obtain ⟨x, hx, cx⟩ := hg 27 (by omega); exact (Option.some.inj (hx.symm.trans hg27)) ▸ cx
  have cg28 : CanonG g28 := by obtain ⟨x, hx, cx⟩ := hg 28 (by omega); exact (Option.some.inj (hx.symm.trans hg28)) ▸ cx
  have cg29 : CanonG g29 := by obtain ⟨x, hx, cx⟩ := hg 29 (by omega); exact (Option.some.inj (hx.symm.trans hg29)) ▸ cx
  have ig27 := array_index_of_getElem? g 27#usize hg27
  have ig28 := array_index_of_getElem? g 28#usize hg28
  have ig29 := array_index_of_getElem? g 29#usize hg29
  intro rem
  induction rem with
  | zero =>
    intro k vLo vHi dots_lo dots_hi hkr hinv
    have hge : ¬ k < 4#usize := by change ¬ k.val < 4; omega
    unfold joint_base_g_loop1
    rw [loop]
    simp only [joint_base_g_loop1.body, hge, ↓reduceIte, bind_ok]
    refine ⟨dots_lo, dots_hi, rfl, fun j => ?_⟩
    obtain ⟨dlo, dhi, qd, qh1, qh2, h1, h2, h3, h4, h5, h6⟩ := hinv j
    exact ⟨dlo, dhi, qd, qh1, qh2, h1, h2, h3, h4, h5, by simpa [show j.val < k.val by omega] using h6⟩
  | succ rem ih =>
    intro k vLo vHi dots_lo dots_hi hkr hinv
    have hlt : k.val < 4 := by omega
    have hlt' : k < 4#usize := hlt
    have hsz : 4 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 4#usize
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [usize_wrap_add_eq k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    let idx : Fin 4 := ⟨k.val, hlt⟩
    obtain ⟨dlo, dhi, qd, qh1, qh2, hdlo, hdhi, hqd, hqh1, hqh2, hcur⟩ := hinv idx
    have hcur' : DenseVal dlo 26 (vLo idx) ∧ DenseVal dhi 26 (vHi idx) := by
      simpa [idx, Nat.lt_irrefl] using hcur
    have cqd : CanonF qd := by obtain ⟨x, hx, cx⟩ := hvd idx; exact (Option.some.inj (hx.symm.trans hqd)) ▸ cx
    have cqh1 : CanonF qh1 := by obtain ⟨x, hx, cx⟩ := hvh1 idx; exact (Option.some.inj (hx.symm.trans hqh1)) ▸ cx
    have cqh2 : CanonF qh2 := by obtain ⟨x, hx, cx⟩ := hvh2 idx; exact (Option.some.inj (hx.symm.trans hqh2)) ▸ cx
    have iqd := array_index_of_getElem? v_d k hqd
    have iqh1 := array_index_of_getElem? v_h1 k hqh1
    have iqh2 := array_index_of_getElem? v_h2 k hqh2
    obtain ⟨dlo0, backLo0, himLo0, hdlo0, hbLo0⟩ := array_index_mut_ok dots_lo k hlt
    have h0lo : dlo0 = dlo := Option.some.inj (hdlo0.symm.trans hdlo); subst h0lo
    obtain ⟨dd1, edd1, hdd1⟩ := dense_step hcur'.1 (by unfold Refine.cap; decide) cg29.1 cqd
    obtain ⟨dhi0, backHi0, himHi0, hdhi0, hbHi0⟩ := array_index_mut_ok dots_hi k hlt
    have h0hi : dhi0 = dhi := Option.some.inj (hdhi0.symm.trans hdhi); subst h0hi
    obtain ⟨dd3, edd3, hdd3⟩ := dense_step hcur'.2 (by unfold Refine.cap; decide) cg29.2 cqd
    let dots_lo1 := backLo0 dd1
    obtain ⟨dlo1, backLo1, himLo1, hdlo1, hbLo1⟩ := array_index_mut_ok dots_lo1 k hlt
    have h1lo : dlo1 = dd1 := Option.some.inj (hdlo1.symm.trans (hbLo0 dd1).1); subst dlo1
    obtain ⟨dd5, edd5, hdd5⟩ := dense_step hdd1 (by unfold Refine.cap; decide) cg27.1 cqh1
    let dots_hi1 := backHi0 dd3
    obtain ⟨dhi1, backHi1, himHi1, hdhi1, hbHi1⟩ := array_index_mut_ok dots_hi1 k hlt
    have h1hi : dhi1 = dd3 := Option.some.inj (hdhi1.symm.trans (hbHi0 dd3).1); subst dhi1
    obtain ⟨dd7, edd7, hdd7⟩ := dense_step hdd3 (by unfold Refine.cap; decide) cg27.2 cqh1
    let dots_lo2 := backLo1 dd5
    obtain ⟨dlo2, backLo2, himLo2, hdlo2, hbLo2⟩ := array_index_mut_ok dots_lo2 k hlt
    have h2lo : dlo2 = dd5 := Option.some.inj (hdlo2.symm.trans (hbLo1 dd5).1); subst dlo2
    obtain ⟨dd9, edd9, hdd9⟩ := dense_step hdd5 (by unfold Refine.cap; decide) cg28.1 cqh2
    let dots_hi2 := backHi1 dd7
    obtain ⟨dhi2, backHi2, himHi2, hdhi2, hbHi2⟩ := array_index_mut_ok dots_hi2 k hlt
    have h2hi : dhi2 = dd7 := Option.some.inj (hdhi2.symm.trans (hbHi1 dd7).1); subst dhi2
    obtain ⟨dd11, edd11, hdd11⟩ := dense_step hdd7 (by unfold Refine.cap; decide) cg28.2 cqh2
    let dots_lo3 := backLo2 dd9
    let dots_hi3 := backHi2 dd11
    have hlo3_ne : ∀ j, j ≠ k.val → dots_lo3.val[j]? = dots_lo.val[j]? := fun j hj => by
      rw [(hbLo2 dd9).2 j hj, (hbLo1 dd5).2 j hj, (hbLo0 dd1).2 j hj]
    have hhi3_ne : ∀ j, j ≠ k.val → dots_hi3.val[j]? = dots_hi.val[j]? := fun j hj => by
      rw [(hbHi2 dd11).2 j hj, (hbHi1 dd7).2 j hj, (hbHi0 dd3).2 j hj]
    have hinv' : ∀ j : Fin 4, ∃ dlo' dhi' qd' qh1' qh2',
        dots_lo3.val[j.val]? = some dlo' ∧ dots_hi3.val[j.val]? = some dhi' ∧
        v_d.val[j.val]? = some qd' ∧ v_h1.val[j.val]? = some qh1' ∧ v_h2.val[j.val]? = some qh2' ∧
        (if j.val < (Usize.wrapping_add k 1#usize).val then
          DenseVal dlo' 29 (vLo j + absF g29.lo * absF qd' + absF g27.lo * absF qh1' + absF g28.lo * absF qh2') ∧
          DenseVal dhi' 29 (vHi j + absF g29.hi * absF qd' + absF g27.hi * absF qh1' + absF g28.hi * absF qh2')
        else
          DenseVal dlo' 26 (vLo j) ∧ DenseVal dhi' 26 (vHi j)) := by
      intro j
      by_cases hjk : j.val = k.val
      · have hj : j = idx := Fin.ext hjk
        subst hj
        refine ⟨dd9, dd11, qd, qh1, qh2, (hbLo2 dd9).1, (hbHi2 dd11).1, hqd, hqh1, hqh2, ?_⟩
        rw [ite_eq_left (by omega)]
        exact ⟨hdd9, hdd11⟩
      · obtain ⟨dlo', dhi', qd', qh1', qh2', h1, h2, h3, h4, h5, h6⟩ := hinv j
        refine ⟨dlo', dhi', qd', qh1', qh2', by rw [hlo3_ne j.val hjk, h1],
          by rw [hhi3_ne j.val hjk, h2], h3, h4, h5, ?_⟩
        by_cases hltj : j.val < k.val
        · rw [ite_eq_left (by omega)]; simpa [hltj] using h6
        · rw [ite_eq_right (by omega)]; simpa [hltj] using h6
    obtain ⟨dloF, dhiF, hrec, hfin⟩ := ih (Usize.wrapping_add k 1#usize) vLo vHi dots_lo3 dots_hi3
      (by omega) hinv'
    have hbody : joint_base_g_loop1.body g v_d v_h1 v_h2 dots_lo dots_hi k =
        Result.ok (ControlFlow.cont (dots_lo3, dots_hi3, Usize.wrapping_add k 1#usize)) := by
      simp only [joint_base_g_loop1.body, hlt', ↓reduceIte, himLo0, ig29, iqd, edd1,
        himHi0, edd3, himLo1, ig27, iqh1, edd5, himHi1, edd7, himLo2, ig28, iqh2, edd9,
        himHi2, edd11, Aeneas.Std.uncurry, bind_ok, bind_lift,
        dots_lo1, dots_hi1, dots_lo2, dots_hi2, dots_lo3, dots_hi3]
    refine ⟨dloF, dhiF, ?_, hfin⟩
    unfold joint_base_g_loop1
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

theorem joint_base_loop2_refines
    (col0 : Array Quintic 4#usize) (hcol0 : ∀ k : Fin 4, ∃ q, col0.val[k.val]? = some q ∧ CanonF q)
    (dots_lo dots_hi : Array DenseDot 4#usize) (vLo vHi : Fin 4 → F)
    (hd : DotsPairOK 29 vLo vHi dots_lo dots_hi) :
    ∀ rem (start : Usize) (res : Array Decic 4#usize),
      start.val + rem = 4 →
      (∀ k : Fin 4, k.val < start.val → ∃ d q0, res.val[k.val]? = some d ∧ col0.val[k.val]? = some q0 ∧
        CanonG d ∧ absG d = algebraMap F G (vLo k + absF q0) + AdjoinRoot.root (quadratic F) * algebraMap F G (vHi k)) →
      ∃ res', joint_base_g_loop2 { start := start, «end» := 4#usize } col0 dots_lo dots_hi res = Result.ok res' ∧
        ∀ k : Fin 4, ∃ d q0, res'.val[k.val]? = some d ∧ col0.val[k.val]? = some q0 ∧
          CanonG d ∧ absG d = algebraMap F G (vLo k + absF q0) + AdjoinRoot.root (quadratic F) * algebraMap F G (vHi k) := by
  intro rem
  induction rem with
  | zero =>
    intro start res hsr hpre
    have hnext := range_next_ge start 4#usize (by change 4 ≤ start.val; omega)
    have hbody : joint_base_g_loop2.body col0 dots_lo dots_hi { start := start, «end» := 4#usize } res =
        Result.ok (ControlFlow.done res) := by
      simp only [joint_base_g_loop2.body, hnext, Aeneas.Std.uncurry, bind_ok]
    unfold joint_base_g_loop2
    rw [loop]
    simp only [hbody, bind_ok]
    exact ⟨res, rfl, fun k => hpre k (by omega)⟩
  | succ rem ih =>
    intro start res hsr hpre
    have hlt : start.val < 4 := by omega
    have hnext := range_next_lt start 4#usize (by change start.val < 4; omega)
    have hsz : 4 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 4#usize
    have hinc : (inc start).val = start.val + 1 := by
      rw [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    let idx : Fin 4 := ⟨start.val, hlt⟩
    obtain ⟨dlo, dhi, hdlo, hdhi, hvlo, hvhi⟩ := hd idx
    obtain ⟨q0, hq0, cq0⟩ := hcol0 idx
    have idlo := array_index_of_getElem? dots_lo start hdlo
    have idhi := array_index_of_getElem? dots_hi start hdhi
    have iq0 := array_index_of_getElem? col0 start hq0
    obtain ⟨qlo, eqlo, cqlo, vqlo⟩ := dense_done hvlo
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_add qlo q0 cqlo cq0
    obtain ⟨qhi, eqhi, cqhi, vqhi⟩ := dense_done hvhi
    let dNew : Decic := { lo := q2, hi := qhi }
    have edNew : Decic.new q2 qhi = Result.ok dNew := rfl
    obtain ⟨res1, eres1, hres1_eq, hres1_ne⟩ := array_update_ok res start dNew hlt
    have hpre' : ∀ k : Fin 4, k.val < (inc start).val → ∃ d q0',
        res1.val[k.val]? = some d ∧ col0.val[k.val]? = some q0' ∧
        CanonG d ∧ absG d = algebraMap F G (vLo k + absF q0') + AdjoinRoot.root (quadratic F) * algebraMap F G (vHi k) := by
      intro k hk
      by_cases hks : k.val = start.val
      · have hki : k = idx := Fin.ext hks
        subst hki
        refine ⟨dNew, q0, hres1_eq, hq0, ⟨cq2, cqhi⟩, ?_⟩
        simp only [absG, dNew, vq2, vqlo, vqhi]
      · obtain ⟨d, q0', h1, h2, h3, h4⟩ := hpre k (by omega)
        exact ⟨d, q0', by rw [hres1_ne k.val hks, h1], h2, h3, h4⟩
    obtain ⟨res', hrec, hfin⟩ := ih (inc start) res1 (by omega) hpre'
    have hbody : joint_base_g_loop2.body col0 dots_lo dots_hi { start := start, «end» := 4#usize } res =
        Result.ok (ControlFlow.cont ({ start := inc start, «end» := 4#usize }, res1)) := by
      simp only [joint_base_g_loop2.body, hnext, Aeneas.Std.uncurry, idlo, eqlo, iq0, eq2,
        idhi, eqhi, edNew, eres1, bind_ok]
    refine ⟨res', ?_, hfin⟩
    unfold joint_base_g_loop2
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

theorem array4_eq_make {α : Type} (a : Array α 4#usize) (c0 c1 c2 c3 : α)
    (h0 : a.val[0]? = some c0) (h1 : a.val[1]? = some c1)
    (h2 : a.val[2]? = some c2) (h3 : a.val[3]? = some c3) :
    a = Array.make 4#usize [c0, c1, c2, c3] := by
  apply Aeneas.Std.Array.ext
  have hlen : a.val.length = 4 := a.property
  simp only [Array.make_val]
  generalize a.val = l at hlen h0 h1 h2 h3 ⊢
  match l with
  | [x0, x1, x2, x3] =>
    simp at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

theorem joint_base_g_refines
    (openings : Slice U8) (g : Array Decic 30#usize)
    (circle : Array (Array Quintic 21#usize) 4#usize)
    (hlen : openings.val.length = 19488)
    (hok : ∀ i : Fin 21, wordsOK (slice (bytes openings.val) (928 * i.val) 672) 672)
    (hg : ∀ j < 30, ∃ gj, g.val[j]? = some gj ∧ CanonG gj)
    (hcircle : ∀ k < 4, ∃ ck, circle.val[k]? = some ck ∧ ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q) :
    ∃ c0 c1 c2 c3,
      joint_base_g openings g circle = Result.ok (.Ok (Array.make 4#usize [c0, c1, c2, c3])) ∧
      CanonG c0 ∧ CanonG c1 ∧ CanonG c2 ∧ CanonG c3 ∧
      ∀ k : Fin 4, ∃ ck, circle.val[k.val]? = some ck ∧
        absG (([c0, c1, c2, c3] : List Decic)[k.val]?.getD Decic.ZERO) =
          ∑ i : Fin 21,
            match ck.val[i.val]? with
            | some w =>
              algebraMap F G (absF w) *
                hadamardG k
                  (algebraMap F G (openingWord (bytes openings.val) i 0 0) +
                    ∑ j : Fin 29,
                      absG (g.val[j.val + 1]?.getD Decic.ZERO) *
                        algebraMap F G (openingWord (bytes openings.val) i 0 j.succ))
                  (algebraMap F G (openingWord (bytes openings.val) i 1 0) +
                    ∑ j : Fin 29,
                      absG (g.val[j.val + 1]?.getD Decic.ZERO) *
                        algebraMap F G (openingWord (bytes openings.val) i 1 j.succ))
                  (algebraMap F G (openingWord (bytes openings.val) i 2 0) +
                    ∑ j : Fin 29,
                      absG (g.val[j.val + 1]?.getD Decic.ZERO) *
                        algebraMap F G (openingWord (bytes openings.val) i 2 j.succ))
                  (algebraMap F G (openingWord (bytes openings.val) i 3 0) +
                    ∑ j : Fin 29,
                      absG (g.val[j.val + 1]?.getD Decic.ZERO) *
                        algebraMap F G (openingWord (bytes openings.val) i 3 j.succ))
            | none => 0 := by
  have hlen_eq : Slice.len openings = 19488#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hlen])
  have hne_false : (Slice.len openings != 19488#usize) = false := by simp [hlen_eq]
  obtain ⟨col0, ecol0, hcol0⟩ := lane_vals_f_refines 128#usize openings 0#usize circle hlen
    (by decide)
    (by
      intro i hi l hl
      have h1 := wordsOK_opening_word ⟨i, hi⟩ (l * 128) (by omega) (by omega) (hok ⟨i, hi⟩)
      simpa [UScalar.ofNatCore_val_eq, Nat.add_zero] using h1)
    hcircle
  obtain ⟨dd0, edd0, hdd0⟩ := dense_init
  let ddArr := Array.make 4#usize [dd0, dd0, dd0, dd0]
  have hdp0 : DotsPairOK 0 (fun _ => 0) (fun _ => 0) ddArr ddArr := by
    intro k
    have hk : ddArr.val[k.val]? = some dd0 := by fin_cases k <;> rfl
    exact ⟨dd0, dd0, hk, hk, hdd0, hdd0⟩
  obtain ⟨dlo0, dhi0, hloop0, hdp_mid⟩ := joint_base_loop0_refines openings g circle hlen hok hg hcircle
    26 1#usize ddArr ddArr (fun _ => 0) (fun _ => 0) (by decide) (by decide) hdp0
  have hbase108 : Usize.wrapping_mul 4#usize BASE_COLS = 108#usize := by
    unfold BASE_COLS; apply UScalar.eq_of_val_eq
    have hsz := UScalar.hSize 532#usize
    rw [Usize.wrapping_mul_val_eq]
    simp only [UScalar.ofNatCore_val_eq] at hsz ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have h532 : Usize.wrapping_add 512#usize 20#usize = 532#usize := by
    apply UScalar.eq_of_val_eq
    have hsz := UScalar.hSize 532#usize
    rw [Usize.wrapping_add_val_eq]
    simp only [UScalar.ofNatCore_val_eq] at hsz ⊢
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨vd, evd, hvd⟩ := ext_col_vals_f_refines 128#usize openings 108#usize circle hlen
    (by decide)
    (by
      intro m' hm' i hi l hl
      have h1 := wordsOK_opening_word ⟨i, hi⟩ (108 + 4 * m' + l * 128) (by omega) (by omega) (hok ⟨i, hi⟩)
      simpa [UScalar.ofNatCore_val_eq, Nat.add_assoc] using h1)
    hcircle
  obtain ⟨vh1, evh1, hvh1⟩ := ext_col_vals_f_refines 40#usize openings 512#usize circle hlen
    (by decide)
    (by
      intro m' hm' i hi l hl
      have h1 := wordsOK_opening_word ⟨i, hi⟩ (512 + 4 * m' + l * 40) (by omega) (by omega) (hok ⟨i, hi⟩)
      simpa [UScalar.ofNatCore_val_eq, Nat.add_assoc] using h1)
    hcircle
  obtain ⟨vh2, evh2, hvh2⟩ := ext_col_vals_f_refines 40#usize openings 532#usize circle hlen
    (by decide)
    (by
      intro m' hm' i hi l hl
      have h1 := wordsOK_opening_word ⟨i, hi⟩ (532 + 4 * m' + l * 40) (by omega) (by omega) (hok ⟨i, hi⟩)
      simpa [UScalar.ofNatCore_val_eq, Nat.add_assoc] using h1)
    hcircle
  obtain ⟨g27, hg27, _⟩ := hg 27 (by omega)
  obtain ⟨g28, hg28, _⟩ := hg 28 (by omega)
  obtain ⟨g29, hg29, _⟩ := hg 29 (by omega)
  let vLo0 (k : Fin 4) : F :=
    0 + ∑ t ∈ Finset.range 26,
      let col := (1#usize).val + t
      match g.val[col]?, circle.val[k.val]? with
      | some gj, some ck => absF gj.lo * ∑ i : Fin 21,
          match ck.val[i.val]? with
          | some c => absF c * hadamardF k
              (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
          | none => 0
      | _, _ => 0
  let vHi0 (k : Fin 4) : F :=
    0 + ∑ t ∈ Finset.range 26,
      let col := (1#usize).val + t
      match g.val[col]?, circle.val[k.val]? with
      | some gj, some ck => absF gj.hi * ∑ i : Fin 21,
          match ck.val[i.val]? with
          | some c => absF c * hadamardF k
              (openingWord (bytes openings.val) i 0 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 1 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 2 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
              (openingWord (bytes openings.val) i 3 ⟨col % 30, Nat.mod_lt _ (by decide)⟩)
          | none => 0
      | _, _ => 0
  have hvd_c : ∀ k : Fin 4, ∃ q, vd.val[k.val]? = some q ∧ CanonF q := fun k => by
    obtain ⟨q, _, hq, _, cq, _⟩ := hvd k; exact ⟨q, hq, cq⟩
  have hvh1_c : ∀ k : Fin 4, ∃ q, vh1.val[k.val]? = some q ∧ CanonF q := fun k => by
    obtain ⟨q, _, hq, _, cq, _⟩ := hvh1 k; exact ⟨q, hq, cq⟩
  have hvh2_c : ∀ k : Fin 4, ∃ q, vh2.val[k.val]? = some q ∧ CanonF q := fun k => by
    obtain ⟨q, _, hq, _, cq, _⟩ := hvh2 k; exact ⟨q, hq, cq⟩
  obtain ⟨dlo1, dhi1, hloop1, hd1⟩ := joint_base_loop1_refines g hg vd vh1 vh2 hvd_c hvh1_c hvh2_c
    g27 g28 g29 hg27 hg28 hg29 4 0#usize vLo0 vHi0 dlo0 dhi0 (by decide)
    (by
      intro k
      obtain ⟨dlo, dhi, h1, h2, h3, h4⟩ := hdp_mid k
      obtain ⟨qd, hqd, _⟩ := hvd_c k
      obtain ⟨qh1, hqh1, _⟩ := hvh1_c k
      obtain ⟨qh2, hqh2, _⟩ := hvh2_c k
      exact ⟨dlo, dhi, qd, qh1, qh2, h1, h2, hqd, hqh1, hqh2, by
        simp only [UScalar.ofNatCore_val_eq, Nat.not_lt_zero, ↓reduceIte]; exact ⟨h3, h4⟩⟩)
  let colSum (k : Fin 4) (col : Col) : F :=
    match circle.val[k.val]? with
    | some ck => ∑ i : Fin 21,
        match ck.val[i.val]? with
        | some w => absF w * hadamardF k
            (openingWord (bytes openings.val) i 0 col)
            (openingWord (bytes openings.val) i 1 col)
            (openingWord (bytes openings.val) i 2 col)
            (openingWord (bytes openings.val) i 3 col)
        | none => 0
    | none => 0
  have hcol0_eq : ∀ k : Fin 4, ∀ q, col0.val[k.val]? = some q → absF q = colSum k 0 := by
    intro k q hq
    obtain ⟨q', ck, hq', hck, _, vq'⟩ := hcol0 k
    have := Option.some.inj (hq'.symm.trans hq); subst this
    rw [vq']; simp only [colSum, hck]
    apply Finset.sum_congr rfl; intro i _
    cases ck.val[i.val]? with
    | none => rfl
    | some w =>
      simp only [hadamardM_map_F, openingWord, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Lane).val = 3 by rfl, UScalar.ofNatCore_val_eq]
      congr 2 <;> congr 2 <;> congr 1 <;> omega
  have hvd_eq : ∀ k : Fin 4, ∀ q, vd.val[k.val]? = some q → absF q = colSum k ⟨29, by decide⟩ := by
    intro k q hq
    obtain ⟨q', ck, hq', hck, _, vq'⟩ := hvd k
    have := Option.some.inj (hq'.symm.trans hq); subst this
    rw [vq']; simp only [colSum, hck]
    apply Finset.sum_congr rfl; intro i _
    cases ck.val[i.val]? with
    | none => rfl
    | some w =>
      simp only [openingWord, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Lane).val = 3 by rfl, UScalar.ofNatCore_val_eq]
      congr 1 <;> congr 1 <;> omega
  have hvh1_eq : ∀ k : Fin 4, ∀ q, vh1.val[k.val]? = some q → absF q = colSum k ⟨27, by decide⟩ := by
    intro k q hq
    obtain ⟨q', ck, hq', hck, _, vq'⟩ := hvh1 k
    have := Option.some.inj (hq'.symm.trans hq); subst this
    rw [vq']; simp only [colSum, hck]
    apply Finset.sum_congr rfl; intro i _
    cases ck.val[i.val]? with
    | none => rfl
    | some w =>
      simp only [openingWord, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Lane).val = 3 by rfl, UScalar.ofNatCore_val_eq]
      congr 1 <;> congr 1 <;> omega
  have hvh2_eq : ∀ k : Fin 4, ∀ q, vh2.val[k.val]? = some q → absF q = colSum k ⟨28, by decide⟩ := by
    intro k q hq
    obtain ⟨q', ck, hq', hck, _, vq'⟩ := hvh2 k
    have := Option.some.inj (hq'.symm.trans hq); subst this
    rw [vq']; simp only [colSum, hck]
    apply Finset.sum_congr rfl; intro i _
    cases ck.val[i.val]? with
    | none => rfl
    | some w =>
      simp only [openingWord, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Lane).val = 3 by rfl, UScalar.ofNatCore_val_eq]
      congr 1 <;> congr 1 <;> omega
  let vLoF (k : Fin 4) : F :=
    ∑ j : Fin 29, absF (g.val[j.val + 1]?.getD Decic.ZERO).lo * colSum k j.succ
  let vHiF (k : Fin 4) : F :=
    ∑ j : Fin 29, absF (g.val[j.val + 1]?.getD Decic.ZERO).hi * colSum k j.succ
  have hdp_fin : DotsPairOK 29 vLoF vHiF dlo1 dhi1 := by
    intro k
    obtain ⟨dlo, dhi, qd, qh1, qh2, h1, h2, h3, h4, h5, h6, h7⟩ := hd1 k
    rw [hvd_eq k qd h3, hvh1_eq k qh1 h4, hvh2_eq k qh2 h5] at h6 h7
    have hsplit : ∀ (proj : Decic → Quintic),
        (∑ j : Fin 29, absF (proj (g.val[j.val + 1]?.getD Decic.ZERO)) * colSum k j.succ) =
        (∑ t ∈ Finset.range 26,
          match g.val[1 + t]?, circle.val[k.val]? with
          | some gj, some ck => absF (proj gj) * ∑ i : Fin 21,
              match ck.val[i.val]? with
              | some c => absF c * hadamardF k
                  (openingWord (bytes openings.val) i 0 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
                  (openingWord (bytes openings.val) i 1 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
                  (openingWord (bytes openings.val) i 2 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
                  (openingWord (bytes openings.val) i 3 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
              | none => 0
          | _, _ => 0) +
        absF (proj g29) * colSum k ⟨29, by decide⟩ +
        absF (proj g27) * colSum k ⟨27, by decide⟩ +
        absF (proj g28) * colSum k ⟨28, by decide⟩ := by
      intro proj
      let f : ℕ → F := fun t =>
        if h : t < 29 then
          absF (proj (g.val[t + 1]?.getD Decic.ZERO)) * colSum k ⟨t + 1, by omega⟩
        else 0
      have hfin29 : (∑ j : Fin 29, absF (proj (g.val[j.val + 1]?.getD Decic.ZERO)) * colSum k j.succ) =
          ∑ t ∈ Finset.range 29, f t := by
        rw [← Fin.sum_univ_eq_sum_range f 29]
        apply Finset.sum_congr rfl; intro j _
        simp [f, j.isLt, Fin.succ]
      rw [hfin29, show Finset.range 29 = Finset.range (26 + 3) from rfl, Finset.sum_range_add]
      have htail : (∑ x ∈ Finset.range 3, f (26 + x)) =
          absF (proj g27) * colSum k ⟨27, by decide⟩ +
          absF (proj g28) * colSum k ⟨28, by decide⟩ +
          absF (proj g29) * colSum k ⟨29, by decide⟩ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hf0 : f (26 + 0) = absF (proj g27) * colSum k ⟨27, by decide⟩ := by
          simp only [f, show 26 + 0 < 29 by decide, ↓reduceDIte, show 26 + 0 + 1 = 27 by decide, hg27, Option.getD_some]
        have hf1 : f (26 + 1) = absF (proj g28) * colSum k ⟨28, by decide⟩ := by
          simp only [f, show 26 + 1 < 29 by decide, ↓reduceDIte, show 26 + 1 + 1 = 28 by decide, hg28, Option.getD_some]
        have hf2 : f (26 + 2) = absF (proj g29) * colSum k ⟨29, by decide⟩ := by
          simp only [f, show 26 + 2 < 29 by decide, ↓reduceDIte, show 26 + 2 + 1 = 29 by decide, hg29, Option.getD_some]
        rw [hf0, hf1, hf2]
      have hhead : (∑ x ∈ Finset.range 26, f x) =
          ∑ t ∈ Finset.range 26,
          match g.val[1 + t]?, circle.val[k.val]? with
          | some gj, some ck => absF (proj gj) * ∑ i : Fin 21,
              match ck.val[i.val]? with
              | some c => absF c * hadamardF k
                  (openingWord (bytes openings.val) i 0 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
                  (openingWord (bytes openings.val) i 1 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
                  (openingWord (bytes openings.val) i 2 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
                  (openingWord (bytes openings.val) i 3 ⟨(1 + t) % 30, Nat.mod_lt _ (by decide)⟩)
              | none => 0
          | _, _ => 0 := by
        apply Finset.sum_congr rfl; intro t ht
        have ht26 : t < 26 := Finset.mem_range.mp ht
        obtain ⟨gj, hgj, _⟩ := hg (t + 1) (by omega)
        have hidx : 1 + t = t + 1 := by omega
        have hmod : (1 + t) % 30 = t + 1 := by omega
        simp only [f, show t < 29 by omega, ↓reduceDIte, hidx, hgj, Option.getD_some, colSum]
        cases circle.val[k.val]? with
        | none => simp
        | some ck =>
          congr 1
          apply Finset.sum_congr rfl; intro i _
          cases ck.val[i.val]? with
          | none => rfl
          | some c =>
            have hfin : (⟨(t + 1) % 30, Nat.mod_lt _ (by decide)⟩ : Col) = ⟨t + 1, by omega⟩ :=
              Fin.ext (Nat.mod_eq_of_lt (by omega))
            rw [hfin]
      rw [htail, hhead]; ring
    refine ⟨dlo, dhi, h1, h2, ?_, ?_⟩
    · convert h6 using 1
      simpa only [vLoF, vLo0, UScalar.ofNatCore_val_eq, zero_add] using hsplit Decic.lo
    · convert h7 using 1
      simpa only [vHiF, vHi0, UScalar.ofNatCore_val_eq, zero_add] using hsplit Decic.hi
  have hcol0_c : ∀ k : Fin 4, ∃ q, col0.val[k.val]? = some q ∧ CanonF q := fun k => by
    obtain ⟨q, _, hq, _, cq, _⟩ := hcol0 k; exact ⟨q, hq, cq⟩
  obtain ⟨res, hloop2, hres⟩ := joint_base_loop2_refines col0 hcol0_c dlo1 dhi1 vLoF vHiF hdp_fin
    4 0#usize (Array.repeat 4#usize Decic.ZERO) (by decide) (by intro k hk; simp at hk)
  obtain ⟨c0, q00, hc0, _, cc0, _⟩ := hres 0
  obtain ⟨c1, q01, hc1, _, cc1, _⟩ := hres 1
  obtain ⟨c2, q02, hc2, _, cc2, _⟩ := hres 2
  obtain ⟨c3, q03, hc3, _, cc3, _⟩ := hres 3
  have hres_eq : res = Array.make 4#usize [c0, c1, c2, c3] := array4_eq_make res c0 c1 c2 c3 hc0 hc1 hc2 hc3
  refine ⟨c0, c1, c2, c3, ?_, cc0, cc1, cc2, cc3, ?_⟩
  · simp only [joint_base_g, openings_bytes_ok, hne_false, Bool.false_eq_true, ↓reduceIte,
      ecol0, edd0, hloop0, hbase108, evd, c1_leaf_bytes_ok, evh1, h532, evh2, hloop1, hloop2,
      Aeneas.Std.uncurry, bind_ok, bind_lift, ddArr, hres_eq]
  · intro k
    obtain ⟨d, q0, hd, hq0, _, vd_eq⟩ := hres k
    obtain ⟨ck, hck, _⟩ := hcircle k.val k.isLt
    have hdk : ([c0, c1, c2, c3] : List Decic)[k.val]?.getD Decic.ZERO = d := by
      have : res.val[k.val]? = ([c0, c1, c2, c3] : List Decic)[k.val]? := by rw [hres_eq]; rfl
      rw [← this, hd]; rfl
    refine ⟨ck, hck, ?_⟩
    rw [hdk, vd_eq, hcol0_eq k q0 hq0]
    simp only [vLoF, vHiF, map_add, map_sum, map_mul, Finset.mul_sum]
    have hcombine :
        (∑ j : Fin 29, algebraMap F G (absF (g.val[j.val + 1]?.getD Decic.ZERO).lo) * algebraMap F G (colSum k j.succ)) +
        algebraMap F G (colSum k 0) +
        (∑ j : Fin 29, AdjoinRoot.root (quadratic F) * (algebraMap F G (absF (g.val[j.val + 1]?.getD Decic.ZERO).hi) * algebraMap F G (colSum k j.succ))) =
        algebraMap F G (colSum k 0) +
        ∑ j : Fin 29, absG (g.val[j.val + 1]?.getD Decic.ZERO) * algebraMap F G (colSum k j.succ) := by
      rw [add_comm _ (algebraMap F G (colSum k 0)), add_assoc, ← Finset.sum_add_distrib]
      apply congrArg (algebraMap F G (colSum k 0) + ·)
      apply Finset.sum_congr rfl; intro j _
      simp only [absG]; ring
    rw [hcombine]
    simp only [colSum, hck, map_sum]
    have hpull : ∀ j : Fin 29,
        absG (g.val[j.val + 1]?.getD Decic.ZERO) *
          ∑ i : Fin 21, algebraMap F G (match ck.val[i.val]? with
            | some w => absF w * hadamardF k
                (openingWord (bytes openings.val) i 0 j.succ)
                (openingWord (bytes openings.val) i 1 j.succ)
                (openingWord (bytes openings.val) i 2 j.succ)
                (openingWord (bytes openings.val) i 3 j.succ)
            | none => 0) =
        ∑ i : Fin 21, absG (g.val[j.val + 1]?.getD Decic.ZERO) *
          algebraMap F G (match ck.val[i.val]? with
            | some w => absF w * hadamardF k
                (openingWord (bytes openings.val) i 0 j.succ)
                (openingWord (bytes openings.val) i 1 j.succ)
                (openingWord (bytes openings.val) i 2 j.succ)
                (openingWord (bytes openings.val) i 3 j.succ)
            | none => 0) := fun j => Finset.mul_sum _ _ _
    simp_rw [hpull]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    cases ck.val[i.val]? with
    | none => simp
    | some w =>
      simp only [map_mul, hadamardF_map_G]
      have hhad_add : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : G,
          hadamardG k (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) =
          hadamardG k a0 a1 a2 a3 + hadamardG k b0 b1 b2 b3 := by
        intro a0 a1 a2 a3 b0 b1 b2 b3; fin_cases k <;> simp only [hadamardG] <;> ring
      have hhad_sum : ∀ (f0 f1 f2 f3 : Fin 29 → G),
          hadamardG k (∑ j : Fin 29, f0 j) (∑ j : Fin 29, f1 j) (∑ j : Fin 29, f2 j) (∑ j : Fin 29, f3 j) =
          ∑ j : Fin 29, hadamardG k (f0 j) (f1 j) (f2 j) (f3 j) := by
        intro f0 f1 f2 f3
        fin_cases k <;> simp only [hadamardG, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hhad_mul : ∀ (c a0 a1 a2 a3 : G),
          hadamardG k (c * a0) (c * a1) (c * a2) (c * a3) = c * hadamardG k a0 a1 a2 a3 := by
        intro c a0 a1 a2 a3; fin_cases k <;> simp only [hadamardG] <;> ring
      rw [hhad_add, hhad_sum]
      simp_rw [hhad_mul]
      rw [mul_add, Finset.mul_sum]
      apply congrArg (algebraMap F G (absF w) * hadamardG k _ _ _ _ + ·)
      apply Finset.sum_congr rfl; intro j _; ring

#print axioms dense_done
#print axioms joint_base_g_refines
end
end V2.Refine.OnlineProof
