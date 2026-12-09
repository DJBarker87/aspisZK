import PlatformWord
import G37Sponge
import CompilerRowPoseidonPerm2_25
import AspisTraceLinkParts
import AspisHonestHashChain
import AspisHonestNodeTrace

/-!
# CpTrace (2a) Part 1: Round-by-Round Poseidon2 Block Equivalence (`CpTracePoseidon`)

Proves that every 16×16 Poseidon2 block written by the emitted `ProverAspis` pair-forest
copy builder (`pair_forest_copy_builder.perm` + `aspis_r0_block_writer_copies.write_block`)
agrees cell-for-cell (all 16 rows × 16 columns) under `absM31PA` with G32's
`AspisRefine.HonestPoseidonTrace.fill` / `states`:
1. `perm_eq_honestPoseidonStates`: all 11 committed round states (`r : Fin 11`, rows 1..11)
   equal `HonestPoseidonTrace.states (absStatePA pre) (absStatePA ab) (r + 1)`.
2. `blockVal_eq_honestPoseidon`: all 16 rows × 16 columns of `BlockVal pre ab rounds`
   match row 0 = `pre`, rows 1..11 = `states`, row 12 = `ab`, rows 13..15 = `0`.
3. Generic per-block-kind lemmas:
   - `sponge_block_eq_hashChain` (sponge blocks: owner, input, nullifier, recipient, change),
   - `node_block_eq_nodeTrace` (node-compression blocks: membership, output pair, append),
   - `zero_block_eq_zeroStates` (withdrawal recipient blocks 27..29).

32-bit compliant: no `System.Platform.numBits = 64`, uses `PlatformWord.platformWord_holds`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpTrace

open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open AspisV8R15.ExactTowerBase
open AspisRefine.G37
open AspisRefine.TraceLink
open AspisRefine.HonestPoseidonTrace
open R0P

attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.poseidonPermutation R0P.poseidonTransition R0P.nodeCompress

private theorem arr_get_val {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Nat) :
    a.val[i]! = a[i]! := (Array.getElem!_Nat_eq a i).symm

private theorem htweak_m31 : ((1095962629 : Nat) : M31Exact) = -(1051521018 : M31Exact) := by
  apply eq_neg_of_add_eq_zero_left
  rw [show (1051521018 : M31Exact) = ((1051521018 : Nat) : M31Exact) from Nat.cast_ofNat.symm,
    ← Nat.cast_add, show (1095962629 + 1051521018 : Nat) = 2147483647 from rfl]
  exact ZMod.natCast_self 2147483647

private theorem absIn25_cast_eq (pre ab : Nat → Nat) (j : Fin 16) :
    ((I2.absIn25 pre ab j.val : Nat) : M31Exact) =
      if j.val < 8 then (pre j.val : M31Exact) + (ab j.val : M31Exact) else (pre j.val : M31Exact) := by
  unfold I2.absIn25 I2.pM25
  by_cases hj : j.val < 8
  · rw [if_pos hj, if_pos hj, I3.natcast_mod25 charP25_M31Exact, Nat.cast_add]
  · rw [if_neg hj, if_neg hj]

private theorem applyRound25_cast_eq (s : Nat → Nat) (r : Fin 22) (j : Fin 16) :
    ((I2.applyRound25 s r.val j.val : Nat) : M31Exact) =
      R0P.poseidonApplyRound r (fun i => (s i.val : M31Exact)) j := by
  unfold I2.applyRound25 R0P.poseidonApplyRound
  by_cases h4 : r.val < 4
  · rw [if_pos h4, dif_pos h4, fullRound25_cast_eq]
    congr 1; funext i
    exact extInit_const_eq ⟨r.val, h4⟩ i
  · rw [if_neg h4, dif_neg h4]
    by_cases h18 : r.val < 18
    · have h18' : r.val < 4 + 14 := by omega
      rw [if_pos h18, dif_pos h18', intRound25_cast_eq]
      congr 1
      exact int_const_eq ⟨r.val - 4, by omega⟩
    · have h18' : ¬ r.val < 4 + 14 := by omega
      rw [if_neg h18, dif_neg h18', fullRound25_cast_eq]
      congr 1; funext i
      have hfin : r.val - 4 - 14 = r.val - 18 := by omega
      have hlt4 : r.val - 18 < 4 := by omega
      simpa only [hfin] using extFinal_const_eq ⟨r.val - 18, hlt4⟩ i

private theorem leadPair25_cast_eq (pre ab : Nat → Nat) (j : Fin 16) :
    ((I2.leadPair25 pre ab
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) j.val : Nat) : M31Exact) =
      R0P.poseidonLeadingPair (fun i => (pre i.val : M31Exact)) (fun i => (ab i.val : M31Exact)) j := by
  unfold I2.leadPair25 R0P.poseidonLeadingPair
  rw [fullRound25_cast_eq]
  have h1 : (fun i : Fin 16 => ((I2.fullRound25 (I2.extLin25 (I2.absIn25 pre ab))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)) i.val : Nat) : M31Exact)) =
      R0P.poseidonFullRound
        (R0P.poseidonExternalLinear fun lane : Fin 16 =>
          if lane.val < 8 then (pre lane.val : M31Exact) + (ab lane.val : M31Exact)
          else (pre lane.val : M31Exact))
        (R0P.poseidonExternalInitial 0) := by
    funext i
    rw [fullRound25_cast_eq]
    have h0 : (fun k : Fin 16 => ((I2.extLin25 (I2.absIn25 pre ab) k.val : Nat) : M31Exact)) =
        R0P.poseidonExternalLinear (fun lane : Fin 16 =>
          if lane.val < 8 then (pre lane.val : M31Exact) + (ab lane.val : M31Exact)
          else (pre lane.val : M31Exact)) := by
      funext k
      rw [I3.extLin_cast25 charP25_M31Exact _ k.val k.isLt, poseidonExternal_eq_r0p]
      congr 1; funext lane
      exact absIn25_cast_eq pre ab lane
    rw [h0]
    congr 1; funext k
    exact extInit_const_eq 0 k
  rw [h1]
  congr 1; funext k
  exact extInit_const_eq 1 k

private theorem rpair25_cast_eq (s : Nat → Nat) (t : Fin 11) (ht : 1 ≤ t.val) (j : Fin 16) :
    ((I2.rpair25 s t.val j.val : Nat) : M31Exact) =
      R0P.poseidonTransition t (fun i => (s i.val : M31Exact)) (fun _ => 0) j := by
  unfold I2.rpair25
  rw [R0P.poseidonTransition]
  have ht0 : t.val ≠ 0 := by omega
  rw [if_neg ht0]
  have h2t1 : 2 * t.val + 1 < 22 := by omega
  have h2t : 2 * t.val < 22 := by omega
  rw [applyRound25_cast_eq _ ⟨2 * t.val + 1, h2t1⟩ j]
  congr 1
  funext i
  exact applyRound25_cast_eq s ⟨2 * t.val, h2t⟩ i

/-- All 11 committed round states returned by emitted `pair_forest_copy_builder.perm pre ab`
match `AspisRefine.HonestPoseidonTrace.states (absStatePA pre) (absStatePA ab) (r + 1)` lane-for-lane. -/
theorem perm_eq_honestPoseidonStates (pre ab : Array U32 16#usize)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (h : perm pre ab = ok rounds) :
    ∀ (r : Fin 11) (c : Fin 16),
      absM31PA ((rounds.val[r.val]!).val[c.val]!) =
        AspisRefine.HonestPoseidonTrace.states (absStatePA pre) (absStatePA ab) (r.val + 1) c := by
  unfold perm at h
  obtain ⟨h0, hstep⟩ := I2.perm_rounds_val25 platformWord_holds pre ab rounds h
  have hind : ∀ n (hn : n < 11) (c : Fin 16),
      absM31PA ((rounds.val[n]!).val[c.val]!) =
        AspisRefine.HonestPoseidonTrace.states (absStatePA pre) (absStatePA ab) (n + 1) c := by
    intro n
    induction n with
    | zero =>
      intro _ c
      unfold absM31PA
      rw [arr_get_val rounds 0, arr_get_val (rounds[0]!) c.val, h0 c.val c.isLt, leadPair25_cast_eq]
      rw [show (0 : Nat) + 1 = (0 : Fin 11).val + 1 from rfl, AspisRefine.HonestPoseidonTrace.states_step]
      unfold R0P.poseidonTransition
      simp only [Fin.val_zero, ↓reduceIte, AspisRefine.HonestPoseidonTrace.states]
      rfl
    | succ k ih =>
      intro hk c
      have hst := hstep (k + 1) (by omega) hk c.val c.isLt
      rw [Nat.add_sub_cancel] at hst
      unfold absM31PA
      rw [arr_get_val rounds (k + 1), arr_get_val (rounds[k + 1]!) c.val, hst,
        rpair25_cast_eq _ ⟨k + 1, hk⟩ (by dsimp; omega) c]
      rw [AspisRefine.HonestPoseidonTrace.states_step _ _ ⟨k + 1, hk⟩]
      have hprev : (fun i : Fin 16 => (I2.st25 (rounds[k]!) i.val : M31Exact)) =
          AspisRefine.HonestPoseidonTrace.states (absStatePA pre) (absStatePA ab) (k + 1) := by
        funext i
        have hi := ih (by omega) i
        unfold absM31PA at hi
        rw [arr_get_val rounds k, arr_get_val (rounds[k]!) i.val] at hi
        exact hi
      rw [hprev]
      unfold R0P.poseidonTransition
      simp [show k + 1 ≠ 0 by omega]
  intro r c
  exact hind r.val r.isLt c

/-- Full 16×16 block equivalence: `BlockVal pre ab rounds` under `absM31PA` equals
row 0 = `absStatePA pre`, rows 1..11 = `HonestPoseidonTrace.states`, row 12 = `absStatePA ab`,
and rows 13..15 = `0`. -/
theorem blockVal_eq_honestPoseidon (pre ab : Array U32 16#usize)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (h : perm pre ab = ok rounds)
    (r : Fin 16) (c : Fin 16) :
    absM31PA (BlockVal pre ab rounds (r.val * 16 + c.val)) =
      if r.val = 0 then absStatePA pre c
      else if 1 ≤ r.val ∧ r.val ≤ 11 then
        AspisRefine.HonestPoseidonTrace.states (absStatePA pre) (absStatePA ab) r.val c
      else if r.val = 12 then absStatePA ab c
      else 0 := by
  have hperm := perm_eq_honestPoseidonStates pre ab rounds h
  unfold BlockVal
  by_cases hr0 : r.val = 0
  · have hk : r.val * 16 + c.val < 16 := by omega
    rw [if_pos hk, if_pos hr0, hr0, Nat.zero_mul, Nat.zero_add]
    simp [absStatePA, Array.getElem!_Nat_eq]
  · rw [if_neg (by omega : ¬ r.val * 16 + c.val < 16), if_neg hr0]
    by_cases hr11 : r.val ≤ 11
    · have hk : r.val * 16 + c.val < 192 := by omega
      have hdiv : (r.val * 16 + c.val) / 16 - 1 = r.val - 1 := by omega
      have hmod : (r.val * 16 + c.val) % 16 = c.val := by omega
      rw [if_pos hk, if_pos ⟨by omega, hr11⟩, hdiv, hmod]
      have hstep := hperm ⟨r.val - 1, by omega⟩ c
      simpa [show r.val - 1 + 1 = r.val by omega] using hstep
    · rw [if_neg (by omega : ¬ r.val * 16 + c.val < 192),
          if_neg (by omega : ¬ (1 ≤ r.val ∧ r.val ≤ 11))]
      by_cases hr12 : r.val = 12
      · have hk : r.val * 16 + c.val < 208 := by omega
        have hsub : r.val * 16 + c.val - 192 = c.val := by omega
        rw [if_pos hk, if_pos hr12, hsub]
        simp [absStatePA, Array.getElem!_Nat_eq]
      · rw [if_neg (by omega : ¬ r.val * 16 + c.val < 208), if_neg hr12]
        rfl

/-- `node_pre` abstraction equals `HonestNodeTrace.initial (absDigestPA right)`. -/
theorem node_pre_abs_eq (right : Array U32 8#usize)
    (hr : ∀ i < 8, (right.val[i]!).val < 2147483647)
    (pre : Array U32 16#usize)
    (hpre : aspis_r0_block_writer_copies.node_pre right = ok pre) :
    absStatePA pre = AspisRefine.HonestNodeTrace.initial (absDigestPA right) := by
  obtain ⟨pre', hpre', hspec⟩ := node_pre_spec right hr
  have heq : pre = pre' := Result.ok_injective (hpre.symm.trans hpre')
  subst heq
  funext l
  unfold absStatePA absM31PA AspisRefine.HonestNodeTrace.initial absDigestPA
  simp only [Array.getElem!_Nat_eq]
  rw [hspec l.val]
  by_cases hl8 : l.val < 8
  · rw [if_pos hl8, dif_pos hl8]; rfl
  · rw [if_neg hl8, dif_neg hl8]
    by_cases hl15 : l.val = 15
    · rw [if_pos hl15, if_pos hl15]
      split_ifs with hge
      · have hcast : (((right.val[7]!).val + 1095962629 - 2147483647 : Nat) : M31Exact) =
            ((right.val[7]!).val : M31Exact) + ((1095962629 : Nat) : M31Exact) := by
          have hadd : (right.val[7]!).val + 1095962629 - 2147483647 + 2147483647 =
              (right.val[7]!).val + 1095962629 := Nat.sub_add_cancel hge
          have hc : ((((right.val[7]!).val + 1095962629 - 2147483647 + 2147483647 : Nat) : M31Exact)) =
              (((right.val[7]!).val + 1095962629 : Nat) : M31Exact) := congrArg (fun n : Nat => (n : M31Exact)) hadd
          have hz0 : ((2147483647 : Nat) : M31Exact) = 0 := ZMod.natCast_self 2147483647
          rw [Nat.cast_add, hz0, add_zero] at hc
          rw [hc, Nat.cast_add]
        rw [hcast, htweak_m31, sub_eq_add_neg]; rfl
      · rw [Nat.cast_add, htweak_m31, sub_eq_add_neg]; rfl
    · rw [if_neg hl15, if_neg hl15, if_pos l.isLt]; rfl

/-- `node_absorb` abstraction equals rate-8 `absDigestPA left` and 0 on capacity. -/
theorem node_absorb_abs_eq (left : Array U32 8#usize)
    (ab : Array U32 16#usize)
    (hab : aspis_r0_block_writer_copies.node_absorb left = ok ab) :
    absStatePA ab = fun l : Fin 16 => if h : l.val < 8 then absDigestPA left ⟨l.val, h⟩ else 0 := by
  obtain ⟨ab', hab', hspec⟩ := node_absorb_spec left
  have heq : ab = ab' := Result.ok_injective (hab.symm.trans hab')
  subst heq
  funext l
  unfold absStatePA absM31PA absDigestPA
  simp only [Array.getElem!_Nat_eq]
  rw [hspec l.val]
  by_cases hl8 : l.val < 8
  · rw [if_pos hl8, dif_pos hl8]; rfl
  · rw [if_neg hl8, dif_neg hl8]; rfl

/-- `sponge_absorb` abstraction equals rate-8 `chunks` when `len = 8` or `len = 2` with zero tail. -/
theorem sponge_absorb_abs_eq (chunk : Array U32 8#usize) (len : Usize)
    (ab : Array U32 16#usize)
    (hab : aspis_r0_block_writer_copies.sponge_absorb chunk len = ok ab)
    (htail : ∀ i : Fin 8, len.val ≤ i.val → absDigestPA chunk i = 0) :
    absStatePA ab = fun l : Fin 16 => if h : l.val < 8 then absDigestPA chunk ⟨l.val, h⟩ else 0 := by
  obtain ⟨ab', hab', hspec⟩ := sponge_absorb_spec chunk len
  have heq : ab = ab' := Result.ok_injective (hab.symm.trans hab')
  subst heq
  funext l
  unfold absStatePA absM31PA
  simp only [Array.getElem!_Nat_eq]
  rw [hspec l.val]
  by_cases hl8 : l.val < 8
  · rw [dif_pos hl8]
    by_cases hlen : l.val < len.val
    · rw [if_pos ⟨hl8, hlen⟩]; simp [absDigestPA, absM31PA, Array.getElem!_Nat_eq]
    · rw [if_neg (fun h => hlen h.2), htail ⟨l.val, hl8⟩ (Nat.le_of_not_lt hlen)]; rfl
  · rw [if_neg (fun h => hl8 h.1), dif_neg hl8]; rfl

/-- Generic sponge block equivalence: any block `blk = rust_writer_chain w p h` in the sponge branch
with matching `(pre, chunk)` matches `HonestHashChain.trace init chunks` on all 16×16 cells. -/
theorem sponge_block_eq_hashChain
    (w : RW) (p : RP) (h : Usize) (blk : Array U32 256#usize)
    (hblk : rust_writer_chain w p h = ok blk)
    (hn : isNodeBlock h.val = false) (hz : isZeroBlock p.transfer h.val = false)
    (init : Fin 16 → M31Exact) (chunks : Nat → R0P.Digest M31Exact) (idx : Fin 57)
    (hpre_eq : ∀ pre, sponge_pre w p h = ok pre →
      absStatePA pre = AspisRefine.HonestHashChain.states init chunks idx.val)
    (hch_eq : ∀ ch, schunk w p h = ok ch → absDigestPA ch = chunks idx.val)
    (htail : ∀ len, sclen h = ok len → ∀ i : Fin 8, len.val ≤ i.val → chunks idx.val i = 0)
    (r : Fin 16) (c : Fin 16) :
    absM31PA (blk.val[r.val * 16 + c.val]!) =
      R0P.poseidonState (AspisRefine.HonestHashChain.trace init chunks) idx r c := by
  unfold rust_writer_chain at hblk
  rw [node_kind_spec h, hn, bind_ok] at hblk
  simp only [Bool.false_eq_true, ↓reduceIte] at hblk
  rw [zero_kind_spec p h, hz, bind_ok] at hblk
  simp only [Bool.false_eq_true, ↓reduceIte] at hblk
  obtain ⟨pre, hpre, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨ch, hch, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨len, hlen, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨ab, hab, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨rounds, hperm, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨blk', hwb, hspec⟩ := block_spec pre ab rounds
  have heq : blk = blk' := Result.ok_injective (hblk.symm.trans hwb)
  subst heq
  rw [hspec, blockVal_eq_honestPoseidon pre ab rounds hperm r c]
  have hpre' : absStatePA pre = AspisRefine.HonestHashChain.states init chunks idx.val := hpre_eq pre hpre
  have hch' : absDigestPA ch = chunks idx.val := hch_eq ch hch
  have hab' : absStatePA ab = fun l : Fin 16 => if h : l.val < 8 then chunks idx.val ⟨l.val, h⟩ else 0 := by
    rw [sponge_absorb_abs_eq ch len ab hab (by intro i hi; rw [hch']; exact htail len hlen i hi), hch']
  have hd : (16 * idx.val + r.val) / 16 = idx.val := by omega
  have hm : (16 * idx.val + r.val) % 16 = r.val := by omega
  unfold R0P.poseidonState AspisRefine.HonestHashChain.trace AspisRefine.HonestPoseidonTrace.fill
  simp only [R0P.poseidonBlockRow, Fin.val_castAdd, c.isLt, ↓reduceDIte, hd, hm, idx.isLt, true_and]
  by_cases hr0 : r.val = 0
  · rw [if_pos hr0, dif_neg (by omega)]
    simp [AspisRefine.HonestHashChain.seed, hd, hm, hr0, hpre']
  · rw [if_neg hr0]
    by_cases hr11 : 1 ≤ r.val ∧ r.val ≤ 11
    · rw [if_pos hr11, dif_pos hr11]
      congr 1
      · funext l
        simp [AspisRefine.HonestHashChain.seed, R0P.poseidonBlockRow,
          show (16 * idx.val + 0) / 16 = idx.val by omega,
          show (16 * idx.val + 0) % 16 = 0 by omega, hpre']
      · funext l
        simp [AspisRefine.HonestHashChain.seed, R0P.poseidonBlockRow,
          show (16 * idx.val + 12) / 16 = idx.val by omega,
          show (16 * idx.val + 12) % 16 = 12 by omega, hab']
    · rw [if_neg hr11, dif_neg hr11]
      by_cases hr12 : r.val = 12
      · rw [if_pos hr12]
        simp [AspisRefine.HonestHashChain.seed, hd, hm, hr0, hr12, hab',
          show (16 * idx.val + 12) / 16 = idx.val by omega]
      · rw [if_neg hr12]
        simp [AspisRefine.HonestHashChain.seed, hd, hm, hr0, hr12]

/-- Generic node-compression block equivalence: any block `blk = rust_writer_chain w p h` in the
node branch with canonical right child matches `HonestNodeTrace` on rows `0..12` and `0` on rows `13..15`. -/
theorem node_block_eq_nodeStates
    (w : RW) (p : RP) (h : Usize) (blk : Array U32 256#usize)
    (hblk : rust_writer_chain w p h = ok blk)
    (hn : isNodeBlock h.val = true)
    (L R : R0P.Digest M31Exact)
    (hch : ∀ l r, children w p h = ok (l, r) →
      absDigestPA l = L ∧ absDigestPA r = R ∧ ∀ i < 8, (r.val[i]!).val < 2147483647)
    (r : Fin 16) (c : Fin 16) :
    absM31PA (blk.val[r.val * 16 + c.val]!) =
      if r.val = 0 then AspisRefine.HonestNodeTrace.initial R c
      else if 1 ≤ r.val ∧ r.val ≤ 11 then
        AspisRefine.HonestPoseidonTrace.states (AspisRefine.HonestNodeTrace.initial R)
          (fun l => if hl : l.val < 8 then L ⟨l.val, hl⟩ else 0) r.val c
      else if r.val = 12 then (if hc : c.val < 8 then L ⟨c.val, hc⟩ else 0)
      else 0 := by
  unfold rust_writer_chain at hblk
  rw [node_kind_spec h, hn, bind_ok] at hblk
  simp only [↓reduceIte] at hblk
  obtain ⟨⟨l, r_arr⟩, hchildren, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨hL, hR, hRlt⟩ := hch l r_arr hchildren
  obtain ⟨pre, hpre, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨ab, hab, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨rounds, hperm, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨blk', hwb, hspec⟩ := block_spec pre ab rounds
  have heq : blk = blk' := Result.ok_injective (hblk.symm.trans hwb)
  subst heq
  rw [hspec, blockVal_eq_honestPoseidon pre ab rounds hperm r c,
    node_pre_abs_eq r_arr hRlt pre hpre, node_absorb_abs_eq l ab hab, hL, hR]

/-- Generic zero-block equivalence (withdrawal recipient blocks `h ∈ {27, 28, 29}`). -/
theorem zero_block_eq_zeroStates
    (w : RW) (p : RP) (h : Usize) (blk : Array U32 256#usize)
    (hblk : rust_writer_chain w p h = ok blk)
    (hn : isNodeBlock h.val = false) (hz : isZeroBlock p.transfer h.val = true)
    (r : Fin 16) (c : Fin 16) :
    absM31PA (blk.val[r.val * 16 + c.val]!) =
      if 1 ≤ r.val ∧ r.val ≤ 11 then
        AspisRefine.HonestPoseidonTrace.states (fun _ => 0) (fun _ => 0) r.val c
      else 0 := by
  unfold rust_writer_chain at hblk
  rw [node_kind_spec h, hn, bind_ok] at hblk
  simp only [Bool.false_eq_true, ↓reduceIte] at hblk
  rw [zero_kind_spec p h, hz, bind_ok] at hblk
  simp only [↓reduceIte] at hblk
  obtain ⟨rounds, hperm, hblk⟩ := I1.bind_returns _ _ _ hblk
  obtain ⟨blk', hwb, hspec⟩ := block_spec (Array.repeat 16#usize 0#u32) (Array.repeat 16#usize 0#u32) rounds
  have heq : blk = blk' := Result.ok_injective (hblk.symm.trans hwb)
  subst heq
  have hz_abs : absStatePA (Array.repeat 16#usize 0#u32) = fun _ => 0 := by
    funext l; unfold absStatePA absM31PA; simp only [Array.getElem!_Nat_eq]; rw [rep16 l.val]; rfl
  rw [hspec, blockVal_eq_honestPoseidon _ _ rounds hperm r c, hz_abs]
  split_ifs <;> first | rfl | omega

#print axioms perm_eq_honestPoseidonStates
#print axioms blockVal_eq_honestPoseidon
#print axioms sponge_block_eq_hashChain
#print axioms node_block_eq_nodeStates
#print axioms zero_block_eq_zeroStates

end CpTrace
end
