import ArithReplayQueries
import ArithTerminal
import ReplayWide
import ReplayTagRow
import ReplayParse
import ReplayInject

noncomputable section
namespace V2.Coupling.Fifteen.Arith

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Concrete.Dependence
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.R3.FieldOrder V2.Helper3 V2.MultiRho3
open V2.Coupling.Fifteen.Arith.Replay
open Forest.Derivation.Extended.Schedule
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open aspis_statement.pool_v1.f5w24_types
open f5w24_one_tx f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Concrete.balance Trial.model Trial.pointsOf Online.next
  Wire.points permSeed MultiRho3.logOf fullMerkleLayer R3.FieldOrder.drawAt Payment.Pin3.summand
  Payment.Pin3.terminalAt Payment.openedAt fullTrace

private theorem bytes_take_l (xs : List U8) (n : ℕ) :
    ProverRefine2.bytes (xs.take n) = (ProverRefine2.bytes xs).take n := by
  unfold ProverRefine2.bytes; exact List.map_take

private theorem bytes_drop_l (xs : List U8) (n : ℕ) :
    ProverRefine2.bytes (xs.drop n) = (ProverRefine2.bytes xs).drop n := by
  unfold ProverRefine2.bytes; exact List.map_drop

/-! ### 1. Semantic sumcheck polynomial restoration (`restore (sem bs) running = qpoly`) -/

theorem sem_restore_eval_eq (qpoly : IOP.Short F 27) (running α : F)
    (hb : qpoly.val.eval 0 + qpoly.val.eval 1 = running)
    (bs : Bytes)
    (hbs : ∀ m : Fin 27, readF bs m.val = if m.val = 0 then qpoly.val.coeff 0 else qpoly.val.coeff (m.val + 1)) :
    (IOP.Sequential.restore (V2.Sound.RO.Exchange.Strict.Sequential.sem bs) running).val.eval α =
      qpoly.val.eval α := by
  let raw := V2.Sound.RO.Exchange.Strict.Sequential.sem bs
  have hraw_eq : qpoly.val = raw.val + Polynomial.C (qpoly.val.coeff 1) * Polynomial.X := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X]
    have hskip : ∀ n : ℕ, raw.val.coeff n =
        if n = 0 then readF bs 0
        else if h : 2 ≤ n ∧ n < 28 then readF bs (n - 1)
        else 0 := fun n => by
      unfold raw V2.Sound.RO.Exchange.Strict.Sequential.sem IOP.Sequential.skip
      change (Polynomial.ofFn 28 (fun j : Fin 28 => if j.val = 1 then 0 else readF bs (j.val - 1))).coeff n = _
      by_cases hlt : n < 28
      · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hlt]
        by_cases h0 : n = 0
        · subst h0; simp
        · by_cases h1 : n = 1
          · subst h1; simp
          · have h2 : 2 ≤ n ∧ n < 28 := ⟨by omega, hlt⟩
            simp only [h0, h1, dite_eq_left h2, ↓reduceIte]
      · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
        have h0 : n ≠ 0 := by omega
        have hn2 : ¬ (2 ≤ n ∧ n < 28) := by omega
        simp only [h0, hn2, ↓reduceDIte, ↓reduceIte]
    rw [hskip k]
    by_cases h0 : k = 0
    · subst h0
      have hb0 := hbs 0; simp only [Fin.val_zero, ↓reduceIte] at hb0
      simp only [↓reduceIte, zero_ne_one, add_zero, hb0]
    · by_cases h1 : k = 1
      · subst h1; simp
      · by_cases h28 : k < 28
        · have h2 : 2 ≤ k ∧ k < 28 := ⟨by omega, h28⟩
          have hne0 : k - 1 ≠ 0 := by omega
          have hget := hbs ⟨k - 1, by omega⟩
          simp only [hne0, ↓reduceIte, show k - 1 + 1 = k by omega] at hget
          simp only [h0, h1, ↓reduceIte, dite_eq_left h2, hget, add_zero]
        · have hgt : qpoly.val.natDegree < k := lt_of_le_of_lt qpoly.property (by omega)
          have hnot2 : ¬ (2 ≤ k ∧ k < 28) := by omega
          simp only [h0, h1, ↓reduceIte, dite_eq_right hnot2, add_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  have hc1 : qpoly.val.coeff 1 = running - IOP.boundary raw.val := by
    rw [← IOP.Sequential.uniqueLinear raw running (qpoly.val.coeff 1), ← hraw_eq]
    exact hb
  have hrest : (IOP.Sequential.restore raw running).val = qpoly.val := by
    rw [hraw_eq, hc1]; rfl
  rw [hrest]

/-! ### 2. `read_rows` and `read_state_f5_with_slices` exact replay on `sem_prefix` -/

private theorem wire_semantic_row_slice
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (r : U8) (hr : r.val ≤ 27) :
    let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
    Wire.frame L i (1 + 3 * r.val) 34 =
      tagHeader r ++ Online.body req W L i r.val (tagged r).2.val ∧
    (Wire.frame L i (1 + 3 * r.val) 34).length = 5 + (tagged r).2.val := by
  intro req
  have hsh : Exchange.shape r.val = some ([byte (tagged r).1], (tagged r).2.val) := by
    unfold Exchange.shape tagged
    have hr' : r.val ≤ 27 := hr
    interval_cases hrv : r.val <;> rfl
  have hop : operation (Online.stops e₀ (replies L i)) (1 + 3 * r.val) = .absorb r.val := by
    by_cases h27 : r.val = 27
    · rw [h27]; unfold operation; simp
    · unfold operation
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hm : (1 + 3 * r.val - 1) % 3 = 0 := by omega
      have hd : (1 + 3 * r.val - 1) / 3 = r.val := by omega
      rw [hm, hd]; rfl
  have hpar : parentAt (Online.stops e₀ (replies L i)) (1 + 3 * r.val) = 3 * r.val := by
    by_cases h27 : r.val = 27
    · rw [h27]; unfold parentAt beginAt; simp
    · unfold parentAt beginAt
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have hm : (1 + 3 * r.val - 1) % 3 = 0 := by omega
      rw [hm, ite_eq_right (by decide : ¬ 0 = 2)]; omega
  have hnext : Online.next e₀ req W L (.inr (i, ⟨1 + 3 * r.val, by omega⟩)) =
      some (octets (replies L i ⟨3 * r.val, by omega⟩) ++ [0, (160 + r.val).toUInt8] ++
        tagHeader r ++ Online.body req W L i r.val (tagged r).2.val) := by
    rw [Online.next, ite_eq_left (needed_lt_99 e₀ W L i hlive (1 + 3 * r.val) (by omega))]
    unfold Online.transcript; dsimp only
    rw [dite_eq_right (by omega), hop]; dsimp only
    rw [hsh, Option.map_some]
    have hidx : (⟨parentAt (Online.stops e₀ (replies L i)) (1 + 3 * r.val),
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by omega)).trans (by omega)⟩ : Fin 245) =
        ⟨3 * r.val, by omega⟩ := Fin.ext hpar
    rw [hidx]; unfold tagHeader; simp only [List.append_assoc]
  have hkey : Wire.keyAt L (.inr (i, Fin.ofNat 245 (1 + 3 * r.val))) =
      octets (replies L i ⟨3 * r.val, by omega⟩) ++ [0, (160 + r.val).toUInt8] ++
        tagHeader r ++ Online.body req W L i r.val (tagged r).2.val := by
    subst hL
    have hfin : Fin.ofNat 245 (1 + 3 * r.val) = ⟨1 + 3 * r.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hfin]
    exact (replies_logOf_eq H a t actOf hv W i ⟨1 + 3 * r.val, by omega⟩ _ hnext).2
  have hframe : Wire.frame L i (1 + 3 * r.val) 34 =
      tagHeader r ++ Online.body req W L i r.val (tagged r).2.val := by
    unfold Wire.frame; rw [hkey]
    have h34 : (octets (replies L i ⟨3 * r.val, by omega⟩) ++ [0, (160 + r.val).toUInt8]).length = 34 := by
      simp [octets]
    rw [List.append_assoc, List.drop_left' h34]
  have hblen : (Online.body req W L i r.val (tagged r).2.val).length = (tagged r).2.val := by
    unfold Online.body Online.words tagged
    by_cases h1 : r.val ≤ 3 ∨ 5 ≤ r.val ∧ r.val ≤ 15
    · rw [ite_eq_left h1]
      have hne4 : r.val ≠ 4 := by omega
      have hne31 : r.val ≠ 31 := by omega
      have hne33 : r.val ≠ 33 := by omega
      simp [hne4, hne31, hne33]
    · rw [ite_eq_right h1]
      by_cases h4 : r.val = 4
      · simp [h4, octets]
      · rw [ite_eq_right h4]
        by_cases h16 : r.val = 16
        · rw [ite_eq_left h16, ite_eq_right (by omega : r.val ≠ 4), ite_eq_right (by omega : r.val ≠ 31),
              ite_eq_right (by omega : r.val ≠ 33)]
          exact (Online.Wire.lengthOf (fun j : Fin (20 / 4) => le32 ((realArith e₀ a t actOf).body (W.expansion i) (replies L i) r.val j.val).val) 4 (fun _ => rfl)).trans (by decide)
        · rw [ite_eq_right h16]
          by_cases h26 : r.val ≤ 26
          · rw [ite_eq_left h26, ite_eq_right h4, ite_eq_right (by omega : r.val ≠ 31), ite_eq_right (by omega : r.val ≠ 33)]
            exact (Online.Wire.lengthOf (fun j : Fin (540 / 4) => le32 ((realArith e₀ a t actOf).body (W.expansion i) (replies L i) r.val j.val).val) 4 (fun _ => rfl)).trans (by decide)
          · rw [ite_eq_right h26, ite_eq_right h4, ite_eq_right (by omega : r.val ≠ 31), ite_eq_right (by omega : r.val ≠ 33)]
            exact (Online.Wire.lengthOf (fun j : Fin (2400 / 4) => le32 ((realArith e₀ a t actOf).body (W.expansion i) (replies L i) r.val j.val).val) 4 (fun _ => rfl)).trans (by decide)
  refine ⟨hframe, ?_⟩
  rw [hframe, List.length_append, hblen]; unfold tagHeader le32; simp

private theorem sem_prefix_rowRecord_eq
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (x : Bytes) (hx_sem : slice x 16 8024 = octets (root L i 0) ++ Wire.semantic L i)
    (r : U8) (hr : r.val ≤ 27) :
    rowRecord x r = Wire.frame L i (1 + 3 * r.val) 34 := by
  have hlen_f : ∀ (k : ℕ) (hk : k ≤ 27),
      (Wire.frame L i (1 + 3 * k) 34).length = 5 + (tagged (UScalar.ofNatCore k (by change k < 2 ^ 8; omega))).2.val := fun k hk =>
    (wire_semantic_row_slice H a t actOf hv W i L hL hlive (UScalar.ofNatCore k (by change k < 2 ^ 8; omega)) hk).2
  have hpref_len : ∀ k : ℕ, k ≤ 27 →
      ((List.range k).flatMap fun j => Wire.frame L i (1 + 3 * j) 34).length = recordOffset k - 48 := by
    intro k
    induction k with
    | zero => intro _; simp [recordOffset]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih (by omega)]
      have hstep := offset_step (UScalar.ofNatCore k (by change k < 2 ^ 8; omega)) (by change k ≤ 27; omega)
      have hl := hlen_f k (by omega)
      have hge48 : 48 ≤ recordOffset k := by unfold recordOffset; split_ifs <;> omega
      have hs := hstep.2 (by change k < 27; omega)
      simp only [UScalar.ofNatCore_val_eq] at hl hs
      omega
  have hsplit : Online.Wire.semantic L i =
      ((List.range r.val).flatMap fun j => Wire.frame L i (1 + 3 * j) 34) ++
      Wire.frame L i (1 + 3 * r.val) 34 ++
      ((List.range (27 - r.val)).flatMap fun j => Wire.frame L i (1 + 3 * (r.val + 1 + j)) 34) := by
    unfold Online.Wire.semantic
    have hrg : List.range 28 = List.range r.val ++ [r.val] ++ (List.range (27 - r.val)).map (r.val + 1 + ·) := by
      rw [show (28 : ℕ) = r.val + (1 + (27 - r.val)) by omega, List.range_add, List.range_add,
          List.map_append, List.range_one, List.map_singleton, List.map_map, ← List.append_assoc]
      simp [Function.comp_def, Nat.add_assoc]
    rw [hrg, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  have hrow_len : (Wire.frame L i (1 + 3 * r.val) 34).length = 5 + (tagged r).2.val :=
    (wire_semantic_row_slice H a t actOf hv W i L hL hlive r hr).2
  have hoff_ge : 48 ≤ recordOffset r.val := by unfold recordOffset; split_ifs <;> omega
  have hoff_le : recordOffset r.val + (5 + (tagged r).2.val) ≤ 8040 := by
    have := (offset_step r hr).1; omega
  unfold rowRecord
  have hsub : slice x (recordOffset r.val) (5 + (tagged r).2.val) =
      ((slice x 16 8024).drop (recordOffset r.val - 16)).take (5 + (tagged r).2.val) := by
    simp only [slice, List.drop_take, List.drop_drop, List.take_take]
    rw [show 16 + (recordOffset r.val - 16) = recordOffset r.val by omega,
        min_eq_left (by omega)]
  rw [hsub, hx_sem, hsplit]
  have hpre32 : (octets (root L i 0) ++ (List.range r.val).flatMap fun j => Wire.frame L i (1 + 3 * j) 34).length =
      recordOffset r.val - 16 := by
    rw [List.length_append, hpref_len r.val (by omega)]
    simp only [octets, List.length_ofFn]; omega
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (octets _ ++ _),
      List.drop_left' hpre32, List.take_left' hrow_len]

private theorem match_u8_ne4 {α : Type} (r : U8) (a b : α) :
    r.val ≠ 4 → (match r with | 4#uscalar => a | _ => b) = b := by
  split
  · intro h4; exact absurd rfl h4
  · intro _; rfl

private theorem hcases_mid {α : Type} (r : U8) (a b c : α) :
    r.val ≠ 4 → 5 ≤ r.val → r.val ≤ 16 →
    (match r with | 4#uscalar => a | _ => if 5#u8 ≤ r then if r ≤ 16#u8 then b else c else c) = b := by
  intro h4 h5 h16
  rw [match_u8_ne4 r a _ h4, ite_eq_left (show 5#u8 ≤ r from h5), ite_eq_left (show r ≤ 16#u8 from h16)]

private theorem hcases_hi {α : Type} (r : U8) (a b c : α) :
    r.val ≠ 4 → 5 ≤ r.val → ¬ r.val ≤ 16 →
    (match r with | 4#uscalar => a | _ => if 5#u8 ≤ r then if r ≤ 16#u8 then b else c else c) = c := by
  intro h4 h5 h16
  rw [match_u8_ne4 r a _ h4, ite_eq_left (show 5#u8 ≤ r from h5), ite_eq_right (show ¬ r ≤ 16#u8 from h16)]

private theorem quintic_ne_false_of_absF_eq {x y : Quintic} (hx : CanonF x) (hy : CanonF y)
    (heq : absF x = absF y) :
    core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic x y = Result.ok false := by
  have hxy : x = y := absF_injective hx hy heq
  subst hxy
  have hall : ∀ l : List U32,
      List.allM (fun p : U32 × U32 => do
        let b ← liftFun2 core.cmp.impls.PartialEqU32.ne p.1 p.2
        Result.ok (decide ¬b = true)) (List.zip l l) = Result.ok true := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.zip_cons_cons, List.allM_cons]
      have ha : (do let b ← liftFun2 core.cmp.impls.PartialEqU32.ne a a; Result.ok (decide ¬b = true)) = Result.ok true := by
        simp [liftFun2, core.cmp.impls.PartialEqU32.ne]
      rw [ha, bind_tc_ok]; simp only [↓reduceIte]; exact ih
  have hq : Quintic.Insts.CoreCmpPartialEqQuintic.eq x x = Result.ok true := by
    unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
    simp only [↓reduceIte]; exact hall x.val
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hq]

/-- **Headline `read_state_f5_with_slices` refinement**: replays the entire semantic prefix
(`8,024` bytes = `root0 ++ Wire.semantic L i`) for ANY canonical payment input (`Withdrawal` or
`PrivateTransfer`) and ANY oracle `H`, returning `(alpha1, vals120, block (rawP 81))` with exact
challenges `alpha1[m] = pts.x m` and exact `Decoded data27 120 vals120`. -/
theorem read_state_f5_with_slices_exact {H_t : Type}
    (inst : aspis_core.digest.Digest32 H_t) (hash : H_t)
    (H : MultiRho3.Hash) (hO : DigestSpec inst hash (block ∘ H))
    (htr : TryReserveExactSpec)
    (pub : PairForestTerminalStatement24) (pub_bytes : alloc.vec.Vec U8)
    (a : Online.Input) (s : Digest) (i : Fin 8)
    (hpub : pub.encode_public_bytes = Result.ok (.Ok pub_bytes))
    (hpub_bytes : ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val = List.ofFn a.bytes.bytes)
    (hterm : TerminalF5W24Spec pub (V2.Prover7.terminal a.statement))
    (t : IOP.Witness M) (ht : normal t) (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (W : Coins) (hW : W.expansion i = layout (fun j => expansionWord H a.bytes (H (List.ofFn a.bytes.bytes)) s (i, j)))
    (L : Online.Log) (hL : L = MultiRho3.logOf e₀ H ⟨a.bytes, realArith e₀ a t actOf⟩ W)
    (hlive : Online.live e₀ W L i)
    (sem_prefix : Slice U8) (hsem_len : sem_prefix.val.length = 8024)
    (hsem_bytes : ProverRefine2.bytes sem_prefix.val = octets (root L i 0) ++ Wire.semantic L i) :
    let req : Online.Request := ⟨a.bytes, realArith e₀ a t actOf⟩
    let rawP := replies L i
    let pts := Wire.points e₀ (challenges rawP)
    ∃ (alpha1 : Array Quintic 10#usize) (vals : alloc.vec.Vec Quintic) (data27 : Slice U8),
      f5w24_verify.read_state_f5_with_slices inst pub none sem_prefix hash =
        Result.ok (core.result.Result.Ok (alpha1, vals, block (rawP 81))) ∧
      (∀ m : Fin 10, CanonF (alpha1.val[m.val]'(by rw [alpha1.property]; exact m.isLt))) ∧
      (∀ m : Fin 10, absF (alpha1.val[m.val]'(by rw [alpha1.property]; exact m.isLt)) = pts.x m) ∧
      ProverRefine2.bytes data27.val = Online.body req W L i 27 2400 ∧
      Decoded data27 120 vals := by
  intro req rawP pts
  let O : Bytes → Block := block ∘ H
  let xfull : Bytes := List.replicate 16 0 ++ octets (root L i 0) ++ Wire.semantic L i
  have hx_sem : slice xfull 16 8024 = octets (root L i 0) ++ Wire.semantic L i := by
    unfold slice xfull
    rw [List.append_assoc, List.drop_left' (by simp : (List.replicate 16 (0 : UInt8)).length = 16)]
    exact List.take_of_length_le (by rw [← hsem_bytes, bytes_length, hsem_len])
  have hsem_slice : ProverRefine2.bytes sem_prefix.val = slice xfull 16 8024 :=
    hsem_bytes.trans hx_sem.symm
  -- Step 1: initial hash of public bytes ++ root0
  have hpb_len : pub_bytes.val.length = 2037 := by
    have h1 : (ProverRefine2.bytes (alloc.vec.Vec.deref pub_bytes).val).length = pub_bytes.val.length := by
      rw [bytes_length, vec_deref_val_w]
    rw [← h1, hpub_bytes, List.length_ofFn]
  have hroot_idx : ∃ root_sl : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sem_prefix { «end» := 32#usize } =
        Result.ok root_sl ∧
      ProverRefine2.bytes root_sl.val = octets (root L i 0) := by
    have hle : 32 ≤ sem_prefix.val.length := by omega
    refine ⟨Slice.from (sem_prefix.val.take 32) (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) sem_prefix.property),
      by simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, hle], ?_⟩
    rw [Slice.from_val, bytes_take_l, hsem_bytes]
    exact List.take_left' (by simp [octets])
  obtain ⟨root_sl, hroot_ok, hroot_b⟩ := hroot_idx
  have hst0_eq : O (keyBytes (publicParts pub_bytes root_sl)) = block (rawP 0) := by
    rw [public_key pub_bytes root_sl hpb_len, hroot_b]
    have hpb_b : ProverRefine2.bytes pub_bytes.val = List.ofFn a.bytes.bytes := by
      rw [← vec_deref_val_w pub_bytes]; exact hpub_bytes
    have hinit := semInitState_eq_log H a t actOf hv W i (by rw [← hL]; exact hlive) pub_bytes hpb_b
    rw [← hL] at hinit
    rw [← hinit]; unfold semInitState; dsimp only [O, Function.comp_apply]
    rw [vec_deref_val_w, hpb_len, hpb_b, roundtrip]
  -- Step 2: model summand polynomial chain for rows `16..26`
  let d := W.expansion i
  let z := challenges rawP
  let fix := realFixed e₀ t (X d) rawP (actOf (X d) (copyCh e₀ rawP))
  let u := Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ d))
  let f : Payment.Point → F :=
    Payment.Pin3.summand a.statement (fullTrace pts fix u) fix.z fix.theta fix.y fix.mu (Honest.value e₀ 21 z.2)
  have hind : Payment.Individual f := Payment.Pin3.individual _ _ _ _ _ _ _
  have hchain := Payment.partialChain hind pts.x
  let y2 := Trial.message pts a.statement fix (Honest.value e₀ 21 z.2) u
  let last := Payment.Pin3.terminalAt a.statement fix.z fix.theta fix.y fix.mu
    (Honest.value e₀ 21 z.2) pts.x (Trial.vary pts fix u pts.x)
  have ht29 : ∀ r, fix.t 29 r = 0 := fun r => by
    simp only [fix, realFixed, realTrace, show (29 : IOP.Col).val = 29 from rfl,
      dite_eq_right (by decide : ¬(29 < 27)), ite_eq_right (by decide : (29 : ℕ) ≠ 27),
      ite_eq_right (by decide : (29 : ℕ) ≠ 28)]
  have hf_eq : (fun pt => Payment.Pin3.terminalAt a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e₀ 21 z.2) pt (Trial.vary pts fix u pt)) = f :=
    funext (terminalAt_vary_eq_summand a.statement pts fix ht29 u (Honest.value e₀ 21 z.2))
  have hy2 : y2 = Payment.coefficients pts.x f := by unfold y2 Trial.message; rw [hf_eq]
  have hlast : last = f pts.x := congrFun hf_eq pts.x
  -- Step 3: induction over `read_rows_loop` (`row = 0..26`)
  let targetRunning (n : ℕ) : F :=
    if n ≤ 16 then 0
    else if n = 17 then ∑ b : IOP.Bits, f (Payment.bitPoint b)
    else if hn : n ≤ 27 then (Payment.partialPoly hind ⟨n - 18, by omega⟩ (V2.Sound.prefixAt ⟨n - 18, by omega⟩ pts.x)).val.eval (pts.x ⟨n - 18, by omega⟩)
    else 0
  have hrows_loop : ∀ (rem : ℕ) (r : U8) (hr : r.val + rem = 27)
      (st : Block) (wide : Array Quintic 17#usize) (alpha : Array Quintic 10#usize)
      (running : Quintic) (at_pos : Usize),
      st = block (rawP ⟨3 * r.val, by omega⟩) →
      16 + at_pos.val = recordOffset r.val →
      CanonF running →
      absF running = targetRunning r.val →
      (∀ k : Fin 4, k.val < r.val →
        CanonF (wide.val[13 + k.val]'(by rw [wide.property]; change 13 + k.val < 17; omega)) ∧
        absF (wide.val[13 + k.val]'(by rw [wide.property]; change 13 + k.val < 17; omega)) = Online.Wire.scalar e₀ rawP (2 + 3 * k.val)) →
      (4 < r.val →
        CanonF (wide.val[12]'(by rw [wide.property]; decide)) ∧
        absF (wide.val[12]'(by rw [wide.property]; decide)) = Online.Wire.scalar e₀ rawP 14) →
      (∀ k : Fin 12, 5 + k.val < r.val →
        CanonF (wide.val[k.val]'(by rw [wide.property]; change k.val < 17; omega)) ∧
        absF (wide.val[k.val]'(by rw [wide.property]; change k.val < 17; omega)) = Online.Wire.scalar e₀ rawP (17 + 3 * k.val)) →
      (∀ m : Fin 10, 17 + m.val < r.val →
        CanonF (alpha.val[m.val]'(by rw [alpha.property]; exact m.isLt)) ∧
        absF (alpha.val[m.val]'(by rw [alpha.property]; exact m.isLt)) = pts.x m) →
      ∃ (wide1 : Array Quintic 17#usize) (alpha1 : Array Quintic 10#usize) (run1 : Quintic),
        f5w24_verify.read_rows_loop inst { start := r, «end» := 27#u8 } sem_prefix hash st wide alpha running at_pos =
          Result.ok (block (rawP 81), wide1, alpha1, run1, 5619#usize, none) ∧
        CanonF run1 ∧ absF run1 = f pts.x ∧
        (∀ k : Fin 4,
          CanonF (wide1.val[13 + k.val]'(by rw [wide1.property]; change 13 + k.val < 17; omega)) ∧
          absF (wide1.val[13 + k.val]'(by rw [wide1.property]; change 13 + k.val < 17; omega)) = Online.Wire.scalar e₀ rawP (2 + 3 * k.val)) ∧
        CanonF (wide1.val[12]'(by rw [wide1.property]; decide)) ∧
        absF (wide1.val[12]'(by rw [wide1.property]; decide)) = Online.Wire.scalar e₀ rawP 14 ∧
        (∀ k : Fin 12,
          CanonF (wide1.val[k.val]'(by rw [wide1.property]; change k.val < 17; omega)) ∧
          absF (wide1.val[k.val]'(by rw [wide1.property]; change k.val < 17; omega)) = Online.Wire.scalar e₀ rawP (17 + 3 * k.val)) ∧
        (∀ m : Fin 10,
          CanonF (alpha1.val[m.val]'(by rw [alpha1.property]; exact m.isLt)) ∧
          absF (alpha1.val[m.val]'(by rw [alpha1.property]; exact m.isLt)) = pts.x m) := by
    intro rem
    induction rem with
    | zero =>
      intro r hr st wide alpha running at_pos hst hat crun arun hw0 hw4 hw5 hal
      have hr27 : r = 27#u8 := UScalar.val_eq_imp _ _ (by change r.val = 27; omega)
      subst hr27
      have hat5619 : at_pos = 5619#usize := UScalar.val_eq_imp _ _ (by
        unfold recordOffset at hat; simp at hat; change at_pos.val = 5619; omega)
      subst hat5619
      have hrun_f : absF running = f pts.x := by
        have hv27 : (27#u8).val = 27 := rfl
        rw [arun, hv27]; unfold targetRunning
        rw [ite_eq_right (by decide : ¬ (27 ≤ 16)), ite_eq_right (by decide : (27 : ℕ) ≠ 17),
            dite_eq_left (by decide : (27 : ℕ) ≤ 27)]
        exact hchain.3
      refine ⟨wide, alpha, running, ?_, crun, hrun_f,
        fun k => hw0 k (by change k.val < 27; omega), (hw4 (by decide)).1, (hw4 (by decide)).2,
        fun k => hw5 k (by change 5 + k.val < 27; omega), fun m => hal m (by change 17 + m.val < 27; omega)⟩
      unfold f5w24_verify.read_rows_loop; rw [loop]; dsimp only
      unfold f5w24_verify.read_rows_loop.body
      have hnext_none : core.iter.range.IteratorRange.next core.iter.range.StepU8 { start := 27#u8, «end» := 27#u8 } =
          Result.ok (none, { start := 27#u8, «end» := 27#u8 }) := by
        simp [core.iter.range.IteratorRange.next, core.iter.range.StepU8,
          core.iter.range.UScalarStep, core.clone.CloneU8, core.cmp.PartialOrdU8,
          core.cmp.impls.PartialOrdU8.lt]
      rw [hnext_none, prod_bind_ok, bind_ok]
      simp only [hst]; rfl
    | succ rem ih =>
      intro r hr st wide alpha running at_pos hst hat crun arun hw0 hw4 hw5 hal
      have hrlt : r.val < 27 := by omega
      let r1 : U8 := UScalar.ofNatCore (r.val + 1) (by change r.val + 1 < 2 ^ 8; omega)
      have hr1v : r1.val = r.val + 1 := rfl
      have hnext_some : core.iter.range.IteratorRange.next core.iter.range.StepU8 { start := r, «end» := 27#u8 } =
          Result.ok (some r, { start := r1, «end» := 27#u8 }) := by
        unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
          core.clone.CloneU8 core.cmp.PartialOrdU8 core.cmp.impls.PartialOrdU8.lt
          core.iter.range.UScalarStep.forward_checked
        simp only [liftFun2, liftFun1, core.clone.impls.CloneU8.clone, show r.val < (27#u8).val from hrlt,
          decide_true, ↓reduceIte, bind_tc_ok, bind_ok]
        have hle255 : r.val + (1#usize).val ≤ UScalar.max .U8 := by
          simp only [UScalar.max, UScalar.size_def, UScalarTy.numBits]; change r.val + 1 ≤ 2 ^ 8 - 1; omega
        rw [dite_eq_left hle255, bind_ok]
        congr 3
      -- Fetch and parse row `r` from `sem_prefix`
      obtain ⟨v, hfetch, hv_bytes⟩ := fetch_record xfull r hrlt.le sem_prefix hsem_len hsem_slice at_pos hat
      have hrow_eq := sem_prefix_rowRecord_eq H a t actOf hv W i L hL hlive xfull hx_sem r hrlt.le
      have hwire_r := wire_semantic_row_slice H a t actOf hv W i L hL hlive r hrlt.le
      have hvalid_r : validRecord r (ProverRefine2.bytes v.val) := by
        refine ⟨?_, ?_⟩
        · rw [hv_bytes, hrow_eq]; exact hwire_r.2
        · rw [hv_bytes, hrow_eq, hwire_r.1]
          exact List.take_left' (by unfold tagHeader le32; simp)
      have hpt := parse_tagged r hrlt.le v
      rw [ite_eq_left hvalid_r] at hpt
      obtain ⟨data, hparse, hdata_val⟩ := hpt
      have hv_len : v.val.length = 5 + (tagged r).2.val := by
        rw [← bytes_length, hv_bytes, hrow_eq]; exact hwire_r.2
      have hdata_len : data.val.length = (tagged r).2.val := by
        rw [hdata_val, List.length_drop, hv_len]; omega
      have hdata_bytes : ProverRefine2.bytes data.val = Online.body req W L i r.val (tagged r).2.val := by
        rw [hdata_val, bytes_drop_l, hv_bytes, hrow_eq, hwire_r.1]
        exact List.drop_left' (by unfold tagHeader le32; simp)
      -- Run `read_row` via `row_view` + `tag_calls` + `semAbsorbSampleStep_eq_log`
      have hrv := row_view r hrlt sem_prefix at_pos inst hash st running v data hfetch hparse
      obtain ⟨sample, hsample_c, hsample_a, htag⟩ := tag_calls inst hash O hO r st v (tagged r).2 hv_len
        (rowTail r (rowEnd r at_pos) data running)
      have hsh_r : Exchange.shape r.val = some ([byte (tagged r).1], (tagged r).2.val) := by
        unfold Exchange.shape tagged
        split_ifs <;> first | rfl | omega
      have hlog_step := semAbsorbSampleStep_eq_log H a t actOf hv W i (by rw [← hL]; exact hlive)
        r.val hrlt [byte (tagged r).1] (tagged r).2.val hsh_r []
      dsimp only at hlog_step
      rw [← hL] at hlog_step
      have htk_eq : taggedKey r st v =
          octets (value (block (rawP ⟨3 * r.val, by omega⟩))) ++ [0, (160 + r.val).toUInt8] ++
            ([byte (tagged r).1] ++ le32 (tagged r).2.val ++ Online.body req W L i r.val (tagged r).2.val) := by
        unfold taggedKey rowFrame
        rw [hst, hv_bytes, hrow_eq, hwire_r.1]; unfold tagHeader; simp only [List.append_assoc]; rfl
      have hst_next : O (suffix (O (taggedKey r st v)) 2) = block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩) := by
        have h1 := hlog_step.1
        unfold semAbsorbSampleStep at h1; dsimp only at h1
        have hfin_r1 : (⟨3 * r1.val, by rw [hr1v]; omega⟩ : Fin 245) = ⟨3 * r.val + 3, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hr1v]; omega)
        rw [hfin_r1, ← h1, htk_eq]; rfl
      have hsample_eq : absF sample = Online.Wire.scalar e₀ rawP (2 + 3 * r.val) := by
        have h2 := hlog_step.2.2
        unfold semAbsorbSampleStep at h2; dsimp only at h2
        rw [hsample_a, ← h2, htk_eq]; rfl
      -- Compute `rowTail` result `(run_next)` for `r < 16`, `r = 16`, or `17 ≤ r < 27`
      have htail_res : ∃ run_next : Quintic,
          rowTail r (rowEnd r at_pos) data running (O (suffix (O (taggedKey r st v)) 2)) sample =
            Result.ok (.Ok (rowEnd r at_pos, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), sample, run_next)) ∧
          CanonF run_next ∧ absF run_next = targetRunning r1.val := by
        rw [hst_next]; unfold rowTail
        by_cases h16lt : r < 16#u8
        · have hr16 : r.val < 16 := h16lt
          rw [ite_eq_left h16lt]
          refine ⟨running, rfl, crun, ?_⟩
          rw [arun]; unfold targetRunning
          rw [ite_eq_left (by omega : r.val ≤ 16), ite_eq_left (by rw [hr1v]; omega)]
        · rw [ite_eq_right h16lt]
          by_cases h16eq : r = 16#u8
          · rw [ite_eq_left h16eq]
            have hr16v : r.val = 16 := congrArg UScalar.val h16eq
            let tot16 : F := Online.Wire.backward pts y2 last 10
            have hbody16 : ProverRefine2.bytes data.val = encF tot16 := by
              rw [hdata_bytes, h16eq]
              have h20 : (tagged 16#u8).2.val = 20 := by unfold tagged; rfl
              have h16v' : (16#u8).val = 16 := rfl
              rw [h16v', h20]
              unfold Online.body Online.words
              rw [ite_eq_right (by decide : 16 ≠ 4), ite_eq_right (by decide : 16 ≠ 31),
                  ite_eq_right (by decide : 16 ≠ 33)]
              have h1 : (List.ofFn fun j : Fin (20 / 4) => le32 ((realArith e₀ a t actOf).body d rawP 16 j.val).val).flatten =
                  encF tot16 := by
                have h5 := flatten_encF_eq_words (fun _ : Fin 1 => tot16)
                rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil] at h5
                rw [h5]
                apply congrArg List.flatten; apply congrArg List.ofFn; funext j
                unfold realArith; dsimp only
                rw [ite_eq_left (by decide : 16 ≤ 30), ite_eq_left rfl]
              exact h1
            have hdata20 : data.val.length = 20 := by rw [hdata_len, h16eq]; rfl
            have hwok16 : wordsOK (ProverRefine2.bytes data.val) 20 := by
              rw [hbody16]; unfold encF
              exact wordsOK_words_q (n := 1) (fun j : Fin (5 * 1) => Concrete.Fibre.Base.proj ⟨j.val, j.isLt⟩ tot16)
            have hv16_c : CanonF (Replay.unpack data) :=
              (Replay.unpack_ok data).mpr (fun j hj => hwok16.2 j hj)
            have hfp : Quintic.from_le_bytes data = Result.ok (some (Replay.unpack data)) := by
              rw [f_parse data hdata20, ite_eq_left hv16_c]
            refine ⟨Replay.unpack data, by simp only [hfp, bind_ok], hv16_c, ?_⟩
            rw [Replay.unpack_value data, hbody16]
            have hrf := readF_of_encF_words_q (fun _ : Fin 1 => tot16) 0
            have heq_b : (List.ofFn fun j : Fin (5 * 1) => le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) tot16).val).flatten =
                encF tot16 := by
              have h5 := flatten_encF_eq_words (fun _ : Fin 1 => tot16)
              rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil] at h5
              exact h5.symm
            rw [heq_b, show (0 : Fin 1).val = 0 from rfl] at hrf
            have htot_eq : tot16 = ∑ b : IOP.Bits, f (Payment.bitPoint b) := by
              have hrec0 := (recoverRounds pts hind 0).1
              have hch0 := hchain.1
              dsimp only [tot16]
              rw [hy2, hlast]
              exact hrec0.trans (by simp [IOP.boundary, hch0])
            rw [hrf, htot_eq]
            unfold targetRunning
            have hr1_17 : r1.val = 17 := by rw [hr1v]; omega
            rw [hr1_17, ite_eq_right (by decide : ¬ 17 ≤ 16), ite_eq_left rfl]
          · -- `17 ≤ r.val < 27`: `wide_round_f5`!
            rw [ite_eq_right h16eq]
            have hr17 : 17 ≤ r.val := by
              have h1 : ¬ r.val < 16 := h16lt
              have h2 : r.val ≠ 16 := fun h => h16eq (UScalar.val_eq_imp _ _ h)
              omega
            let k : Fin 10 := ⟨r.val - 17, by omega⟩
            have hkv : k.val = r.val - 17 := rfl
            have hdata540 : data.val.length = 540 := by
              rw [hdata_len]; unfold tagged
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
            have hbody_k : ProverRefine2.bytes data.val =
                (List.ofFn fun j : Fin (5 * 27) =>
                  le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) (sentAt pts y2 last k ⟨j.val / 5, by omega⟩)).val).flatten := by
              rw [hdata_bytes]
              have h540 : (tagged r).2.val = 540 := by
                unfold tagged
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
              rw [h540]; unfold Online.body Online.words
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              apply congrArg List.flatten; apply congrArg List.ofFn; funext j
              dsimp only [req]; unfold realArith; dsimp only
              rw [ite_eq_left (by omega : r.val ≤ 30), ite_eq_right (by omega : r.val ≠ 16), ite_eq_left hrlt]
              have hkfin : Fin.ofNat 10 (r.val - 17) = k := Fin.ext (Nat.mod_eq_of_lt (by omega))
              have hjfin : Fin.ofNat 27 (j.val / 5) = ⟨j.val / 5, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hkfin, hjfin]
            have hwok540 : wordsOK (ProverRefine2.bytes data.val) 540 := by
              rw [hbody_k]
              exact wordsOK_words_q (fun j : Fin (5 * 27) =>
                Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val) (sentAt pts y2 last k ⟨j.val / 5, by omega⟩))
            obtain ⟨out, hout_ok, hout_c, hout_a⟩ := wide_round_f5_refines data hdata540 running sample crun hsample_c hwok540
            refine ⟨out, by simp only [hout_ok, bind_ok, core.result.Result.Insts.CoreOpsTry.branch], hout_c, ?_⟩
            -- Identify `sem (bytes data.val)` with `partialPoly hind k (prefixAt k pts.x)` via `sem_restore_eval_eq`!
            let qpoly := Payment.partialPoly hind k (V2.Sound.prefixAt k pts.x)
            have hrec := (recoverRounds pts hind k).2
            have hcoeffs : ∀ m : Fin 27, readF (ProverRefine2.bytes data.val) m.val =
                if m.val = 0 then qpoly.val.coeff 0 else qpoly.val.coeff (m.val + 1) := fun m => by
              rw [hbody_k, readF_of_encF_words_q (sentAt pts y2 last k) m]
              unfold sentAt
              by_cases hm0 : m.val = 0
              · rw [ite_eq_left hm0, ite_eq_left hm0, hy2, hlast, hrec]
              · rw [ite_eq_right hm0, ite_eq_right hm0, hy2, Payment.recovers pts.x hind]
                have hround : Payment.roundAt ⟨27 * k.val + m.val, by omega⟩ = k :=
                  Fin.ext (by simp only [Payment.roundAt]; omega)
                have hmod : (27 * k.val + m.val) % 27 = m.val := by omega
                simp only [hround, hmod]; rfl
            have hbound : qpoly.val.eval 0 + qpoly.val.eval 1 = absF running := by
              rw [arun]; unfold targetRunning
              by_cases hk0 : k.val = 0
              · have hr17e : r.val = 17 := by omega
                have hke : k = 0 := Fin.ext hk0
                rw [hr17e, ite_eq_right (by decide : ¬ 17 ≤ 16), ite_eq_left rfl]
                simpa only [qpoly, hke, IOP.boundary] using hchain.1
              · have hrgt17 : r.val ≠ 17 := by omega
                rw [ite_eq_right (by omega), ite_eq_right hrgt17, dite_eq_left (by omega)]
                let km1 : Fin 9 := ⟨r.val - 18, by omega⟩
                have hk_succ : k = km1.succ := Fin.ext (by change r.val - 17 = (r.val - 18) + 1; omega)
                have hcs : km1.castSucc = ⟨r.val - 18, by omega⟩ := rfl
                simpa only [qpoly, hk_succ, hcs, IOP.boundary] using hchain.2 km1
            have halpha_k : absF sample = pts.x k := by
              rw [hsample_eq, points_x_eq_scalar rawP k]
              congr 1; change 2 + 3 * r.val = 53 + 3 * (r.val - 17); omega
            rw [hout_a, sem_restore_eval_eq qpoly (absF running) (absF sample) hbound (ProverRefine2.bytes data.val) hcoeffs,
                halpha_k]
            unfold targetRunning
            have hr1_gt : ¬ r1.val ≤ 16 := by rw [hr1v]; omega
            have hr1_ne : r1.val ≠ 17 := by rw [hr1v]; omega
            have hr1_le : r1.val ≤ 27 := by rw [hr1v]; omega
            rw [ite_eq_right hr1_gt, ite_eq_right hr1_ne, dite_eq_left hr1_le]
            have hidx_k : (⟨r1.val - 18, by omega⟩ : Fin 10) = k := Fin.ext (by dsimp only; rw [hr1v, hkv]; omega)
            simp only [qpoly, hidx_k]
      obtain ⟨run_next, htail_ok, crun_next, arun_next⟩ := htail_res
      have hread_row : read_row inst r sem_prefix at_pos hash st running =
          Result.ok (.Ok (rowEnd r at_pos, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), sample, run_next)) := by
        rw [hrv, htag, htail_ok]
      have hat_next : 16 + (rowEnd r at_pos).val = recordOffset r1.val := by
        rw [cursor_end r hrlt.le at_pos hat, hr1v, (offset_step r hrlt.le).2 hrlt]; omega
      -- Branch on `r` to update `wide` or `alpha`, then apply `ih`!
      by_cases hle3 : r.val ≤ 3
      · have hidx_w : (Usize.wrapping_add 13#usize (UScalar.cast .Usize r)).val = 13 + r.val := by
          have hc : (UScalar.cast .Usize r).val = r.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
            rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb] <;> omega)
          rw [usize_add_wrap_eq 13#usize _ (by rw [hc]; change 13 + r.val ≤ 2 ^ 30; omega), hc]; rfl
        obtain ⟨wide', hup, hwa, hwn⟩ := array_update_ok wide (Usize.wrapping_add 13#usize (UScalar.cast .Usize r)) sample (by change _ < 17; omega)
        obtain ⟨wide1, alpha1, run1, hrest, cr1, ar1, h1, h2, h3, h4, h5⟩ := ih r1 (by change r.val + 1 + rem = 27; omega)
          (block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩)) wide' alpha run_next (rowEnd r at_pos) rfl hat_next crun_next arun_next
          (fun k hk => by
            by_cases hkr : k.val < r.val
            · have he : wide'.val[13 + k.val]'(by rw [wide'.property]; change 13 + k.val < 17; omega) = wide.val[13 + k.val]'(by rw [wide.property]; change 13 + k.val < 17; omega) :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact hwn (13 + k.val) (by omega))
              rw [he]; exact hw0 k hkr
            · have hke : k.val = r.val := by change k.val < r.val + 1 at hk; omega
              have he : wide'.val[13 + k.val]'(by rw [wide'.property]; change 13 + k.val < 17; omega) = sample :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem, show 13 + k.val = (Usize.wrapping_add 13#usize (UScalar.cast .Usize r)).val by omega]; exact hwa)
              rw [he, hke]; exact ⟨hsample_c, hsample_eq⟩)
          (fun h => by change 4 < r.val + 1 at h; omega)
          (fun k hk => by change 5 + k.val < r.val + 1 at hk; omega)
          (fun m hm => by change 17 + m.val < r.val + 1 at hm; omega)
        refine ⟨wide1, alpha1, run1, ?_, cr1, ar1, h1, h2, h3, h4, h5⟩
        have hbody : f5w24_verify.read_rows_loop.body inst sem_prefix hash { start := r, «end» := 27#u8 } st wide alpha running at_pos =
            Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#u8 }, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), wide', alpha, run_next, rowEnd r at_pos)) := by
          unfold f5w24_verify.read_rows_loop.body
          rw [hnext_some, prod_bind_ok]; dsimp only; rw [hread_row, bind_ok]
          simp only [show 0#u8 ≤ r from Nat.zero_le _, show r ≤ 3#u8 from hle3, ↓reduceIte, bind_lift]
          refine Eq.trans (show _ = (do let a ← Array.update wide (Usize.wrapping_add 13#usize (UScalar.cast .Usize r)) sample; Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#u8 }, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), a, alpha, run_next, rowEnd r at_pos))) from rfl) ?_
          rw [hup, bind_ok]
        unfold f5w24_verify.read_rows_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hrest
      · by_cases h4 : r.val = 4
        · have hr4 : r = 4#u8 := UScalar.val_eq_imp _ _ h4
          obtain ⟨wide', hup, hwa, hwn⟩ := array_update_ok wide 12#usize sample (by decide)
          obtain ⟨wide1, alpha1, run1, hrest, cr1, ar1, h1, h2, h3, h4', h5⟩ := ih r1 (by change r.val + 1 + rem = 27; omega)
            (block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩)) wide' alpha run_next (rowEnd r at_pos) rfl hat_next crun_next arun_next
            (fun k hk => by
              have he : wide'.val[13 + k.val]'(by rw [wide'.property]; change 13 + k.val < 17; omega) = wide.val[13 + k.val]'(by rw [wide.property]; change 13 + k.val < 17; omega) :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact hwn (13 + k.val) (by change 13 + k.val ≠ 12; omega))
              rw [he]; exact hw0 k (by omega))
            (fun _ => by
              have he : wide'.val[12]'(by rw [wide'.property]; decide) = sample :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hwa)
              rw [he]; exact ⟨hsample_c, by rw [hsample_eq, h4]⟩)
            (fun k hk => by change 5 + k.val < r.val + 1 at hk; omega)
            (fun m hm => by change 17 + m.val < r.val + 1 at hm; omega)
          refine ⟨wide1, alpha1, run1, ?_, cr1, ar1, h1, h2, h3, h4', h5⟩
          have hbody : f5w24_verify.read_rows_loop.body inst sem_prefix hash { start := r, «end» := 27#u8 } st wide alpha running at_pos =
              Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#u8 }, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), wide', alpha, run_next, rowEnd r at_pos)) := by
            unfold f5w24_verify.read_rows_loop.body
            rw [hnext_some, prod_bind_ok]; dsimp only; rw [hread_row, bind_ok]
            simp only [hr4, show (0#u8 : U8) ≤ 4#u8 by decide, show ¬ ((4#u8 : U8) ≤ 3#u8) by decide, ↓reduceIte]
            refine Eq.trans (show _ = (do let a ← Array.update wide 12#usize sample; Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#u8 }, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), a, alpha, run_next, rowEnd 4#u8 at_pos))) from rfl) ?_
            rw [hup, bind_ok]
          unfold f5w24_verify.read_rows_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hrest
        · by_cases hle16 : r.val ≤ 16
          · have hge5 : 5 ≤ r.val := by omega
            have hsub5 : (U8.wrapping_sub r 5#u8).val = r.val - 5 := by
              rw [U8.wrapping_sub_val_eq]; simp only [UScalar.size_def, UScalarTy.numBits]
              change (r.val + (2 ^ 8 - 5)) % 2 ^ 8 = r.val - 5; omega
            have hidx_w : (UScalar.cast .Usize (U8.wrapping_sub r 5#u8)).val = r.val - 5 := by
              rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
                rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb, hsub5] <;> omega), hsub5]
            obtain ⟨wide', hup, hwa, hwn⟩ := array_update_ok wide (UScalar.cast .Usize (U8.wrapping_sub r 5#u8)) sample (by change _ < 17; omega)
            obtain ⟨wide1, alpha1, run1, hrest, cr1, ar1, h1, h2, h3, h4', h5⟩ := ih r1 (by change r.val + 1 + rem = 27; omega)
              (block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩)) wide' alpha run_next (rowEnd r at_pos) rfl hat_next crun_next arun_next
              (fun k _ => by
                have he : wide'.val[13 + k.val]'(by rw [wide'.property]; change 13 + k.val < 17; omega) = wide.val[13 + k.val]'(by rw [wide.property]; change 13 + k.val < 17; omega) :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact hwn (13 + k.val) (by omega))
                rw [he]; exact hw0 k (by omega))
              (fun _ => by
                have he : wide'.val[12]'(by rw [wide'.property]; decide) = wide.val[12]'(by rw [wide.property]; decide) :=
                  Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact hwn 12 (by omega))
                rw [he]; exact hw4 (by omega))
              (fun k hk => by
                by_cases hkr : 5 + k.val < r.val
                · have he : wide'.val[k.val]'(by rw [wide'.property]; change k.val < 17; omega) = wide.val[k.val]'(by rw [wide.property]; change k.val < 17; omega) :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact hwn k.val (by omega))
                  rw [he]; exact hw5 k hkr
                · have hke : k.val = r.val - 5 := by change 5 + k.val < r.val + 1 at hk; omega
                  have he : wide'.val[k.val]'(by rw [wide'.property]; change k.val < 17; omega) = sample :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem, show k.val = (UScalar.cast .Usize (U8.wrapping_sub r 5#u8)).val by omega]; exact hwa)
                  rw [he]; exact ⟨hsample_c, by rw [hsample_eq]; congr 1; omega⟩)
              (fun m hm => by change 17 + m.val < r.val + 1 at hm; omega)
            refine ⟨wide1, alpha1, run1, ?_, cr1, ar1, h1, h2, h3, h4', h5⟩
            have hbody : f5w24_verify.read_rows_loop.body inst sem_prefix hash { start := r, «end» := 27#u8 } st wide alpha running at_pos =
                Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#u8 }, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), wide', alpha, run_next, rowEnd r at_pos)) := by
              unfold f5w24_verify.read_rows_loop.body
              rw [hnext_some, prod_bind_ok]; dsimp only; rw [hread_row, bind_ok]
              simp only [show 0#u8 ≤ r from Nat.zero_le _, show ¬ (r ≤ 3#u8) from hle3, ↓reduceIte]
              refine Eq.trans (hcases_mid r _ _ _ h4 hge5 hle16) ?_
              simp only [bind_lift, hup, bind_ok]
            unfold f5w24_verify.read_rows_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hrest
          · -- `17 ≤ r.val < 27`: update `alpha[r - 17]`
            have hge17 : 17 ≤ r.val := by omega
            have hsub17 : (U8.wrapping_sub r 17#u8).val = r.val - 17 := by
              rw [U8.wrapping_sub_val_eq]; simp only [UScalar.size_def, UScalarTy.numBits]
              change (r.val + (2 ^ 8 - 17)) % 2 ^ 8 = r.val - 17; omega
            have hidx_a : (UScalar.cast .Usize (U8.wrapping_sub r 17#u8)).val = r.val - 17 := by
              rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
                rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb, hsub17] <;> omega), hsub17]
            obtain ⟨alpha', hup, haa, han⟩ := array_update_ok alpha (UScalar.cast .Usize (U8.wrapping_sub r 17#u8)) sample (by change _ < 10; omega)
            obtain ⟨wide1, alpha1, run1, hrest, cr1, ar1, h1, h2, h3, h4', h5⟩ := ih r1 (by change r.val + 1 + rem = 27; omega)
              (block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩)) wide alpha' run_next (rowEnd r at_pos) rfl hat_next crun_next arun_next
              (fun k _ => hw0 k (by omega)) (fun _ => hw4 (by omega)) (fun k _ => hw5 k (by omega))
              (fun m hm => by
                by_cases hmr : 17 + m.val < r.val
                · have he : alpha'.val[m.val]'(by rw [alpha'.property]; exact m.isLt) = alpha.val[m.val]'(by rw [alpha.property]; exact m.isLt) :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]; exact han m.val (by omega))
                  rw [he]; exact hal m hmr
                · have hme : m.val = r.val - 17 := by change 17 + m.val < r.val + 1 at hm; omega
                  have he : alpha'.val[m.val]'(by rw [alpha'.property]; exact m.isLt) = sample :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem, show m.val = (UScalar.cast .Usize (U8.wrapping_sub r 17#u8)).val by omega]; exact haa)
                  rw [he]; refine ⟨hsample_c, ?_⟩
                  rw [hsample_eq, points_x_eq_scalar rawP m]; congr 1; omega)
            refine ⟨wide1, alpha1, run1, ?_, cr1, ar1, h1, h2, h3, h4', h5⟩
            have hbody : f5w24_verify.read_rows_loop.body inst sem_prefix hash { start := r, «end» := 27#u8 } st wide alpha running at_pos =
                Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#u8 }, block (rawP ⟨3 * r1.val, by rw [hr1v]; omega⟩), wide, alpha', run_next, rowEnd r at_pos)) := by
              unfold f5w24_verify.read_rows_loop.body
              rw [hnext_some, prod_bind_ok]; dsimp only; rw [hread_row, bind_ok]
              simp only [show 0#u8 ≤ r from Nat.zero_le _, show ¬ (r ≤ 3#u8) from hle3, ↓reduceIte]
              refine Eq.trans (hcases_hi r _ _ _ h4 (by omega) hle16) ?_
              simp only [bind_lift, hup, bind_ok]
            unfold f5w24_verify.read_rows_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨wide1, alpha1, run1, hrl_ok, crun1, arun1, hw_copy, hw_th_c, hw_th_v, hw_rest, hα_ok⟩ :=
    hrows_loop 27 0#u8 (by decide) (block (rawP 0))
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO) Quintic.ZERO 32#usize
      rfl (by unfold recordOffset; simp)
      (by simp only [CanonF, CanonM31, Quintic.ZERO, ProverRefine2.limb]; decide)
      (by simp [absF, ProverRefine2.eval5, Quintic.ZERO, ProverRefine2.limb, absM31, targetRunning])
      (fun k h => False.elim (by change k.val < 0 at h; omega))
      (fun h => False.elim (by change 4 < 0 at h; omega))
      (fun k h => False.elim (by change 5 + k.val < 0 at h; omega))
      (fun m h => False.elim (by change 17 + m.val < 0 at h; omega))
  -- Step 4: Row 27 (`tail = sem_prefix[5619..)`, `parse_record_f5 27`, `decode_f_slice`, `as_chunks`, `terminal_f5w24`)
  have hwire27 := wire_semantic_row_slice H a t actOf hv W i L hL hlive 27#u8 (by decide)
  have h82 : 1 + 3 * (27#u8).val = 82 := rfl
  have h27v : (27#u8).val = 27 := rfl
  rw [h82] at hwire27
  have htail_sl : ∃ tail : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_prefix { start := 5619#usize } =
        Result.ok tail ∧
      ProverRefine2.bytes tail.val = Wire.frame L i 82 34 := by
    have hle : 5619 ≤ sem_prefix.val.length := by omega
    refine ⟨sem_prefix.drop 5619#usize,
      by simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, hle], ?_⟩
    have hrr := sem_prefix_rowRecord_eq H a t actOf hv W i L hL hlive xfull hx_sem 27#u8 (by decide)
    rw [h82] at hrr
    rw [← hrr]; unfold rowRecord
    have hro27 : recordOffset 27 = 5635 := by unfold recordOffset; simp
    have htag27 : (tagged 27#u8).2.val = 2400 := by unfold tagged; rfl
    have hdv : (sem_prefix.drop 5619#usize).val = sem_prefix.val.drop 5619 := by simp [Slice.drop]
    rw [h27v, hro27, htag27, hdv, bytes_drop_l, hsem_slice]
    simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  obtain ⟨tail, htail_ok, htail_b⟩ := htail_sl
  have hvalid27 : validRecord 27#u8 (ProverRefine2.bytes tail.val) := by
    refine ⟨by rw [htail_b]; exact hwire27.2, by rw [htail_b, hwire27.1]; exact List.take_left' (by unfold tagHeader le32; simp)⟩
  have hpt27 := parse_tagged 27#u8 (by decide) tail
  rw [ite_eq_left hvalid27] at hpt27
  obtain ⟨data27, hparse27, hdata27_val⟩ := hpt27
  have hdata27_b : ProverRefine2.bytes data27.val = Online.body req W L i 27 2400 := by
    rw [hdata27_val, bytes_drop_l, htail_b, hwire27.1]
    exact List.drop_left' (by unfold tagHeader le32; simp)
  have hdata27_len : data27.val.length = 2400 := by
    rw [← bytes_length, hdata27_b]
    have hlen27 := hwire27.2
    rw [hwire27.1, List.length_append] at hlen27
    have hth : (tagHeader 27#u8).length = 5 := by unfold tagHeader le32; simp
    have h2400 : (tagged 27#u8).2.val = 2400 := by unfold tagged; rfl
    dsimp only [req] at *
    rw [h27v, h2400] at hlen27
    omega
  -- Prove `wordsOK (bytes data27.val) 2400` and exact decoded values!
  have hbody27_eq : ProverRefine2.bytes data27.val =
      (List.ofFn fun j : Fin (5 * 120) =>
        le32 (Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
          (answerAt (Concrete.full pts (freeMap (X d) + t))
            ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP))))
            ((j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5)))).val).flatten := by
    rw [hdata27_b]; unfold Online.body Online.words
    rw [ite_eq_right (by decide : 27 ≠ 4), ite_eq_right (by decide : 27 ≠ 31), ite_eq_right (by decide : 27 ≠ 33)]
    apply congrArg List.flatten; apply congrArg List.ofFn; funext j
    dsimp only [req]; unfold realArith; dsimp only
    rw [ite_eq_left (by decide : 27 ≤ 30), ite_eq_right (by decide : 27 ≠ 16),
        ite_eq_right (by decide : ¬ 27 < 27), ite_eq_right (by decide : 27 ≠ 30), zero_add]
  have hwok27 : wordsOK (ProverRefine2.bytes data27.val) 2400 := by
    rw [hbody27_eq]
    exact wordsOK_words_q (fun j : Fin (5 * 120) =>
      Concrete.Fibre.Base.proj (Fin.ofNat 5 j.val)
        (answerAt (Concrete.full pts (freeMap (X d) + t))
          ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP))))
          ((j.val / 5) / 30) (Fin.ofNat 30 (j.val / 5))))
  have hfit120 : noWrapCount 120#usize := by
    unfold noWrapCount; rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalar.size_def, UScalarTy.numBits, hb]
  have hres120 : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new Quintic) 120#usize =
      Result.ok (.Ok (), alloc.vec.Vec.new Quintic) :=
    htr (alloc.vec.Vec.new Quintic) 120#usize .quintic (by simp [alloc.vec.Vec.new, reserveByteBound])
  obtain ⟨vals, hdec_ok, hdec_spec⟩ := decode_reserved data27 120#usize hfit120 hdata27_len
    (alloc.vec.Vec.new Quintic) hres120
  rw [show 20 * (120#usize).val = 2400 from rfl, ite_eq_left hwok27] at hdec_ok
  have hdec := hdec_spec hwok27
  -- Slice `vals[0..90)`, `as_chunks 30`, `TryFromSharedArraySlice.try_from 3`
  have hvals_len : vals.val.length = 120 := hdec.1
  have hvs : vals.slice.val = vals.val := rfl
  obtain ⟨s4, hs4_ok, hs4_v⟩ : ∃ s4 : Slice Quintic,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) vals { «end» := 90#usize } = Result.ok s4 ∧
      s4.val = vals.val.take 90 := by
    refine ⟨Slice.from (vals.val.take 90) (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) vals.property),
      by simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, hvs, hvals_len], by simp⟩
  have hs4_len : s4.val.length = 90 := by rw [hs4_v, List.length_take, hvals_len]; decide
  obtain ⟨s5, rem5, hch_ok, _, hs5_len, hs5_at⟩ := chunk_rows s4 hs4_len
  let claimsArr : Array (Array Quintic 30#usize) 3#usize := Array.from s5.val (by rw [hs5_len]; rfl)
  have htry_ok : core.array.TryFromSharedArraySlice.try_from 3#usize s5 = Result.ok (.Ok claimsArr) := by
    unfold core.array.TryFromSharedArraySlice.try_from
    have hl3 : s5.len = 3#usize := UScalar.val_eq_imp _ _ (by simp [Slice.len, hs5_len])
    rw [dite_eq_left hl3]
  -- Identify `claimsArr[p][l]`, `wide1`, `alpha1`, and `vals[119]` with `fullTrace`!
  have hans_val : ∀ (m : Fin 120),
      CanonF (vals.val[m.val]'(by rw [hvals_len]; exact m.isLt)) ∧
      absF (vals.val[m.val]'(by rw [hvals_len]; exact m.isLt)) =
        answerAt (Concrete.full pts (freeMap (X d) + t))
          ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP))))
          (m.val / 30) (Fin.ofNat 30 m.val) := fun m => by
    obtain ⟨q, hq, cq, vq⟩ := hdec.2 m.val m.isLt
    have heq : vals.val[m.val]'(by rw [hvals_len]; exact m.isLt) = q :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hq)
    rw [heq]; refine ⟨cq, ?_⟩
    rw [vq, hbody27_eq]
    have hrf := readF_of_encF_words_q (fun k : Fin 120 =>
      answerAt (Concrete.full pts (freeMap (X d) + t))
        ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP))))
        (k.val / 30) (Fin.ofNat 30 k.val)) m
    exact hrf
  let claimsF : Fin 3 → Fin 30 → F := fun p l =>
    answerAt (Concrete.full pts (freeMap (X d) + t))
      ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP)))) p.val l
  let wideF : Fin 17 → F := fun j => absF (wide1.val[j.val]'(by rw [wide1.property]; exact j.isLt))
  have hcl_match : ∀ (p : Fin 3) (l : Fin 30),
      let q := (claimsArr.val[p.val]'(by rw [claimsArr.property]; exact p.isLt)).val[l.val]'(by
        rw [(claimsArr.val[p.val]'(by rw [claimsArr.property]; exact p.isLt)).property]; exact l.isLt)
      CanonF q ∧ absF q = claimsF p l := fun p l => by
    obtain ⟨row, hrow, hr_val⟩ := hs5_at p
    have hcp : claimsArr.val[p.val]'(by rw [claimsArr.property]; exact p.isLt) = row :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem]; simpa [claimsArr] using hrow)
    have hql : row.val[l.val]'(by rw [row.property]; exact l.isLt) = vals.val[30 * p.val + l.val]'(by rw [hvals_len]; omega) := by
      have h1 : row.val[l.val]'(by rw [row.property]; exact l.isLt) = ((s4.val.drop (30 * p.val)).take 30).get ⟨l.val, by simp [hs4_len]; omega⟩ := by
        simp [hr_val]
      rw [h1, List.get_eq_getElem, List.getElem_take, List.getElem_drop]
      simp only [hs4_v, List.getElem_take]
    have hq_eq : (claimsArr.val[p.val]'(by rw [claimsArr.property]; exact p.isLt)).val[l.val]'(by
        rw [(claimsArr.val[p.val]'(by rw [claimsArr.property]; exact p.isLt)).property]; exact l.isLt) =
        vals.val[30 * p.val + l.val]'(by rw [hvals_len]; omega) := by
      simpa only [hcp] using hql
    rw [hq_eq]
    have hm := hans_val ⟨30 * p.val + l.val, by omega⟩
    have hdiv : (30 * p.val + l.val) / 30 = p.val := by omega
    have hmod : Fin.ofNat 30 (30 * p.val + l.val) = l := Fin.ext (by simp [Fin.ofNat])
    simpa only [claimsF, hdiv, hmod] using hm
  have hwide_c : ∀ j : Fin 17, CanonF (wide1.val[j.val]'(by rw [wide1.property]; exact j.isLt)) := fun j => by
    by_cases h12 : j.val < 12
    · exact (hw_rest ⟨j.val, h12⟩).1
    · by_cases he12 : j.val = 12
      · have hje : j = 12 := Fin.ext he12; rw [hje]; exact hw_th_c
      · have hj4 : j.val - 13 < 4 := by omega
        have h := (hw_copy ⟨j.val - 13, hj4⟩).1
        have h13 : 13 + (j.val - 13) = j.val := by omega
        simpa only [h13] using h
  obtain ⟨tval, htval_ok, htval_c, htval_a0⟩ := hterm claimsArr alpha1 wide1
    (fun p l => (hcl_match p l).1) (fun m => (hα_ok m).1) hwide_c
  have htval_a : absF tval = V2.Prover7.terminal a.statement claimsF pts.x wideF := by
    rw [htval_a0]
    congr 1
    · funext p l; exact (hcl_match p l).2
    · funext m; exact (hα_ok m).2
  -- Check `val3[119] + wide1[11] * tval` equals `f pts.x = absF run1`!
  have h119_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) vals
      (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize) =
      Result.ok (vals.val[119]'(by rw [hvals_len]; decide)) := by
    have h119 : (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize).val = 119 := by
      unfold COLS; rw [usize_add_wrap_eq _ 29#usize (by rw [usize_mul_wrap_eq 3#usize 30#usize (by decide)]; decide),
        usize_mul_wrap_eq 3#usize 30#usize (by decide)]; decide
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, Slice.index_usize,
      hvs, h119, List.getElem?_eq_getElem (i := 119) (by rw [hvals_len]; decide)]
  have hw11_idx : Array.index_usize wide1 11#usize = Result.ok (wide1.val[11]'(by rw [wide1.property]; decide)) := by
    simp [Array.index_usize, List.getElem?_eq_getElem (i := 11) (by rw [wide1.property]; decide)]
  obtain ⟨q1, hq1_ok, cq1, aq1⟩ := f_mul (wide1.val[11]'(by rw [wide1.property]; decide)) tval (hw_rest 11).1 htval_c
  obtain ⟨q2, hq2_ok, cq2, aq2⟩ := f_add (vals.val[119]'(by rw [hvals_len]; decide)) q1 (hans_val 119).1 cq1
  have hq2_eq_f : absF q2 = f pts.x := by
    rw [aq2, aq1, htval_a]
    have heta : absF (wide1.val[11]'(by rw [wide1.property]; decide)) = Online.Wire.scalar e₀ rawP 50 :=
      (hw_rest 11).2
    have hcopy : V2.Prover7.copyCoins wideF =
        ((Online.Wire.scalar e₀ rawP 2, Online.Wire.scalar e₀ rawP 5),
         Online.Wire.scalar e₀ rawP 8, Online.Wire.scalar e₀ rawP 11) := by
      have h13 : wideF 13 = Online.Wire.scalar e₀ rawP 2 := (hw_copy 0).2
      have h14 : wideF 14 = Online.Wire.scalar e₀ rawP 5 := (hw_copy 1).2
      have h15 : wideF 15 = Online.Wire.scalar e₀ rawP 8 := (hw_copy 2).2
      have h16 : wideF 16 = Online.Wire.scalar e₀ rawP 11 := (hw_copy 3).2
      show ((wideF 13, wideF 14), wideF 15, wideF 16) = _
      rw [h13, h14, h15, h16]
    have heqpt : V2.Prover7.equalityPoint wideF = fun m : Fin 10 => Online.Wire.scalar e₀ rawP (2 + 3 * (5 + m.val)) := by
      funext m
      have h := (hw_rest ⟨m.val, by omega⟩).2
      have hi : 17 + 3 * m.val = 2 + 3 * (5 + m.val) := by omega
      rw [← hi]; exact h
    have hmu : wideF 10 = Online.Wire.scalar e₀ rawP 47 := (hw_rest 10).2
    have hth : wideF 12 = Online.Wire.scalar e₀ rawP 14 := hw_th_v
    have h119_ans : absF (vals.val[119]'(by rw [hvals_len]; decide)) =
        answerAt (Concrete.full pts (freeMap (X d) + t))
          ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP)))) 3 29 := by
      have hm := (hans_val ⟨119, by decide⟩).2
      simpa only [show (119 : ℕ) / 30 = 3 by decide, show Fin.ofNat 30 119 = (29 : IOP.Col) by decide] using hm
    have hq2_end : absF (vals.val[119]'(by rw [hvals_len]; decide)) +
        absF (wide1.val[11]'(by rw [wide1.property]; decide)) * V2.Prover7.terminal a.statement claimsF pts.x wideF =
        endValue a e₀ rawP pts (Concrete.full pts (freeMap (X d) + t))
          ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP)))) := by
      rw [h119_ans, heta]
      unfold endValue Payment.Pin3.terminalAt V2.Prover7.terminal
      rw [hcopy, heqpt, hmu, hth]
      have hcomp_eq : Payment.Pin3.atPoint a.statement
          ((Online.Wire.scalar e₀ rawP 2, Online.Wire.scalar e₀ rawP 5),
           Online.Wire.scalar e₀ rawP 8, Online.Wire.scalar e₀ rawP 11)
          pts.x (V2.Prover7.extend claimsF) =
          Payment.Pin3.atPoint a.statement
          ((Online.Wire.scalar e₀ rawP 2, Online.Wire.scalar e₀ rawP 5),
           Online.Wire.scalar e₀ rawP 8, Online.Wire.scalar e₀ rawP 11)
          pts.x (fun q => answerAt (Concrete.full pts (freeMap (X d) + t))
            ((jointMatrix pts).mulVecLin (jointVec e₀ d (actOf (X d) (copyCh e₀ rawP)))) q.val) := by
        funext j
        simp only [Payment.Pin3.atPoint, Payment.Pin3.helperAt, Payment.Pin3.atSlot,
          V2.Prover7.extend, claimsF,
          dite_eq_left (by decide : (0 : Fin 4).val < 3),
          dite_eq_left (by decide : (1 : Fin 4).val < 3),
          dite_eq_left (by decide : (2 : Fin 4).val < 3)]
      rw [hcomp_eq]
      rfl
    rw [hq2_end, ← jointVecEq e₀ pts d (actOf (X d) (copyCh e₀ rawP))]
    rw [endValueEq a e₀ t ht (X d) rawP (actOf (X d) (copyCh e₀ rawP)) z rfl d]
    exact terminalAt_vary_eq_summand a.statement pts fix ht29 u (Honest.value e₀ 21 z.2) pts.x
  have hne_false : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic run1 q2 = Result.ok false :=
    quintic_ne_false_of_absF_eq crun1 cq2 (arun1.trans hq2_eq_f.symm)
  -- Assemble `read_state_f5_with_slices`
  refine ⟨alpha1, vals, data27, ?_, fun m => (hα_ok m).1, fun m => (hα_ok m).2, hdata27_b, hdec⟩
  unfold f5w24_verify.read_state_f5_with_slices
  have hsem_sz : f5w24_format.SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [f5w24_format.SEMANTIC_BYTES] using semantic_size
  have hlen_ne : (Slice.len sem_prefix != 8024#usize) = false := by
    have : Slice.len sem_prefix = 8024#usize := UScalar.val_eq_imp _ _ (by simp [Slice.len, hsem_len])
    simp [this]
  have h4cols : Usize.wrapping_mul 4#usize COLS = 120#usize :=
    UScalar.val_eq_imp _ _ (by unfold COLS; rw [usize_mul_wrap_eq 4#usize 30#usize (by decide)]; decide)
  have h3cols : Usize.wrapping_mul 3#usize COLS = 90#usize :=
    UScalar.val_eq_imp _ _ (by unfold COLS; rw [usize_mul_wrap_eq 3#usize 30#usize (by decide)]; decide)
  rw [hsem_sz, bind_ok, hlen_ne, ite_eq_right Bool.false_ne_true, hroot_ok, bind_ok, hpub, bind_ok]
  rw [show core.result.Result.map_err
      (f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError inst)
      (core.result.Result.Ok pub_bytes) () = Result.ok (core.result.Result.Ok pub_bytes) from rfl, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) pub_bytes) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue pub_bytes) from rfl, bind_ok]
  dsimp only
  rw [bind_lift, bind_lift, bind_lift, bind_lift, bind_lift]
  have hdig0 : inst.digest hash (publicParts pub_bytes root_sl) = Result.ok (block (rawP 0)) := by
    rw [hO.1]; exact congrArg Result.ok hst0_eq
  change (do let state ← inst.digest hash (publicParts pub_bytes root_sl); _) = _
  rw [hdig0, bind_tc_ok]
  have hrr_ok : f5w24_verify.read_rows inst sem_prefix hash (block (rawP 0))
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO) =
      Result.ok (core.result.Result.Ok (5619#usize, block (rawP 81), run1), wide1, alpha1) := by
    unfold f5w24_verify.read_rows; rw [hrl_ok, bind_ok]; rfl
  rw [hrr_ok, prod_bind_ok]
  simp only [show core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := verifier.Error) (5619#usize, block (rawP 81), run1)) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue (5619#usize, block (rawP 81), run1)) from rfl, bind_ok]
  refine Eq.trans (show _ = (do
    let tail ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sem_prefix { start := 5619#usize }
    let r3 ← f5w24_format.parse_record_f5 27#u8 tail
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let i4 ← lift (Usize.wrapping_mul 4#usize f5w24_format.COLS)
      let r4 ← f5w24_verify.decode_f_slice val2 i4
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let i5 ← lift (Usize.wrapping_mul 3#usize f5w24_format.COLS)
        let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) val3 { «end» := i5 }
        let (s5, _) ← core.slice.Slice.as_chunks 30#usize s4
        let r5 ← core.array.TryFromSharedArraySlice.try_from 3#usize s5
        let r6 ← core.result.Result.map_err
          (f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError inst) r5 ()
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let r7 ← aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub val4 alpha1 wide1
          let r8 ← core.result.Result.map_err
            (f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError inst) r7 ()
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf5 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let i6 ← lift (Usize.wrapping_mul 3#usize f5w24_format.COLS)
            let i7 ← lift (Usize.wrapping_add i6 29#usize)
            let mask ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) val3 i7
            let q ← Array.index_usize wide1 11#usize
            let q1 ← Quintic.mul q val5
            let q2 ← Quintic.add mask q1
            let b ← core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic run1 q2
            if b then Result.ok (core.result.Result.Err verifier.Error.Semantic)
            else Result.ok (core.result.Result.Ok (alpha1, val3, block (rawP 81)))
          | core.ops.control_flow.ControlFlow.Break res_err =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err
        | core.ops.control_flow.ControlFlow.Break res_err =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err
      | core.ops.control_flow.ControlFlow.Break res_err =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err
    | core.ops.control_flow.ControlFlow.Break res_err =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ (core.convert.FromSame verifier.Error) res_err) from rfl) ?_
  rw [htail_ok, bind_ok, hparse27, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) data27) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue data27) from rfl, bind_ok]; dsimp only
  rw [bind_lift, h4cols, hdec_ok, bind_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) vals) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue vals) from rfl, bind_ok]; dsimp only
  rw [bind_lift, h3cols, hs4_ok, bind_ok, hch_ok, prod_bind_ok]
  rw [h3cols] at h119_idx
  simp only [htry_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift,
    htval_ok, h119_idx, hw11_idx, hq1_ok, hq2_ok, hne_false, Bool.false_eq_true, ↓reduceIte]

#print axioms sem_restore_eval_eq
#print axioms read_state_f5_with_slices_exact
end V2.Coupling.Fifteen.Arith
