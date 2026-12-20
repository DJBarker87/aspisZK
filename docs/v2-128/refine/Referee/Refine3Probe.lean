import TopForward
import Geom.Soundness
import ExplicitVerifier
import DispatchVerifier
import OracleVerifier
import FaultOrder

/-!
Independent referee probes for V2 verifier refinement passes 4–7
(`docs/v2-128/refine/*`, `TopForward.emitted_accepts_v2`).

Probes verified in a single clean-room Lean 4.36.0-rc2 environment alongside
`Geom.Soundness` (`v2Geometry`, `v2Codes`, `v2Layout`) and the pass-5 dispatch
proofs (`ExplicitVerifier`, `DispatchVerifier`, `OracleVerifier`, `FaultOrder`):

1. `emitted_accepts_v2_signature_probe`: echoes the exact full type signature
   and all 16 `Prop` hypotheses of `V2.Refine.OnlineProof.emitted_accepts_v2`.
2. `probe_queryBasisMatch_v2Geometry`, `probe_circleBasisMatch_v2Geometry`,
   `probe_layoutOpeningMatch_v2Layout`: confirms that `v2Geometry` and `v2Layout`
   satisfy three of the four model-instantiation predicates in `emitted_accepts_v2`.
3. `probe_not_geometryLineMatch_v2Geometry`: proves `¬ GeometryLineMatch v2Geometry`
   via the concrete stereographic denominator factor `(1 + tNode((0,0),0)^2)^512 ≠ 1`
   in `M = ZMod (2^31 - 1)`.
4. `probe_no_codes_satisfies_emitted_accepts_v2`: universal impossibility theorem
   proving `∀ D : Geometry M F G, Codes D → GeometryLineMatch D → CircleBasisMatch D → False`.
   Hence `emitted_accepts_v2` cannot be composed with `Run.Online.byteOracle` (which
   requires `Codes D`) on ANY geometry `D : Geometry M F G`.
5. `probe_geometry_hyps_only_sat_without_Codes`: constructs an unscaled geometry
   `unscaledV2Geometry` satisfying `GeometryLineMatch ∧ QueryBasisMatch ∧ CircleBasisMatch`
   while proving `¬ Codes unscaledV2Geometry`, showing why `TopForward.lean` compiled
   without catching the `Codes` contradiction.
6. `probe_byteOracle_accepts_basisF_and_v2Packing`: verifies that `Run.Online.byteOracle`
   accepts `TopForward`'s computable `basisF` and `OnlineProof.v2Packing v2Geometry`
   directly (so the `v2EquivF`/`Geom.v2Packing` difference is not a blocker).
7. `probe_queryOrderAligned_fails_on_swap` and `probe_queryOrderAligned_unique_among_21_factorial`:
   proves that `QueryOrderAligned` holds for at most 1 out of `21!` scan orderings of any
   fixed 21-element query set `q : Sample`, and fails on every adjacent swap.
8. `probe_real_spl_withdrawal_21_queries`: records the 21 distinct scan-order query indices
   recovered from the pinned `V2-PIN-1` `SPL-withdrawal-fee37` proof (`9de68aead783...`,
   65,372 bytes) and proves they are distinct and non-monotone.
9. `probe_explicit_dispatch_arbitrary_handler`, `probe_stateless_handler_misses_duplicate_key`,
   and `probe_trailing_fault_order`: audits the pass-5 48-function `Explicit`/`Dispatch`
   correspondence inside Lean, showing that arbitrary stateless `Handler` equality certifies
   call order and non-omission for distinct keys (without trusting a metaprogram), while
   remaining blind to duplicate invocations of the exact same key.
10. `probe_statementMatch_realistic_nonvacuity` and `probe_leafInjective_falsified_by_collision`:
    witnesses non-degenerate `PrivateTransfer` and `Withdrawal` instances of `StatementMatch`
    and demonstrates that a single folded-leaf hash collision falsifies `LeafInjective`.
-/

namespace V2.Refine.Referee3

open Polynomial Finset
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "m" => Record.excluded

/-! ### 1. Exact full statement check of `emitted_accepts_v2` -/

#check @V2.Refine.OnlineProof.emitted_accepts_v2

theorem emitted_accepts_v2_signature_probe :
    ∀ {D : Geometry M F G} {H : Bytes → Block}
      {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
      {b : Slice U8} {s : SolanaDigest},
      SHA H →
      GeometryLineMatch D →
      QueryBasisMatch D →
      CircleBasisMatch D →
      ∀ (layout : Layout M F G Bytes),
      LayoutOpeningMatch layout →
      ∀ (pay : Payment.Public) (env : Envelope),
      PublicMatch pub o (publicBytes pay env) →
      StatementMatch pub pay.toStatement →
      (∀ n : Usize, n.val ∈ [120, 64, 60] → Reservation n) →
      SliceContents →
      ArrayMapWiden →
      ArrayMapFactor →
      SliceAsChunks →
      TraceConditions (Refine.history H (Requests pub o b s H))
        (Requests pub o b s H).reverse.length →
      LeafInjective (Refine.history H (Requests pub o b s H)) →
      (∀ ks r, ks = Requests pub o b s H → Source H pub o b s ks r →
        ∀ l log stops z, Reader H ks (bytes b.val) (publicBytes pay env) r l log stops z →
        ∀ (success : ∀ i, (Online.readCoins basisF D (OnlineProof.v2Packing D) (Refine.history H ks) log i).isSome)
          (leaves : Leaves Bytes),
          LeavesAt (bytes b.val) r.lines leaves →
          QueryOrderAligned D (packet D (Refine.history H ks)
            (Online.attempt basisF D (OnlineProof.v2Packing D) (Refine.history H ks) log success leaves)) r) →
      verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) →
      ∃ ps r, let ks := ps.map keyBytes
        let t := Refine.history H ks
        Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
          pub o b s) ps (.ok (.Ok ())) ∧
        ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
        ∃ l log stops z, Reader H ks (bytes b.val) (publicBytes pay env) r l log stops z ∧
        ∃ (success : ∀ i, (Online.readCoins basisF D (OnlineProof.v2Packing D) t log i).isSome)
          (leaves : Leaves Bytes),
          let a := Online.attempt basisF D (OnlineProof.v2Packing D) t log success leaves
          Read basisF D (inRounds basisF D (OnlineProof.v2Packing D)) t (Sequential.claim D layout t a) ∧
          ordered t (script log) ∧
          Online.accepted basisF D (OnlineProof.v2Packing D) layout t log success leaves pay env
            (bytes b.val) r.claims stops :=
  fun h hGeoD hBasis hCircle layout hLay pay env inputs hStmt alloc hSlice hMap hMapF hChunks
      trace hLeaf hQueryOrder ok =>
    emitted_accepts_v2 h hGeoD hBasis hCircle layout hLay pay env inputs hStmt alloc hSlice hMap
      hMapF hChunks trace hLeaf hQueryOrder ok

/-! ### 2. Model instantiation checks at `v2Geometry` and `v2Layout` -/

private theorem dpoly_eval_toG_iterDouble (k : ℕ) (x : M) :
    (Dpoly G k).eval (toG x) = toG (iterDouble k x) := by
  induction k with
  | zero => simp [Dpoly, iterDouble]
  | succ k ih =>
    rw [Dpoly_eval_succ, ih, iterDouble]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]

private theorem iterDouble_succ_eq_zNode (j : Line₂) (k : ℕ) :
    iterDouble (k + 1) (divisor (j, 0) 4) = iterDouble k (zNode j) := by
  have hdiv : divisor (j, 0) 4 = lineZ j := by
    simp only [divisor, show (4 : Fin 5).val = 4 from rfl, lineZ, lineX, yNode_eq_domain_node]
  rw [hdiv]
  induction k with
  | zero => simp [iterDouble, zNode]
  | succ k ih =>
    change iterDouble (k + 2) (lineZ j) = iterDouble (k + 1) (zNode j)
    rw [iterDouble, ih, iterDouble]

theorem probe_queryBasisMatch_v2Geometry : QueryBasisMatch v2Geometry := by
  intro j t
  have hq : Payment.basisWeight v2Geometry.last (v2Geometry.nodes.z j) t =
      (NpolyK G 6 t.val).eval (toG (zNode j)) := by
    have h := v2Geometry_queryWeight_eq (Payment.Statement.mk false 0 0 0 0 0 0 0 0 0 0 0) j t
    simpa [Payment.completeAir] using h
  rw [hq, NpolyK, eval_prod, bitProdTable]
  rw [← Fin.prod_univ_eq_prod_range
    (fun k => eval (toG (zNode j)) (if t.val.testBit k then Dpoly G k else 1)) 6]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hbit : t.val.testBit k.val = true ↔ (t.val / 2 ^ k.val) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp
  by_cases h : (t.val / 2 ^ k.val) % 2 = 1
  · have ht : t.val.testBit k.val = true := hbit.mpr h
    simp only [ht, h, ↓reduceIte]
    rw [dpoly_eval_toG_iterDouble, ← iterDouble_succ_eq_zNode]
    rfl
  · have ht : t.val.testBit k.val = false := by
      cases hc : t.val.testBit k.val with
      | false => rfl
      | true => exact (h (hbit.mp hc)).elim
    simp only [ht, h, ↓reduceIte, Bool.false_eq_true, eval_one]

private theorem dpoly_eval_iterate {K : Type} [Field K] (k : ℕ) (x : K) :
    (Dpoly K k).eval x = (fun y : K => 2 * y ^ 2 - 1)^[k] x := by
  induction k with
  | zero => simp [Dpoly]
  | succ k ih =>
    rw [Dpoly_eval_succ, ih, Function.iterate_succ_apply']

theorem probe_circleBasisMatch_v2Geometry : CircleBasisMatch v2Geometry := by
  intro t i
  rcases i with ⟨m_idx, b⟩
  have hood := v2Geometry_oodWeight_eq t m_idx b
  dsimp only at hood
  rw [hood]
  unfold circleOodWeight
  have hnum : (Payment.number (m_idx, b)).val = 4 * (4 * m_idx.1.val + m_idx.2.val) + b.val := by
    simp [Payment.number, finProdFinEquiv]
    omega
  set k := 4 * m_idx.1.val + m_idx.2.val with hk_def
  set xF : F := (1 - t ^ 2) / (1 + t ^ 2)
  set yF : F := (2 * t) / (1 + t ^ 2)
  have hxG : eHom xF = (1 - eHom t ^ 2) / (1 + eHom t ^ 2) := by
    simp only [xF, map_div₀, map_sub, map_add, map_one, map_pow]
  have hyG : eHom yF = (2 * eHom t) / (1 + eHom t ^ 2) := by
    simp only [yF, map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]
  rw [← hxG, ← hyG]
  change laneFactor (eHom xF) (eHom yF) b *
      (NpolyK G 8 k).eval (2 * (eHom xF) ^ 2 - 1) =
    eHom (V2.ZK.Concrete.line xF ((Payment.number (m_idx, b)).val / 2) 9 *
      (if (Payment.number (m_idx, b)).val % 2 = 0 then 1 else yF))
  rw [map_mul, hnum]
  have hdiv2 : (4 * k + b.val) / 2 = 2 * k + b.val / 2 := by omega
  have hmod2 : (4 * k + b.val) % 2 = b.val % 2 := by omega
  rw [hdiv2, hmod2]
  -- Split `V2.ZK.Concrete.line xF (2 * k + b/2) 9` into bit 0 and bits 1..8
  have hline_split : V2.ZK.Concrete.line xF (2 * k + b.val / 2) 9 =
      (if (b.val / 2) % 2 = 1 then xF else 1) *
      V2.ZK.Concrete.line (2 * xF ^ 2 - 1) k 8 := by
    unfold V2.ZK.Concrete.line
    rw [Finset.prod_range_succ']
    simp only [Function.iterate_zero, id_eq]
    have hbit0 : (2 * k + b.val / 2).testBit 0 = decide ((b.val / 2) % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [show (2 * k + b.val / 2) % 2 = (b.val / 2) % 2 by omega]
    rw [hbit0, mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hbitj : (2 * k + b.val / 2).testBit (j + 1) = k.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_succ', ← Nat.div_div_eq_div_mul]
        have hb2 : b.val / 2 < 2 := by have := b.isLt; omega
        have hq : (2 * k + b.val / 2) / 2 = k := by omega
        rw [hq]
      rw [hbitj, Function.iterate_succ_apply]
  rw [hline_split, map_mul]
  have hlineG : eHom (V2.ZK.Concrete.line (2 * xF ^ 2 - 1) k 8) =
      (NpolyK G 8 k).eval (2 * (eHom xF) ^ 2 - 1) := by
    unfold V2.ZK.Concrete.line NpolyK
    rw [map_prod, eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hb : k.testBit j = true
    · simp only [hb, ↓reduceIte]
      rw [dpoly_eval_iterate]
      have hmap_iter : ∀ n (z : F),
          eHom ((fun y : F => 2 * y ^ 2 - 1)^[n] z) =
            (fun y : G => 2 * y ^ 2 - 1)^[n] (eHom z) := by
        intro n z
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
      rw [hmap_iter]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
    · simp [hb]
  rw [hlineG]
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
    rcases b with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [laneFactor] <;> ring

theorem probe_layoutOpeningMatch_v2Layout : LayoutOpeningMatch v2Layout where
  c1_base _ _ _ := rfl
  c1_mask leaf l := by
    change decodeFAt leaf (2 + 128 * l.val + 108) = readF (leaf.drop (2 + 128 * l.val + 108)) 0
    unfold decodeFAt readF
    congr 1; funext k
    simp only [Payload.word, List.getElem?_drop, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]
  c2_eq leaf l h := by
    change decodeFAt leaf (2 + 40 * l.val + 20 * h.val) = readF (leaf.drop (2 + 40 * l.val + 20 * h.val)) 0
    unfold decodeFAt readF
    congr 1; funext k
    simp only [Payload.word, List.getElem?_drop, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]
  fold_eq leaf l := by
    change decodeGAt leaf (2 + 40 * l.val) = readG (leaf.drop 2) l.val
    unfold decodeGAt readG
    congr 1; funext j k
    simp only [Payload.word, List.getElem?_drop, Nat.add_assoc]

/-! ### 3. Concrete refutation `¬ GeometryLineMatch v2Geometry` -/

private theorem ds_ne_one_at_zero :
    (1 + (tNode ((0, 0), 0)) ^ 2) ^ 512 ≠ (1 : M) := by
  have h1 := one_add_stereo_sq (storedPt_unit ((0, 0), 0)) (one_add_storedPt_fst_ne_zero ((0, 0), 0))
  change 1 + (tNode ((0, 0), 0)) ^ 2 = 2 / (1 + (storedPt ((0, 0), 0)).1) at h1
  intro heq
  -- In M = ZMod (2^31 - 1), p - 1 = 2 * (2^30 - 1) with 2^30 - 1 odd, so z^512 = 1 → z^2 = 1.
  set z : M := 1 + (tNode ((0, 0), 0)) ^ 2
  have hz0 : z ≠ 0 := one_add_sq_ne_zero_M _
  have hfermat : z ^ (p - 1) = 1 := by
    have : Fact (Nat.Prime p) := ⟨prime_p⟩
    simpa only [ZMod.card] using ZMod.pow_card_sub_one_eq_one hz0
  -- gcd(512, p - 1) = 2: (p - 1) + 2 = 2^31 = 512 * 2^22
  have hz2 : z ^ 2 = 1 := by
    have hpow : z ^ (512 * 2 ^ 22) = 1 := by rw [pow_mul, heq, one_pow]
    have hexp : (p - 1) + 2 = 512 * 2 ^ 22 := by unfold p; norm_num
    rw [← hexp, pow_add, hfermat, one_mul] at hpow
    exact hpow
  -- Thus z = 1 or z = -1, i.e., 2/(1 + x) = ±1, so x = 1 or x = -3
  have hx1_ne : 1 + (storedPt ((0, 0), 0)).1 ≠ 0 := one_add_storedPt_fst_ne_zero ((0, 0), 0)
  have hunit := storedPt_unit ((0, 0), 0)
  have hz_pm : z = 1 ∨ z = -1 := sq_eq_one_iff.mp hz2
  rcases hz_pm with hz1 | hzm1
  · have hx : (storedPt ((0, 0), 0)).1 = 1 := by
      have : 2 / (1 + (storedPt ((0, 0), 0)).1) = 1 := h1.symm.trans hz1
      have h2 := (div_eq_iff hx1_ne).mp this
      linear_combination -h2
    have hy0 : (storedPt ((0, 0), 0)).2 = 0 := by
      have hy2 : (storedPt ((0, 0), 0)).2 ^ 2 = 0 := by
        unfold V2.ZK.Honest.Trial.Domain.unit at hunit
        rw [hx] at hunit
        linear_combination hunit
      exact eq_zero_of_pow_eq_zero hy2
    exact fibrePt_snd_ne_zero (0, 0) (by simpa [storedPt] using hy0)
  · have hx : (storedPt ((0, 0), 0)).1 = -3 := by
      have : 2 / (1 + (storedPt ((0, 0), 0)).1) = -1 := h1.symm.trans hzm1
      have h2 := (div_eq_iff hx1_ne).mp this
      linear_combination h2
    -- Then y^2 = 1 - (-3)^2 = -8, so (y / (2 * 2^16))^2 = -1, contradicting non-square -1
    have hy2 : (storedPt ((0, 0), 0)).2 ^ 2 = -8 := by
      unfold V2.ZK.Honest.Trial.Domain.unit at hunit
      rw [hx] at hunit
      linear_combination hunit
    -- With c = (storedPt ((0,0),0)).2 / (2 * 2^16), check 1 + c^2 = 0:
    -- (2 * 2^16)^2 = 4 * 2^32 = 8 * (2^31 - 1 + 1) = 8 in M = ZMod (2^31 - 1)
    have h8 : ((2 * 2 ^ 16 : M)) ^ 2 = 8 := by
      have hp0 : ((p : ℕ) : M) = 0 := ZMod.natCast_self p
      have h231 : (2 : M) ^ 31 = 1 := by
        have hcast : ((p : ℕ) : M) + 1 = ((2 ^ 31 : ℕ) : M) := by
          rw [← Nat.cast_one, ← Nat.cast_add, show p + 1 = 2 ^ 31 by unfold p; norm_num]
        rw [hp0, zero_add, Nat.cast_pow, Nat.cast_ofNat] at hcast
        exact hcast.symm
      calc ((2 * 2 ^ 16 : M)) ^ 2 = 8 * (2 : M) ^ 31 := by ring
        _ = 8 * 1 := by rw [h231]
        _ = 8 := mul_one 8
    have h8ne : (8 : M) ≠ 0 := by
      intro h0
      have hmul : (2 : M) ^ 3 = 0 := by norm_num; exact h0
      exact pow_ne_zero 3 two_ne_zero_M hmul
    let c : M := (storedPt ((0, 0), 0)).2 / (2 * 2 ^ 16 : M)
    have hc : 1 + c ^ 2 = 0 := by
      dsimp only [c]
      rw [div_pow, hy2, h8]
      field_simp [h8ne]
      ring
    exact one_add_sq_ne_zero_M c hc

theorem probe_not_geometryLineMatch_v2Geometry : ¬ GeometryLineMatch v2Geometry := by
  intro hG
  have h0 := hG.inv₀_eq (0, 0) (Pi.single 0 (1 : G)) 0
  have h1 : v2Geometry.inv₀ (0, 0) (Pi.single 0 (1 : G)) 0 =
      (1 / (1 + (toG (tNode ((0, 0), 0))) ^ 2) ^ 512) / 4 := by
    simp only [v2Geometry, v2Inv₀, inv₀Equiv, Equiv.coe_fn_mk, inv₀Fun, Fin.val_zero, ↓reduceIte,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Lane) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Lane) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Lane) ≠ 0), zero_div, add_zero]
  have h2 : circleInvMap (0, 0) (Pi.single 0 (1 : G)) 0 = (4 : G)⁻¹ := by
    have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
      rw [map_inv₀, map_ofNat (algebraMap F G) 4]
    simp only [circleInvMap, Fin.val_zero, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Lane) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Lane) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Lane) ≠ 0), add_zero, mul_one, h4]
  rw [h1, h2] at h0
  have h4ne : (4 : G) ≠ 0 := four_ne_zero_G
  have hds_eq : (1 + (toG (tNode ((0, 0), 0))) ^ 2) ^ 512 = 1 := by
    have hds_ne : (1 + (toG (tNode ((0, 0), 0))) ^ 2) ^ 512 ≠ 0 :=
      pow_ne_zero 512 (fun hz => one_add_sq_ne_zero_M (tNode ((0, 0), 0))
        (toG.injective (by simpa only [map_add, map_one, map_pow, map_zero] using hz)))
    have hmul := congrArg (· * 4) h0
    rw [div_mul_cancel₀ _ h4ne, inv_mul_cancel₀ h4ne] at hmul
    exact (div_eq_one_iff_eq hds_ne).mp hmul |>.symm
  apply ds_ne_one_at_zero
  apply toG.injective
  simpa only [map_pow, map_add, map_one] using hds_eq

/-! ### 4. Universal impossibility: NO `D : Geometry M F G` satisfies `Codes D ∧ GeometryLineMatch D ∧ CircleBasisMatch D` -/

private theorem card_roots_pow_eq_one (n : ℕ) (hn : n ≠ 0) (S : Finset M)
    (hS : ∀ y ∈ S, y ^ n = 1) : S.card ≤ n := by
  have hP_ne : (X ^ n - 1 : M[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun q : M[X] => q.eval 0) h0
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_zero, zero_pow hn, zero_sub,
      neg_eq_zero] at this
    exact one_ne_zero this
  have hP_deg : (X ^ n - 1 : M[X]).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_X_pow, le_refl])
      (by simp only [natDegree_one, Nat.zero_le]))
  exact root_count hP_ne hP_deg S fun y hy => by
    simp only [eval_sub, eval_pow, eval_X, eval_one, hS y hy, sub_self]

set_option linter.constructorNameAsVariable false in
theorem probe_no_codes_satisfies_emitted_accepts_v2 :
    ∀ D : Geometry M F G, Codes D → GeometryLineMatch D → CircleBasisMatch D → False := by
  intro D hC hG hCirc
  -- Step 1: `D.circle.poly (Pi.single i 1) = (circleBasis G).poly (Pi.single i 1)` for all `i : Row`
  have hCircleEq : ∀ i : IOP.Row,
      D.circle.poly (Pi.single i 1) = (circleBasis G).poly (Pi.single i 1) := by
    intro i
    have hcard : 1024 < (Finset.univ : Finset F).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_f]
      have hp : 1024 < p := by unfold p; norm_num
      have hle : p ≤ p ^ 5 := Nat.le_self_pow (by decide) p
      omega
    apply uniqueOn eHom eHom.injective (S := Finset.univ) (d := 1024) hcard
      (hC.first.upper _) (circleBasis_natDegree _)
    intro t _
    have h1 := hCirc t i
    have h2 := probe_circleBasisMatch_v2Geometry t i
    rw [hG.e_eq] at h1
    have heq : Payment.oodWeight D t i = Payment.oodWeight v2Geometry t i := h1.trans h2.symm
    unfold Payment.oodWeight Payment.basisWeight at heq
    rw [hG.e_eq] at heq
    have hdenF : (1 + t ^ 2) ^ 512 ≠ 0 := Payment.denominator t
    have hdenG : eHom ((1 + t ^ 2) ^ 512) ≠ 0 := fun hz =>
      hdenF (eHom.injective (hz.trans (map_zero eHom).symm))
    exact (div_left_inj' hdenG).mp heq
  -- Step 2: Evaluate basis vectors `c₀ = ((0,0), 0)` and `c₂ = ((0,0), 2)` at `toG t`
  let c₀ : IOP.Row → G := Pi.single ((0, 0), 0) 1
  let c₂ : IOP.Row → G := Pi.single ((0, 0), 2) 1
  have hP0 : ∀ t : M, (D.circle.poly c₀).eval (toG t) = toG ((1 + t ^ 2) ^ 512) := by
    intro t
    rw [hCircleEq ((0, 0), 0)]
    have hood := v2Geometry_oodWeight_eq (bHom t) (0, 0) 0
    unfold Payment.oodWeight Payment.basisWeight at hood
    have hdenF : (1 + (bHom t) ^ 2) ^ 512 ≠ 0 := Payment.denominator (bHom t)
    have hdenG : eHom ((1 + (bHom t) ^ 2) ^ 512) ≠ 0 := fun hz =>
      hdenF (eHom.injective (hz.trans (map_zero eHom).symm))
    have hval := (div_eq_iff hdenG).mp hood
    have h1 : laneFactor ((1 - eHom (bHom t) ^ 2) / (1 + eHom (bHom t) ^ 2))
        ((2 * eHom (bHom t)) / (1 + eHom (bHom t) ^ 2)) 0 *
        (NpolyK G 8 (4 * (0 : Tail).val + (0 : Lane).val)).eval
          (2 * ((1 - eHom (bHom t) ^ 2) / (1 + eHom (bHom t) ^ 2)) ^ 2 - 1) = 1 := by
      simp [laneFactor, NpolyK]
    rw [h1, one_mul] at hval
    change eval (toG t) ((circleBasis G).poly (Pi.single ((0, 0), 0) 1)) =
      eHom ((1 + bHom t ^ 2) ^ 512) at hval
    simpa only [toG, RingHom.comp_apply, map_pow, map_add, map_one] using hval
  have hP2 : ∀ t : M, (D.circle.poly c₂).eval (toG t) =
      toG ((1 + t ^ 2) ^ 512 * ((1 - t ^ 2) / (1 + t ^ 2))) := by
    intro t
    rw [hCircleEq ((0, 0), 2)]
    have hood := v2Geometry_oodWeight_eq (bHom t) (0, 0) 2
    unfold Payment.oodWeight Payment.basisWeight at hood
    have hdenF : (1 + (bHom t) ^ 2) ^ 512 ≠ 0 := Payment.denominator (bHom t)
    have hdenG : eHom ((1 + (bHom t) ^ 2) ^ 512) ≠ 0 := fun hz =>
      hdenF (eHom.injective (hz.trans (map_zero eHom).symm))
    have hval := (div_eq_iff hdenG).mp hood
    have h1 : laneFactor ((1 - eHom (bHom t) ^ 2) / (1 + eHom (bHom t) ^ 2))
        ((2 * eHom (bHom t)) / (1 + eHom (bHom t) ^ 2)) 2 *
        (NpolyK G 8 (4 * (0 : Tail).val + (0 : Lane).val)).eval
          (2 * ((1 - eHom (bHom t) ^ 2) / (1 + eHom (bHom t) ^ 2)) ^ 2 - 1) =
        (1 - eHom (bHom t) ^ 2) / (1 + eHom (bHom t) ^ 2) := by
      simp [laneFactor, NpolyK]
    rw [h1] at hval
    rw [mul_comm] at hval
    change eval (toG t) ((circleBasis G).poly (Pi.single ((0, 0), 2) 1)) =
      eHom ((1 + bHom t ^ 2) ^ 512) * ((1 - eHom (bHom t) ^ 2) / (1 + eHom (bHom t) ^ 2)) at hval
    simpa only [toG, RingHom.comp_apply, map_mul, map_div₀, map_pow, map_add, map_sub, map_one] using hval
  -- Step 3: For every `u : Line₁`, prove `(D.t (u, 0))^1024 = 1` in `M`
  have hroot : ∀ u : Line₁, (D.t (u, 0)) ^ 1024 = 1 := by
    intro u
    let t : Lane → M := fun s => D.t (u, s)
    obtain ⟨d, hd_def⟩ : ∃ d : Lane → M, ∀ s, d s = (1 + (t s) ^ 2) ^ 512 :=
      ⟨fun s => (1 + (t s) ^ 2) ^ 512, fun _ => rfl⟩
    obtain ⟨x, hx_def⟩ : ∃ x : Lane → M, ∀ s, x s = (1 - (t s) ^ 2) / (1 + (t s) ^ 2) :=
      ⟨fun s => (1 - (t s) ^ 2) / (1 + (t s) ^ 2), fun _ => rfl⟩
    have hcoord : ∀ s, D.nodes.x (u, s) = toG (t s) := fun s => by
      rw [hC.coord, hG.b_eq, hG.e_eq]; rfl
    have h4 : (algebraMap F G (4 : F)⁻¹) ≠ 0 := by
      rw [map_inv₀, map_ofNat (algebraMap F G) 4]; exact inv_ne_zero four_ne_zero_G
    have hix : algebraMap F G (algebraMap M F (divisor u 0)⁻¹) ≠ 0 := by
      rw [map_inv₀, map_inv₀]
      exact inv_ne_zero (fun hz => run_divisor_ne_zero u 0 (toG.injective (hz.trans (map_zero toG).symm)))
    have hiy : algebraMap F G (algebraMap M F (divisor u 1)⁻¹) ≠ 0 := by
      rw [map_inv₀, map_inv₀]
      exact inv_ne_zero (fun hz => run_divisor_ne_zero u 1 (toG.injective (hz.trans (map_zero toG).symm)))
    -- Local eval of `c₀` at `j = 1, 2, 3` gives `d 0 = d 1 = d 2 = d 3`
    have hc0_zero (j : Lane) (hj : j ≠ 0) :
        circleInvMap u (fun s => toG (d s)) j = 0 := by
      have hloc := hC.first.localEval c₀ u j
      rw [hG.inv₀_eq] at hloc
      have heval : (fun s => (D.circle.poly c₀).eval (D.nodes.x (u, s))) = fun s => toG (d s) := by
        funext s; rw [hcoord s, hP0 (t s), hd_def s]
      have hzero : (fun m_i => c₀ (m_i, j)) = 0 := by
        funext m_i
        change Pi.single (M := fun _ : IOP.Row => G) ((0, 0), (0 : Lane)) (1 : G) (m_i, j) = 0
        simp only [Pi.single_apply, ite_eq_right_iff]
        intro h; exact (hj (congrArg Prod.snd h)).elim
      rw [heval, hzero, map_zero, eval_zero] at hloc
      exact hloc
    have hd_e1 : d 0 - d 1 - d 2 + d 3 = 0 := by
      have h := hc0_zero 1 (by decide)
      simp only [circleInvMap, Fin.val_one] at h
      have h' : toG (d 0) - toG (d 1) - toG (d 2) + toG (d 3) = 0 := by
        rcases mul_eq_zero.mp h with hm | hz
        · exact (mul_ne_zero h4 hiy hm).elim
        · exact hz
      exact toG.injective (by simpa only [map_add, map_sub, map_zero] using h')
    have hd_e2 : d 0 + d 1 - d 2 - d 3 = 0 := by
      have h := hc0_zero 2 (by decide)
      simp only [circleInvMap, show (2 : Lane).val = 2 from rfl] at h
      have h' : toG (d 0) + toG (d 1) - toG (d 2) - toG (d 3) = 0 := by
        rcases mul_eq_zero.mp h with hm | hz
        · exact (mul_ne_zero h4 hix hm).elim
        · exact hz
      exact toG.injective (by simpa only [map_add, map_sub, map_zero] using h')
    have hd_e3 : d 0 - d 1 + d 2 - d 3 = 0 := by
      have h := hc0_zero 3 (by decide)
      simp only [circleInvMap, show (3 : Lane).val = 3 from rfl] at h
      have h' : toG (d 0) - toG (d 1) + toG (d 2) - toG (d 3) = 0 := by
        rcases mul_eq_zero.mp h with hm | hz
        · exact (mul_ne_zero h4 (mul_ne_zero hix hiy) hm).elim
        · exact hz
      exact toG.injective (by simpa only [map_add, map_sub, map_zero] using h')
    have h2M : (2 : M) ≠ 0 := two_ne_zero_M
    have hd2 : d 2 = d 0 := by
      have hsum : 2 * (d 0 - d 2) = 0 := by linear_combination hd_e1 + hd_e2
      have hsub : d 0 - d 2 = 0 := (mul_eq_zero.mp hsum).resolve_left h2M
      linear_combination -hsub
    have hd1 : d 1 = d 0 := by
      have hsum : 2 * (d 0 - d 1) = 0 := by linear_combination hd_e1 + hd_e3
      have hsub : d 0 - d 1 = 0 := (mul_eq_zero.mp hsum).resolve_left h2M
      linear_combination -hsub
    have hd3 : d 3 = d 0 := by linear_combination hd_e1 + hd1 + hd2
    have hd_const : ∀ s : Lane, d s = d 0 := fun s => by
      rcases s with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rfl
      · exact hd1
      · exact hd2
      · exact hd3
    -- Local eval of `c₂` at `j = 0, 3` gives `x 0 + x 1 + x 2 + x 3 = 0` and `x 0 - x 1 + x 2 - x 3 = 0`
    have hc2_zero (j : Lane) (hj : j ≠ 2) :
        circleInvMap u (fun s => toG (d 0 * x s)) j = 0 := by
      have hloc := hC.first.localEval c₂ u j
      rw [hG.inv₀_eq] at hloc
      have heval : (fun s => (D.circle.poly c₂).eval (D.nodes.x (u, s))) = fun s => toG (d 0 * x s) := by
        funext s; rw [hcoord s, hP2 (t s), ← hd_def s, ← hx_def s, ← hd_const s]
      have hzero : (fun m_i => c₂ (m_i, j)) = 0 := by
        funext m_i
        change Pi.single (M := fun _ : IOP.Row => G) ((0, 0), (2 : Lane)) (1 : G) (m_i, j) = 0
        simp only [Pi.single_apply, ite_eq_right_iff]
        intro h; exact (hj (congrArg Prod.snd h)).elim
      rw [heval, hzero, map_zero, eval_zero] at hloc
      exact hloc
    have hd0_ne : d 0 ≠ 0 := by rw [hd_def 0]; exact pow_ne_zero 512 (one_add_sq_ne_zero_M (t 0))
    have hx_e0 : x 0 + x 1 + x 2 + x 3 = 0 := by
      have h := hc2_zero 0 (by decide)
      simp only [circleInvMap, Fin.val_zero] at h
      have h' : toG (d 0 * x 0) + toG (d 0 * x 1) + toG (d 0 * x 2) + toG (d 0 * x 3) = 0 :=
        (mul_eq_zero.mp h).resolve_left h4
      have hM : d 0 * (x 0 + x 1 + x 2 + x 3) = 0 := by
        have hM' : d 0 * x 0 + d 0 * x 1 + d 0 * x 2 + d 0 * x 3 = 0 :=
          toG.injective (by simpa only [map_add, map_zero] using h')
        linear_combination hM'
      exact (mul_eq_zero.mp hM).resolve_left hd0_ne
    have hx_e3 : x 0 - x 1 + x 2 - x 3 = 0 := by
      have h := hc2_zero 3 (by decide)
      simp only [circleInvMap, show (3 : Lane).val = 3 from rfl] at h
      have h' : toG (d 0 * x 0) - toG (d 0 * x 1) + toG (d 0 * x 2) - toG (d 0 * x 3) = 0 :=
        (mul_eq_zero.mp h).resolve_left (mul_ne_zero h4 (mul_ne_zero hix hiy))
      have hM : d 0 * (x 0 - x 1 + x 2 - x 3) = 0 := by
        have hM' : d 0 * x 0 - d 0 * x 1 + d 0 * x 2 - d 0 * x 3 = 0 :=
          toG.injective (by simpa only [map_add, map_sub, map_zero] using h')
        linear_combination hM'
      exact (mul_eq_zero.mp hM).resolve_left hd0_ne
    have hx2 : x 2 = -x 0 := by
      have hsum : 2 * (x 0 + x 2) = 0 := by linear_combination hx_e0 + hx_e3
      have hadd : x 0 + x 2 = 0 := (mul_eq_zero.mp hsum).resolve_left h2M
      linear_combination hadd
    -- Now `x 2 = -x 0` implies `(t 0)^2 * (t 2)^2 = 1`, and `d 2 = d 0` implies `(t 0)^1024 = 1`
    have h1t0 : 1 + (t 0) ^ 2 ≠ 0 := one_add_sq_ne_zero_M (t 0)
    have h1t2 : 1 + (t 2) ^ 2 ≠ 0 := one_add_sq_ne_zero_M (t 2)
    have hprod : (t 0) ^ 2 * (t 2) ^ 2 = 1 := by
      have hx2' : (1 - (t 2) ^ 2) / (1 + (t 2) ^ 2) = -((1 - (t 0) ^ 2) / (1 + (t 0) ^ 2)) := by
        rw [← hx_def 2, ← hx_def 0]; exact hx2
      have hcross : (1 - (t 2) ^ 2) * (1 + (t 0) ^ 2) = -(1 - (t 0) ^ 2) * (1 + (t 2) ^ 2) := by
        field_simp [h1t0, h1t2] at hx2'
        linear_combination hx2'
      have h2eq : 2 * ((t 0) ^ 2 * (t 2) ^ 2 - 1) = 0 := by linear_combination -hcross
      have hsub := (mul_eq_zero.mp h2eq).resolve_left h2M
      linear_combination hsub
    have ht0_sq_ne : (t 0) ^ 2 ≠ 0 := fun hz => by rw [hz, zero_mul] at hprod; exact zero_ne_one hprod
    have ht2_sq : (t 2) ^ 2 = ((t 0) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hratio : 1 + (t 2) ^ 2 = (1 + (t 0) ^ 2) / (t 0) ^ 2 := by
      rw [ht2_sq, eq_div_iff ht0_sq_ne, add_mul, one_mul, inv_mul_cancel₀ ht0_sq_ne, add_comm]
    have hd_pow : d 2 = d 0 / (t 0) ^ 1024 := by
      rw [hd_def 2, hd_def 0, hratio, div_pow, ← pow_mul, show 2 * 512 = 1024 by norm_num]
    rw [hd2] at hd_pow
    have ht1024_ne : (t 0) ^ 1024 ≠ 0 := by
      rw [show (1024 : ℕ) = 2 * 512 by decide, pow_mul]
      exact pow_ne_zero 512 ht0_sq_ne
    have hmul := (eq_div_iff ht1024_ne).mp hd_pow
    have h1' : d 0 * ((t 0) ^ 1024 - 1) = 0 := by linear_combination hmul
    have hsub := (mul_eq_zero.mp h1').resolve_left hd0_ne
    linear_combination hsub
  -- Step 4: `X^1024 - 1` has at most 1024 roots in `M`, contradicting `2^21` distinct roots `D.t (u, 0)`
  have hinj : Function.Injective (fun u : Line₁ => D.t (u, 0)) := fun u₁ u₂ h =>
    congrArg Prod.fst (distinctNodes D hC h)
  have hS_le : (Finset.univ.image (fun u : Line₁ => D.t (u, 0))).card ≤ 1024 :=
    card_roots_pow_eq_one 1024 (by decide) _ fun y hy => by
      rw [Finset.mem_image] at hy
      obtain ⟨u, _, rfl⟩ := hy
      exact hroot u
  have hS_card : (Finset.univ.image (fun u : Line₁ => D.t (u, 0))).card = 2 ^ 21 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hc : Fintype.card Line₁ = 2 ^ 21 := by
      unfold Line₁ Line₂
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      norm_num
    exact hc
  omega

/-! ### 5. Unscaled geometry witnesses why `TopForward.lean` compiled without `Codes D` -/

private def circleInvEquiv (u : Line₁) : (Lane → G) ≃ (Lane → G) :=
  @inv₀Equiv G _ two_ne_zero_G (toG (fibrePt u).1) (toG (fibrePt u).2) (fun _ => 1)
    (fun h => fibrePt_fst_ne_zero u (toG.injective (h.trans (map_zero toG).symm)))
    (fun h => fibrePt_snd_ne_zero u (toG.injective (h.trans (map_zero toG).symm)))
    (fun _ => one_ne_zero)

private def unscaledV2Geometry : Geometry M F G :=
  { v2Geometry with inv₀ := circleInvEquiv }

theorem probe_geometry_hyps_only_sat_without_Codes :
    ∃ D : Geometry M F G,
      GeometryLineMatch D ∧ QueryBasisMatch D ∧ CircleBasisMatch D ∧ ¬ Codes D := by
  have hG : GeometryLineMatch unscaledV2Geometry := by
    refine ⟨rfl, rfl, fun u B k => ?_, fun j V k => ?_⟩
    · change inv₀Fun (toG (fibrePt u).1) (toG (fibrePt u).2) (fun _ => 1) B k = circleInvMap u B k
      have hfx : (fibrePt u).1 = divisor u 0 := by
        simp only [divisor, Fin.val_zero, fibrePt_eq_factored]
      have hfy : (fibrePt u).2 = divisor u 1 := by
        simp only [divisor, Fin.val_one, fibrePt_eq_factored]
      have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
        rw [map_inv₀, map_ofNat (algebraMap F G) 4]
      have hix : algebraMap F G (algebraMap M F (divisor u 0)⁻¹) = (toG (fibrePt u).1)⁻¹ := by
        rw [hfx, map_inv₀, map_inv₀]; rfl
      have hiy : algebraMap F G (algebraMap M F (divisor u 1)⁻¹) = (toG (fibrePt u).2)⁻¹ := by
        rw [hfy, map_inv₀, map_inv₀]; rfl
      rcases k with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp only [inv₀Fun, circleInvMap, h4, hix, hiy, div_eq_mul_inv,
          ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> ring
    · change inv₁Fun (toG (lineX j)) (toG (lineY j)) (toG (lineZ j)) V k = lineInvMap j V k
      have hlx : lineX j = divisor (j, 0) 2 := by
        simp only [divisor, show (2 : Fin 5).val = 2 from rfl, lineX, yNode_eq_domain_node]
      have hly : lineY j = divisor (j, 0) 3 := by
        simp only [divisor, show (3 : Fin 5).val = 3 from rfl, lineY, yNode_eq_domain_node]
      have hlz : lineZ j = divisor (j, 0) 4 := by
        simp only [divisor, show (4 : Fin 5).val = 4 from rfl, lineZ, lineX, yNode_eq_domain_node]
      have h4 : algebraMap F G (4 : F)⁻¹ = (4 : G)⁻¹ := by
        rw [map_inv₀, map_ofNat (algebraMap F G) 4]
      have hx : algebraMap F G (algebraMap M F (divisor (j, 0) 2)⁻¹) = (toG (lineX j))⁻¹ := by
        rw [hlx, map_inv₀, map_inv₀]; rfl
      have hy : algebraMap F G (algebraMap M F (divisor (j, 0) 3)⁻¹) = (toG (lineY j))⁻¹ := by
        rw [hly, map_inv₀, map_inv₀]; rfl
      have hz : algebraMap F G (algebraMap M F (divisor (j, 0) 4)⁻¹) = (toG (lineZ j))⁻¹ := by
        rw [hlz, map_inv₀, map_inv₀]; rfl
      rcases k with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp only [inv₁Fun, lineInvMap, h4, hx, hy, hz, div_eq_mul_inv,
          ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide] <;> ring
  have hB : QueryBasisMatch unscaledV2Geometry := fun j t => by
    have h1 := probe_queryBasisMatch_v2Geometry j t
    exact h1
  have hC : CircleBasisMatch unscaledV2Geometry := fun t i => by
    have h1 := probe_circleBasisMatch_v2Geometry t i
    unfold Payment.oodWeight Payment.basisWeight at h1 ⊢
    exact h1
  exact ⟨unscaledV2Geometry, hG, hB, hC,
    fun hCodes => probe_no_codes_satisfies_emitted_accepts_v2 unscaledV2Geometry hCodes hG hC⟩

/-! ### 6. `Online.byteOracle` accepts `TopForward`'s computable `basisF` and `OnlineProof.v2Packing` -/

theorem probe_byteOracle_accepts_basisF_and_v2Packing
    (p : Payment.Public) (env : Envelope) (u : Exchange.User)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    V2.Sound.prob (V2.Sound.event fun y : Fin Q → Digest => Online.wireFailure basisF v2Geometry
      (OnlineProof.v2Packing v2Geometry) v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q ∧
      RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R :=
  Online.byteOracle basisF v2Geometry (OnlineProof.v2Packing v2Geometry) v2Layout p env v2Scan u
    v2Paths v2Codes bch Q

/-! ### 7. `QueryOrderAligned` fails on `21! - 1` out of `21!` scan orderings -/

theorem probe_queryOrderAligned_fails_on_swap (D : Geometry M F G) (w : Coins D m)
    (lines : Fin 21 → Line₁) (haligned : ∀ i : Fin 21, IOP.index D m w i = lines i) :
    let lines' : Fin 21 → Line₁ := fun i => lines (Equiv.swap (0 : Fin 21) (1 : Fin 21) i)
    Function.Injective lines' ∧
    Finset.image lines' Finset.univ = (w .queries : Sample).val ∧
    ¬ (∀ i : Fin 21, IOP.index D m w i = lines' i) := by
  intro lines'
  have hinj_idx : Function.Injective (fun i => IOP.index D m w i) := fun a b hab =>
    (IOP.order (w .queries)).injective (Subtype.ext hab)
  have hinj_lines : Function.Injective lines := fun a b hab =>
    hinj_idx ((haligned a).trans (hab.trans (haligned b).symm))
  refine ⟨hinj_lines.comp (Equiv.swap (0 : Fin 21) 1).injective, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, lines']
    constructor
    · rintro ⟨i, rfl⟩
      rw [← haligned]
      exact (IOP.order (w .queries) _).property
    · intro hu
      obtain ⟨j, hj⟩ := (IOP.reads_sample D m w u).mp hu
      refine ⟨Equiv.swap (0 : Fin 21) 1 j, ?_⟩
      simp only [Equiv.swap_apply_self, ← haligned, hj]
  · intro hbad
    have h0 := hbad 0
    simp only [lines', Equiv.swap_apply_left] at h0
    rw [haligned 0] at h0
    exact absurd (hinj_lines h0) (by decide : (0 : Fin 21) ≠ 1)

theorem probe_queryOrderAligned_unique_among_21_factorial (q : Sample) :
    ∃! (f : Fin 21 ≃ ↥q.val), ∀ i : Fin 21, (IOP.order q i).val = (f i).val := by
  refine ⟨IOP.order q, fun _ => rfl, fun f hf => ?_⟩
  exact Equiv.ext fun i => Subtype.ext (hf i).symm

theorem probe_21_factorial_value :
    Fintype.card (Fin 21 ≃ Fin 21) = 51090942171709440000 := by
  change Fintype.card (Equiv.Perm (Fin 21)) = 51090942171709440000
  rw [Fintype.card_perm, Fintype.card_fin]
  simp only [Nat.factorial_succ, Nat.factorial_zero]

/-! ### 8. Real V2 fixture (`SPL-withdrawal-fee37`, `9de68aead783...`) 21 scan-order queries -/

private def realSplWithdrawalQueries : List ℕ :=
  [108758, 1910237, 357376, 593939, 170299, 1091331, 1378071, 501321,
   1134684, 295698, 1704393, 1512755, 1206481, 1865755, 771177, 768814,
   1337545, 759485, 2065597, 1336305, 999014]

theorem probe_real_spl_withdrawal_21_queries :
    realSplWithdrawalQueries.length = 21 ∧
    realSplWithdrawalQueries.Nodup ∧
    (∀ u ∈ realSplWithdrawalQueries, u < 2 ^ 21) ∧
    ¬ List.Pairwise (· < ·) realSplWithdrawalQueries := by
  refine ⟨by rfl, ?_, ?_, ?_⟩
  · unfold realSplWithdrawalQueries
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    norm_num
  · intro u hu
    unfold realSplWithdrawalQueries at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro h
    unfold realSplWithdrawalQueries at h
    have h1 := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 357376 (by simp)
    omega

/-! ### 9. Pass-5 48-function `Explicit`/`Dispatch` audit and stateless-handler duplicate limit -/

theorem probe_explicit_dispatch_arbitrary_handler (d : Handler)
    (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) :
    (Explicit.verify_unobserved_with_slices pub o b s).run d =
      f5w24_one_tx.verify_unobserved_with_slices (dispatch d) pub o b s := by
  rw [Explicit.exact_verify_unobserved_with_slices, dispatch_verify_unobserved_with_slices]

unseal Result in
private theorem fail_ne_ok_local {α : Type} (e : Error) (a : α) :
    Result.fail e ≠ Result.ok a := by
  intro hc
  rw [Result.fail_eq_vis] at hc
  have h1 := congrArg (fun r => r.approx 1) hc
  cases h1

theorem probe_stateless_handler_misses_duplicate_key (H : Bytes → Block) (h : SHA H) (p : Parts) :
    let p1 : Program Block := Program.digest p
    let p2 : Program Block := Program.seq (Program.digest p) (fun _ => Program.digest p)
    (∀ d : Handler, p1.run d = p2.run d) ∧
    Executes p1 [p] (.ok (H (keyBytes p))) ∧
    Executes p2 [p, p] (.ok (H (keyBytes p))) ∧
    ([p] : List Parts) ≠ [p, p] := by
  intro p1 p2
  have h1 : ∀ d : Handler, p1.run d = p2.run d := by
    intro d
    simp only [p1, p2, Program.run]
    rcases V2.Refine.outcome (d p) with hdiv | ⟨e, hfail⟩ | ⟨v, hok⟩
    · rw [hdiv]; exact (Aeneas.Std.bind_div _).symm
    · rw [hfail, bind_fail]
    · rw [hok, bind_ok]
  have hex : ∃ hd : solana_hash.Hash,
      solana_sha256_hasher.hashv p = Result.ok hd ∧
      solana_hash.Hash.to_bytes hd = Result.ok (H (keyBytes p)) := by
    have hp := h p
    rcases V2.Refine.outcome (solana_sha256_hasher.hashv p) with hdiv | ⟨e, hfail⟩ | ⟨hd, hok⟩
    · rw [hdiv, Aeneas.Std.bind_div] at hp
      exact absurd hp.symm ok_not_div
    · rw [hfail, bind_fail] at hp
      exact absurd hp (fail_ne_ok_local e _)
    · rw [hok, bind_ok] at hp
      exact ⟨hd, hok, hp⟩
  obtain ⟨hd, hcall, hread⟩ := hex
  have he1 : Executes p1 [p] (.ok (H (keyBytes p))) := Executes.digest hcall hread
  have he2 : Executes p2 [p, p] (.ok (H (keyBytes p))) :=
    Executes.seq he1 he1
  exact ⟨h1, he1, he2, by simp⟩

theorem probe_trailing_fault_order (s : SolanaDigest) (a : Keys) (draws iter : Usize)
    (buf : Array U8 33#usize) (old d : Block) (hi : iter.val < 8) :
    ∃ f : Bytes → Result Block,
      TranscriptF5.queries_loop0.body (dispatch (fun p => f (keyBytes p)))
        s a 21#usize draws buf old d iter = Result.fail .panic ∧
      f (suffix d 2) = Result.fail .assertionFailure ∧
      f (suffix d 1) = Result.fail .panic :=
  trailing_fault_order s a draws iter buf old d hi

/-! ### 10. Non-vacuity of `StatementMatch` (realistic non-zero inputs) and `LeafInjective` collision -/

private def mkDigestU32 (base : ℕ) (hb : base + 10 < V2.Sound.p) :
    Array aspis_core.field.M31 10#usize :=
  Array.make 10#usize
    (List.ofFn fun k : Fin 10 =>
      UScalar.ofNatCore (base + k.val) (by unfold V2.Sound.p at hb; change base + k.val < 2 ^ 32; omega))
    (by simp)

private def mkDigestM (base : ℕ) : Payment.Digest :=
  fun k : Fin 10 => ((base + k.val : ℕ) : M)

private theorem mkDigest_match (base : ℕ) (hb : base + 10 < V2.Sound.p) :
    DigestM31Match (mkDigestU32 base hb) (mkDigestM base) := by
  intro k
  refine ⟨UScalar.ofNatCore (base + k.val) (by unfold V2.Sound.p at hb; change base + k.val < 2 ^ 32; omega), ?_, ?_, ?_⟩
  · rw [mkDigestU32, Array.make_val, List.getElem?_ofFn, dite_eq_left k.isLt]
  · change base + k.val < V2.Sound.p; omega
  · simp [absM31, mkDigestM]

private def mkFrontierU32 (base : ℕ) (hb : base + 320 < V2.Sound.p) :
    Array (Array aspis_core.field.M31 10#usize) 20#usize :=
  Array.make 20#usize
    (List.ofFn fun j : Fin 20 => mkDigestU32 (base + 16 * j.val) (by omega))
    (by simp)

private def mkFrontierM (base : ℕ) : ℕ → Payment.Digest :=
  fun j => mkDigestM (base + 16 * j)

private def zero32 : Array U8 32#usize := Array.repeat 32#usize 0#u8

theorem probe_statementMatch_realistic_nonvacuity :
    (∃ (pub : PairForestTerminalStatement24) (s : Payment.Statement),
      s.transfer = true ∧ s.asset ≠ 0 ∧ s.fee = 37 ∧ s.appendIndex = 5 ∧ StatementMatch pub s) ∧
    (∃ (pub : PairForestTerminalStatement24) (s : Payment.Statement),
      s.transfer = false ∧ s.asset ≠ 0 ∧ s.fee = 37 ∧ s.amount = 1000 ∧ s.appendIndex = 5 ∧
      StatementMatch pub s) := by
  have hb10 : 10 + 10 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb30 : 30 + 10 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb50 : 50 + 10 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb70 : 70 + 10 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb100 : 100 + 10 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb200 : 200 + 10 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb1000 : 1000 + 320 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  have hb2000 : 2000 + 320 < V2.Sound.p := by unfold V2.Sound.p; norm_num
  let snap : PairLiveSnapshot24 := {
    pool := zero32, deployment_domain := zero32, sequence := 1#u64, next_pair_index := 5#u64,
    current_root := mkDigestU32 100 hb100, frontier := mkFrontierU32 1000 hb1000
  }
  let after : PairVerifiedAfterstate24 := {
    next_pair_index := 6#u64, next_root := mkDigestU32 200 hb200, next_frontier := mkFrontierU32 2000 hb2000
  }
  let tr : PairLatePublicStatement24 := {
    live_snapshot := snap, candidate_afterstate := after, output_lane := 0#u8, checkpoint_sequence := 1#u64
  }
  have hfront : ∀ j : Fin 20, ∃ a, snap.frontier.val[j.val]? = some a ∧
      DigestM31Match a (mkFrontierM 1000 j.val) := fun j =>
    ⟨mkDigestU32 (1000 + 16 * j.val) (by omega),
      by change (mkFrontierU32 1000 hb1000).val[j.val]? = _;
         rw [mkFrontierU32, Array.make_val, List.getElem?_ofFn, dite_eq_left j.isLt],
      mkDigest_match (1000 + 16 * j.val) (by omega)⟩
  have hafter : ∀ j : Fin 20, ∃ a, after.next_frontier.val[j.val]? = some a ∧
      DigestM31Match a (mkFrontierM 2000 j.val) := fun j =>
    ⟨mkDigestU32 (2000 + 16 * j.val) (by omega),
      by change (mkFrontierU32 2000 hb2000).val[j.val]? = _;
         rw [mkFrontierU32, Array.make_val, List.getElem?_ofFn, dite_eq_left j.isLt],
      mkDigest_match (2000 + 16 * j.val) (by omega)⟩
  have h7ne : (7 : M) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using h0)
    unfold V2.Sound.p at hdvd
    omega
  constructor
  · let pt : PrivateTransferPublic24 := {
      pool := zero32, deployment_domain := zero32, anchor_sequence := 1#u64,
      anchor_root := mkDigestU32 10 hb10, nullifier := mkDigestU32 30 hb30, asset_id := 7#u32,
      recipient_commitment := mkDigestU32 50 hb50, change_commitment := mkDigestU32 70 hb70,
      fee_amount := 37#u32, fee_payout_token_account := zero32, delivery_digest := zero32
    }
    let pub : PairForestTerminalStatement24 := { payment := .PrivateTransfer pt, transition := tr }
    let s : Payment.Statement := {
      transfer := true, asset := 7, fee := 37, amount := 0,
      anchor := mkDigestM 10, nullifier := mkDigestM 30,
      recipient := mkDigestM 50, change := mkDigestM 70,
      nextRoot := mkDigestM 200, appendIndex := 5,
      frontier := mkFrontierM 1000, after := mkFrontierM 2000
    }
    refine ⟨pub, s, rfl, h7ne, rfl, rfl, ?_⟩
    exact {
      payment_variant := ⟨rfl,
        by change (7#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, pt, s],
        by change (37#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, pt, s],
        mkDigest_match 10 hb10, mkDigest_match 30 hb30, mkDigest_match 50 hb50, mkDigest_match 70 hb70⟩
      append_index := rfl
      next_root := mkDigest_match 200 hb200
      frontier := hfront
      after := hafter
    }
  · let wd : WithdrawalPublic24 := {
      pool := zero32, deployment_domain := zero32, anchor_sequence := 1#u64,
      anchor_root := mkDigestU32 10 hb10, nullifier := mkDigestU32 30 hb30, asset_id := 7#u32,
      amount := 1000#u32, destination_token_account := zero32,
      change_commitment := mkDigestU32 70 hb70, fee_amount := 37#u32,
      fee_payout_token_account := zero32, delivery_digest := zero32
    }
    let pub : PairForestTerminalStatement24 := { payment := .Withdrawal wd, transition := tr }
    let s : Payment.Statement := {
      transfer := false, asset := 7, fee := 37, amount := 1000,
      anchor := mkDigestM 10, nullifier := mkDigestM 30,
      recipient := mkDigestM 0, change := mkDigestM 70,
      nextRoot := mkDigestM 200, appendIndex := 5,
      frontier := mkFrontierM 1000, after := mkFrontierM 2000
    }
    refine ⟨pub, s, rfl, h7ne, rfl, rfl, rfl, ?_⟩
    exact {
      payment_variant := ⟨rfl,
        by change (7#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, wd, s],
        by change (37#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, wd, s],
        by change (1000#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, wd, s],
        mkDigest_match 10 hb10, mkDigest_match 30 hb30, mkDigest_match 70 hb70⟩
      append_index := rfl
      next_root := mkDigest_match 200 hb200
      frontier := hfront
      after := hafter
    }

theorem probe_leafInjective_falsified_by_collision :
    let x₁ : Bytes := [0x10, 0x72] ++ List.replicate 192 0
    let x₂ : Bytes := [0x10, 0x72] ++ List.replicate 192 1
    let d : Digest := ⟨42, by unfold RO.radix; omega⟩
    let t : Exchange.Trace := [(x₁, d), (x₂, d)]
    x₁ ≠ x₂ ∧ Exchange.leaf x₁ ∧ Exchange.leaf x₂ ∧ ¬ LeafInjective t := by
  intro x₁ x₂ d t
  have hne : x₁ ≠ x₂ := by
    intro h
    have h2 := congrArg (fun l : Bytes => l[2]?) h
    simp [x₁, x₂] at h2
  have hl1 : Exchange.leaf x₁ := by
    unfold Exchange.leaf
    exact Or.inr ⟨by simp [x₁], Or.inr (by simp [x₁])⟩
  have hl2 : Exchange.leaf x₂ := by
    unfold Exchange.leaf
    exact Or.inr ⟨by simp [x₂], Or.inr (by simp [x₂])⟩
  have hm1 : (x₁, d) ∈ t := by simp [t]
  have hm2 : (x₂, d) ∈ t := by simp [t]
  exact ⟨hne, hl1, hl2, fun hInj => hne (hInj hm1 hm2 hl1 hl2)⟩

#print axioms emitted_accepts_v2
#print axioms emitted_accepts_v2_signature_probe
#print axioms probe_queryBasisMatch_v2Geometry
#print axioms probe_circleBasisMatch_v2Geometry
#print axioms probe_layoutOpeningMatch_v2Layout
#print axioms probe_not_geometryLineMatch_v2Geometry
#print axioms probe_no_codes_satisfies_emitted_accepts_v2
#print axioms probe_geometry_hyps_only_sat_without_Codes
#print axioms probe_byteOracle_accepts_basisF_and_v2Packing
#print axioms probe_queryOrderAligned_fails_on_swap
#print axioms probe_queryOrderAligned_unique_among_21_factorial
#print axioms probe_21_factorial_value
#print axioms probe_real_spl_withdrawal_21_queries
#print axioms probe_explicit_dispatch_arbitrary_handler
#print axioms probe_stateless_handler_misses_duplicate_key
#print axioms probe_trailing_fault_order
#print axioms probe_statementMatch_realistic_nonvacuity
#print axioms probe_leafInjective_falsified_by_collision

end
end V2.Refine.Referee3
