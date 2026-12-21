import CoinDeterminism
import ProductEndpoint

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

theorem readFinal_at (H : Bytes → Block) (cert : Bytes) (n i : ℕ) (st : State) (v : G)
    (good : ∀ j < n, WellFormed (slice cert (80 * (i + j)) 80))
    (keys pre post : List Bytes)
    (order : keys = pre ++ (readFinal H cert n i st v).calls ++ post)
    (j : ℕ) (hj : j < n) :
    ∃ k, RequestAt keys (pre.length + 3 * j) k ∧
      (readFinal H cert n i st v).coins[j]? = some (ordinaryCoin H (H k)) := by
  induction n generalizing i st v pre j with
  | zero => omega
  | succ n ih =>
    have ok0 : WellFormed (slice cert (80 * i) 80) := by
      simpa using good 0 (by omega)
    let x := slice cert (80 * i) 80
    let k0 := roundKey st i x
    let d0 := H k0
    let st' := { st with state := H (suffix d0 2) }
    let v' := evaluate x v (ordinaryCoin H d0)
    let tail := readFinal H cert n (i + 1) st' v'
    have hcalls : (readFinal H cert (n + 1) i st v).calls =
        [k0, suffix d0 1, suffix d0 2] ++ tail.calls := by
      simp [readFinal, ok0, k0, d0, st', v', tail, x]
    have hcoins : (readFinal H cert (n + 1) i st v).coins =
        ordinaryCoin H d0 :: tail.coins := by
      simp [readFinal, ok0, k0, d0, st', v', tail, x]
    rw [hcalls, ← List.append_assoc] at order
    cases j with
    | zero =>
      refine ⟨k0, ?_, by rw [hcoins]; rfl⟩
      exact ⟨pre, suffix d0 1 :: suffix d0 2 :: (tail.calls ++ post),
        by rw [order]; simp, by omega⟩
    | succ j =>
      have good' : ∀ j' < n, WellFormed (slice cert (80 * (i + 1 + j')) 80) := by
        intro j' hj'
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using good (j' + 1) (by omega)
      obtain ⟨k, hreq, hcoin⟩ := ih (i + 1) st' v' good' (pre ++ [k0, suffix d0 1, suffix d0 2])
        order j (by omega)
      refine ⟨k, ?_, by rw [hcoins]; exact hcoin⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hreq
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hreq

theorem at_coin_get (qs : DrawArray) (j : Fin 6) {x : F}
    (h : (qs.val.map absF)[j.val]? = some x) : atCoin qs j = x := by
  have hj : j.val < qs.val.length := by rw [qs.property]; exact j.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at h
  unfold atCoin
  exact h

/-- Every absorbed digest of the recorded script matches the corresponding emitted block. -/
structure AbsorbedMatch (H : Bytes → Block) (ks : List Bytes)
    {l : List (Fin (pin3Ks ks).reverse.length)}
    (log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l)
    (b : Slice U8) (s : SolanaDigest) (r : Values) : Prop where
  ood : ∃ last tail d27 u v w a b' c,
    d27 = H (row27 last tail) ∧
    First H d27 0#u8 0 a u ∧ First H d27 1#u8 0 b' v ∧ First H d27 2#u8 0 c w ∧
    Different u v w ∧ r.p.z = triple u v w ∧
    absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 27 = value d27
  affine : ∃ d30, BatchPrefix H d30 r.g 30 ∧
    absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 30 = value d30
  kappa : ∃ d31, absF r.p.kappa = ordinaryCoin H d31 ∧
    absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 31 = value d31
  fold₀ : ∃ d32, absG r.u = pairedCoin (H (drawKey d32 0)) (H (drawKey d32 1)) ∧
    absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 32 = value d32
  fold₁ : ∃ d33, absG r.v = pairedCoin (H (drawKey d33 0)) (H (drawKey d33 1)) ∧
    absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 33 = value d33
  residual : ∃ d35, absF r.p.rho = ordinaryCoin H d35 ∧
    absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 35 = value d35
  final : ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
    FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
    ∀ v, LastRun H r s mid v →
      (∃ d49, absF v.coin = ordinaryCoin H d49 ∧
        absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 49 = value d49) ∧
      (∀ j : Fin 6, ∃ dj, atCoin v.qs j = ordinaryCoin H dj ∧
        absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) (50 + j.val) = value dj)

/-- All model coins in `Online.attempt` with `v2Packing` match the emitted verifier values. -/
structure SourceCoins (D : Geometry M F G) (H : Bytes → Block)
    (b : Slice U8) (s : SolanaDigest) (ks : List Bytes) (r : Values)
    {l : List (Fin (pin3Ks ks).reverse.length)}
    (log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes) : Prop where
  outside : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
            let pts := points D m a.w
            pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2
  affine : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
           ∀ j : Fin 29, ∃ z, r.g.val[j.val + 1]? = some z ∧ CanonG z ∧
             (a.w .affineBatch : Coeff G) j = absG z
  kappa : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
          a.w .kappa = absF r.p.kappa
  fold₀ : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
          (a.w .fold₀ : G) = absG r.u
  fold₁ : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
          (a.w .fold₁ : G) = absG r.v
  residual : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
             a.w .residual = absF r.p.rho
  finalBatch : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
    ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v, LastRun H r s mid v → a.w .finalBatch = absF v.coin
  finalRounds : let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
    ∀ pre mid, ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H →
      FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid →
      ∀ v, LastRun H r s mid v → ∀ j : Fin 6, (a.w .finalRounds : Fin 6 → F) j = atCoin v.qs j

theorem ood_coord_eq {D : Geometry M F G} {H : Bytes → Block} {ks : List Bytes}
    {x claims data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x claims stops data = some z)
    (valid : StopsValid basisF (Refine.history H ks) (script log) stops)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes)
    {d27 : Block} (hab27 : absorbed (Refine.history H ks) (script log) 27 = value d27)
    (k : Fin 3) (ku : U8) (hku : ku.val = k.val)
    {c : U8} {pt : QuinticCirclePoint} (fk : First H d27 ku 0 c pt) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
    ((v2Packing D .ood).symm (a.w .ood) k).val = parameter H d27 ku c.val := by
  let t := Refine.history H ks
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  have hk := exec.groups .ood (by decide) (by decide) k
  have hs := valid.retry k
  have hpr (j : Fin 16) (hle : j ≤ stops.outside k) :
      probe basisF t (script log .ood 0).pos .ood k j = retryWord t (value d27) k j := by
    rw [← hab27]
    exact retry_slots ord uniq ok k j hle
  obtain ⟨y, hy, _, hres⟩ := retry_result (e := basisF)
    (probe basisF t (script log .ood 0).pos .ood k) (stops.outside k)
    (fun j hle => by rw [hpr j hle, ← hab27]; exact hs j hle)
  have heq := Option.some.inj (hk.symm.trans hres)
  have hkey (j : Fin 16) :
      octets (value d27) ++ [1, k.val.toUInt8, j.val.toUInt8] = attemptKey d27 ku j.val := by
    unfold attemptKey byte
    rw [hku]
  have hmem (j : Fin 16) (hle : j ≤ stops.outside k) :
      ∃ d', probe basisF t (script log .ood 0).pos .ood k j = some d' ∧
        d' = value (H (attemptKey d27 ku j.val)) ∧
        (RO.reduce basisF d' ∈ m ↔ j < stops.outside k) := by
    obtain ⟨d', hd', hiff⟩ := hs j hle
    have hpr' : probe basisF t (script log .ood 0).pos .ood k j = some d' := by
      rw [hpr j hle, ← hab27]; exact hd'
    rw [hab27, retryWord, hkey j] at hd'
    exact ⟨d', hpr', history_lookup_eq hd', hiff⟩
  have hstop : (stops.outside k).val = c.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d', _, hval, hiff⟩ := hmem (stops.outside k) le_rfl
      have hnot : RO.reduce basisF d' ∉ m := mt hiff.mp (lt_irrefl _)
      rw [hval, reduce_basis] at hnot
      exact hnot (fk.2.2.1 (stops.outside k).val (Nat.zero_le _) hlt)
    · let cj : Fin 16 := ⟨c.val, fk.2.1⟩
      have hle : cj ≤ stops.outside k := le_of_lt hgt
      obtain ⟨d', _, hval, hiff⟩ := hmem cj hle
      have hin : RO.reduce basisF d' ∈ m := hiff.mpr hgt
      rw [hval, reduce_basis] at hin
      exact fk.2.2.2.1 hin
  obtain ⟨d', hd', hval, _⟩ := hmem (stops.outside k) le_rfl
  rw [hd', Option.some.injEq] at hy
  subst y
  have hval' := congrArg Subtype.val heq
  change ((v2Packing D .ood).symm (a.w .ood) k).val = RO.reduce basisF d' at hval'
  dsimp only
  rw [hval', hval, reduce_basis, hstop]
  rfl

theorem coins_outside {D : Geometry M F G} {H : Bytes → Block} {ks : List Bytes}
    {x claims data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x claims stops data = some z)
    (valid : StopsValid basisF (Refine.history H ks) (script log) stops)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes)
    {d27 : Block} {u v w : QuinticCirclePoint} {ca cb cc : U8}
    (fa : First H d27 0#u8 0 ca u) (fb : First H d27 1#u8 0 cb v) (fc : First H d27 2#u8 0 cc w)
    (diff : Different u v w)
    (hab27 : absorbed (Refine.history H ks) (script log) 27 = value d27) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
    let pts := points D m a.w
    pts.1 ≠ pts.2.1 ∧ pts.1 ≠ pts.2.2 ∧ pts.2.1 ≠ pts.2.2 := by
  let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
  have h0 := ood_coord_eq ord uniq ok valid success leaves hab27 (0 : Fin 3) 0#u8 rfl fa
  have h1 := ood_coord_eq ord uniq ok valid success leaves hab27 (1 : Fin 3) 1#u8 rfl fb
  have h2 := ood_coord_eq ord uniq ok valid success leaves hab27 (2 : Fin 3) 2#u8 rfl fc
  have hp : points D m a.w = (((v2Packing D .ood).symm (a.w .ood) (0 : Fin 3)).val,
      ((v2Packing D .ood).symm (a.w .ood) (1 : Fin 3)).val,
      ((v2Packing D .ood).symm (a.w .ood) (2 : Fin 3)).val) := by
    unfold points
    rcases a.w .ood with ⟨p1, p2, p3⟩
    rfl
  dsimp only
  rw [hp, h0, h1, h2]
  exact distinct_params fa.2.2.2.2 fb.2.2.2.2 fc.2.2.2.2 diff

theorem affine_apply_symm {D : Geometry M F G} (c : Coeff G) (j : Fin 29) :
    c j = algebraMap F G ((inRounds basisF D (v2Packing D) .affineBatch).symm c (⟨2 * j.val, by omega⟩ : Fin 58)) +
      AdjoinRoot.root (quadratic F) *
        algebraMap F G ((inRounds basisF D (v2Packing D) .affineBatch).symm c (⟨2 * j.val + 1, by omega⟩ : Fin 58)) := by
  have h : (v2Packing D .affineBatch) ((v2Packing D .affineBatch).symm c) = c :=
    Equiv.apply_symm_apply (v2Packing D .affineBatch) c
  calc c j = (v2Packing D .affineBatch) ((v2Packing D .affineBatch).symm c) j := by rw [h]
    _ = _ := v2Packing_affine D _ j

theorem coins_affine {D : Geometry M F G} {H : Bytes → Block} {ks : List Bytes}
    {x claims data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes)
    {g : BatchValues} {d30 : Block} (hpref : BatchPrefix H d30 g 30)
    (hab30 : absorbed (Refine.history H ks) (script log) 30 = value d30) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
    ∀ j : Fin 29, ∃ z, g.val[j.val + 1]? = some z ∧ CanonG z ∧
      (a.w .affineBatch : Coeff G) j = absG z := by
  let t := Refine.history H ks
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  have hstream := exec.groups .affineBatch (by decide) (by decide)
  dsimp only
  intro j
  obtain ⟨gv, hgv, cgv, vgv⟩ := hpref (j.val + 1) (by omega)
  refine ⟨gv, hgv, cgv, ?_⟩
  let k0 : Fin 58 := ⟨2 * j.val, by omega⟩
  let k1 : Fin 58 := ⟨2 * j.val + 1, by omega⟩
  obtain ⟨y0, hy0, r0⟩ := hstream k0
  obtain ⟨y1, hy1, r1⟩ := hstream k1
  have p0 := probe_affine_eq ord uniq ok k0 hab30
  have p1 := probe_affine_eq ord uniq ok k1 hab30
  have ey0 : y0 = value (H (affineKey d30 (k0.val / 2 + 1) (k0.val % 2).toUInt8)) :=
    Option.some.inj (hy0.symm.trans p0)
  have ey1 : y1 = value (H (affineKey d30 (k1.val / 2 + 1) (k1.val % 2).toUInt8)) :=
    Option.some.inj (hy1.symm.trans p1)
  rw [ey0] at r0
  rw [ey1] at r1
  have hf := affine_apply_symm (D := D) (a.w .affineBatch) j
  have hr0 : (inRounds basisF D (v2Packing D) .affineBatch).symm (a.w .affineBatch) k0 =
      reduce sampleBasis (value (H (affineKey d30 (k0.val / 2 + 1) (k0.val % 2).toUInt8))) :=
    r0.symm.trans (reduce_basis _)
  have hr1 : (inRounds basisF D (v2Packing D) .affineBatch).symm (a.w .affineBatch) k1 =
      reduce sampleBasis (value (H (affineKey d30 (k1.val / 2 + 1) (k1.val % 2).toUInt8))) :=
    r1.symm.trans (reduce_basis _)
  have e0 : k0.val / 2 + 1 = j.val + 1 := by dsimp [k0]; omega
  have m0 : (k0.val % 2).toUInt8 = 0 := by
    have : k0.val % 2 = 0 := by dsimp [k0]; omega
    rw [this]; rfl
  have e1 : k1.val / 2 + 1 = j.val + 1 := by dsimp [k1]; omega
  have m1 : (k1.val % 2).toUInt8 = 1 := by
    have : k1.val % 2 = 1 := by dsimp [k1]; omega
    rw [this]; rfl
  change (a.w .affineBatch : Coeff G) j = absG gv
  rw [hf, hr0, hr1, e0, m0, e1, m1, vgv, weight, ite_eq_right (by omega), pairedCoin]

theorem coins_single_group {D : Geometry M F G} {H : Bytes → Block} {ks : List Bytes}
    {x claims data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes)
    {d31 d35 : Block} {kap rho : Quintic}
    (hkap : absF kap = ordinaryCoin H d31) (hab31 : absorbed (Refine.history H ks) (script log) 31 = value d31)
    (hrho : absF rho = ordinaryCoin H d35) (hab35 : absorbed (Refine.history H ks) (script log) 35 = value d35) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
    a.w .kappa = absF kap ∧ a.w .residual = absF rho := by
  let t := Refine.history H ks
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  dsimp only
  constructor
  · obtain ⟨y, hy, ry⟩ := exec.groups .kappa (by decide) (by decide) (0 : Fin 1)
    have hs : Single .kappa := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_eq ord uniq ok (i := .kappa) hs (0 : Fin 1) (0 : Fin 1) rfl hab31
    have ey : y = value (H (suffix d31 1)) := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .kappa : F) = (inRounds basisF D (v2Packing D) .kappa).symm (a.w .kappa) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2Packing D .kappa) (a.w .kappa)).symm
    change (a.w .kappa : F) = absF kap
    rw [ha, ← ry, reduce_basis, hkap, ordinaryCoin]
  · obtain ⟨y, hy, ry⟩ := exec.groups .residual (by decide) (by decide) (0 : Fin 1)
    have hs : Single .residual := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_eq ord uniq ok (i := .residual) hs (0 : Fin 1) (0 : Fin 1) rfl hab35
    have ey : y = value (H (suffix d35 1)) := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .residual : F) = (inRounds basisF D (v2Packing D) .residual).symm (a.w .residual) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2Packing D .residual) (a.w .residual)).symm
    change (a.w .residual : F) = absF rho
    rw [ha, ← ry, reduce_basis, hrho, ordinaryCoin]

theorem coins_folds {D : Geometry M F G} {H : Bytes → Block} {ks : List Bytes}
    {x claims data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes)
    {d32 d33 : Block} {u v : Decic}
    (hu : absG u = pairedCoin (H (drawKey d32 0)) (H (drawKey d32 1)))
    (hab32 : absorbed (Refine.history H ks) (script log) 32 = value d32)
    (hv : absG v = pairedCoin (H (drawKey d33 0)) (H (drawKey d33 1)))
    (hab33 : absorbed (Refine.history H ks) (script log) 33 = value d33) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
    (a.w .fold₀ : G) = absG u ∧ (a.w .fold₁ : G) = absG v := by
  let t := Refine.history H ks
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  dsimp only
  constructor
  · have hstream := exec.groups .fold₀ (by decide) (by decide)
    obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
    obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
    have p0 := probe_fold_eq ord uniq ok (r := 32) (.inl rfl) (i := .fold₀) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab32
    have p1 := probe_fold_eq ord uniq ok (r := 32) (.inl rfl) (i := .fold₀) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab32
    have ey0 : y0 = value (H (drawKey d32 0)) := Option.some.inj (hy0.symm.trans p0)
    have ey1 : y1 = value (H (drawKey d32 1)) := Option.some.inj (hy1.symm.trans p1)
    subst ey0 ey1
    let f : Fin 2 → F := (inRounds basisF D (v2Packing D) .fold₀).symm (a.w .fold₀)
    have hf : (a.w .fold₀ : G) =
        algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) := by
      have h1 : (v2Packing D .fold₀) f = a.w .fold₀ :=
        Equiv.apply_symm_apply (v2Packing D .fold₀) (a.w .fold₀)
      exact h1.symm.trans (v2Packing_fold₀ D f)
    have hr0 : f 0 = reduce sampleBasis (value (H (drawKey d32 0))) :=
      r0.symm.trans (reduce_basis _)
    have hr1 : f 1 = reduce sampleBasis (value (H (drawKey d32 1))) :=
      r1.symm.trans (reduce_basis _)
    change (a.w .fold₀ : G) = absG u
    rw [hf, hr0, hr1, hu, pairedCoin]
  · have hstream := exec.groups .fold₁ (by decide) (by decide)
    obtain ⟨y0, hy0, r0⟩ := hstream (0 : Fin 2)
    obtain ⟨y1, hy1, r1⟩ := hstream (1 : Fin 2)
    have p0 := probe_fold_eq ord uniq ok (r := 33) (.inr rfl) (i := .fold₁) rfl (0 : Fin 2) (by decide) (0 : Fin 1) rfl hab33
    have p1 := probe_fold_eq ord uniq ok (r := 33) (.inr rfl) (i := .fold₁) rfl (1 : Fin 2) (by decide) (0 : Fin 1) rfl hab33
    have ey0 : y0 = value (H (drawKey d33 0)) := Option.some.inj (hy0.symm.trans p0)
    have ey1 : y1 = value (H (drawKey d33 1)) := Option.some.inj (hy1.symm.trans p1)
    subst ey0 ey1
    let f : Fin 2 → F := (inRounds basisF D (v2Packing D) .fold₁).symm (a.w .fold₁)
    have hf : (a.w .fold₁ : G) =
        algebraMap F G (f 0) + AdjoinRoot.root (quadratic F) * algebraMap F G (f 1) := by
      have h1 : (v2Packing D .fold₁) f = a.w .fold₁ :=
        Equiv.apply_symm_apply (v2Packing D .fold₁) (a.w .fold₁)
      exact h1.symm.trans (v2Packing_fold₁ D f)
    have hr0 : f 0 = reduce sampleBasis (value (H (drawKey d33 0))) :=
      r0.symm.trans (reduce_basis _)
    have hr1 : f 1 = reduce sampleBasis (value (H (drawKey d33 1))) :=
      r1.symm.trans (reduce_basis _)
    change (a.w .fold₁ : G) = absG v
    rw [hf, hr0, hr1, hv, pairedCoin]

theorem coins_final {D : Geometry M F G} {H : Bytes → Block} {ks : List Bytes}
    {x claims data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes)
    {coin : Quintic} {qs : DrawArray}
    (h49 : ∃ d49, absF coin = ordinaryCoin H d49 ∧
      absorbed (Refine.history H ks) (script log) 49 = value d49)
    (h50 : ∀ j : Fin 6, ∃ dj, atCoin qs j = ordinaryCoin H dj ∧
      absorbed (Refine.history H ks) (script log) (50 + j.val) = value dj) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves
    a.w .finalBatch = absF coin ∧ ∀ j : Fin 6, (a.w .finalRounds : Fin 6 → F) j = atCoin qs j := by
  let t := Refine.history H ks
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  dsimp only
  constructor
  · obtain ⟨d49, hcoin, hab49⟩ := h49
    obtain ⟨y, hy, ry⟩ := exec.groups .finalBatch (by decide) (by decide) (0 : Fin 1)
    have hs : Single .finalBatch := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_eq ord uniq ok (i := .finalBatch) hs (0 : Fin 1) (0 : Fin 1) rfl hab49
    have ey : y = value (H (suffix d49 1)) := Option.some.inj (hy.symm.trans p)
    subst ey
    have ha : (a.w .finalBatch : F) = (inRounds basisF D (v2Packing D) .finalBatch).symm (a.w .finalBatch) (0 : Fin 1) :=
      (Equiv.apply_symm_apply (v2Packing D .finalBatch) (a.w .finalBatch)).symm
    change (a.w .finalBatch : F) = absF coin
    rw [ha, ← ry, reduce_basis, hcoin, ordinaryCoin]
  · intro j
    obtain ⟨dj, hqj, habj⟩ := h50 j
    obtain ⟨y, hy, ry⟩ := exec.finalWords j
    have hs : Single .finalRounds := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have p := probe_ordinary_eq ord uniq ok (i := .finalRounds) hs j (0 : Fin 1) rfl habj
    have ey : y = value (H (suffix dj 1)) := Option.some.inj (hy.symm.trans p)
    subst ey
    rw [← ry, reduce_basis, hqj, ordinaryCoin]

theorem pin3H_ordinaryCoin (H : Bytes → Block) (d : Block) :
    ordinaryCoin (pin3H H) d = ordinaryCoin H d := by
  unfold ordinaryCoin
  have hlen : (suffix d 1).length = 33 := by simp [suffix, octets]
  rw [pin3H_of_len_ne (by omega) (by omega)]

theorem pin3H_drawKey (H : Bytes → Block) (d : Block) (j : UInt8) :
    pin3H H (drawKey d j) = H (drawKey d j) := by
  have hlen : (drawKey d j).length = 34 := by simp [drawKey, octets]
  exact pin3H_of_len_ne (by omega) (by omega)

theorem pin3H_first {H : Bytes → Block} {d : Block} {ku : U8} {start : ℕ} {c : U8}
    {pt : QuinticCirclePoint} (h : First H d ku start c pt) :
    First (pin3H H) d ku start c pt := by
  have hparam : ∀ j, parameter (pin3H H) d ku j = parameter H d ku j := fun j => by
    unfold parameter
    have hlen : (attemptKey d ku j).length = 35 := by simp [attemptKey, octets]
    rw [pin3H_of_len_ne (by omega) (by omega)]
  refine ⟨h.1, h.2.1, fun j h1 h2 => ?_, ?_, ?_⟩
  · rw [hparam]; exact h.2.2.1 j h1 h2
  · rw [hparam]; exact h.2.2.2.1
  · rw [hparam]; exact h.2.2.2.2

theorem pin3H_batchPrefix {H : Bytes → Block} {d : Block} {g : BatchValues} {n : ℕ}
    (h : BatchPrefix H d g n) : BatchPrefix (pin3H H) d g n := by
  intro i hi
  obtain ⟨z, hz, cz, vz⟩ := h i hi
  refine ⟨z, hz, cz, ?_⟩
  rw [vz]
  unfold weight
  split_ifs
  · rfl
  · have hlen0 : (affineKey d i 0).length = 35 := by simp [affineKey, octets]
    have hlen1 : (affineKey d i 1).length = 35 := by simp [affineKey, octets]
    rw [pin3H_of_len_ne (by omega) (by omega), pin3H_of_len_ne (by omega) (by omega)]

theorem coins_from_absorbed {D : Geometry M F G} {H : Bytes → Block}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {x data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log) x r.claims stops data = some z)
    (valid : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) (script log) stops)
    (ab : AbsorbedMatch H ks log b s r)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes) :
    SourceCoins D H b s ks r log success leaves := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, fa, fb, fc, diff, _, hab27⟩ := ab.ood
  obtain ⟨_, hpref, hab30⟩ := ab.affine
  obtain ⟨_, hkap, hab31⟩ := ab.kappa
  obtain ⟨_, hu, hab32⟩ := ab.fold₀
  obtain ⟨_, hv, hab33⟩ := ab.fold₁
  obtain ⟨_, hrho, hab35⟩ := ab.residual
  have hs := coins_single_group ord uniq ok success leaves
    (hkap.trans (pin3H_ordinaryCoin H _).symm) hab31
    (hrho.trans (pin3H_ordinaryCoin H _).symm) hab35
  have hf := coins_folds ord uniq ok success leaves
    (by rw [hu, pin3H_drawKey, pin3H_drawKey]) hab32
    (by rw [hv, pin3H_drawKey, pin3H_drawKey]) hab33
  exact ⟨coins_outside ord uniq ok valid success leaves
      (pin3H_first fa) (pin3H_first fb) (pin3H_first fc) diff hab27,
    coins_affine ord uniq ok success leaves (pin3H_batchPrefix hpref) hab30,
    hs.1, hf.1, hf.2, hs.2,
    fun pre mid order fin v lrun =>
      (coins_final ord uniq ok success leaves
        (by obtain ⟨d49, h1, h2⟩ := (ab.final pre mid order fin v lrun).1
            exact ⟨d49, h1.trans (pin3H_ordinaryCoin H _).symm, h2⟩)
        (fun j => by obtain ⟨dj, h1, h2⟩ := (ab.final pre mid order fin v lrun).2 j
                     exact ⟨dj, h1.trans (pin3H_ordinaryCoin H _).symm, h2⟩)).1,
    fun pre mid order fin v lrun =>
      (coins_final ord uniq ok success leaves
        (by obtain ⟨d49, h1, h2⟩ := (ab.final pre mid order fin v lrun).1
            exact ⟨d49, h1.trans (pin3H_ordinaryCoin H _).symm, h2⟩)
        (fun j => by obtain ⟨dj, h1, h2⟩ := (ab.final pre mid order fin v lrun).2 j
                     exact ⟨dj, h1.trans (pin3H_ordinaryCoin H _).symm, h2⟩)).2⟩

#print axioms readFinal_at
#print axioms at_coin_get
#print axioms ood_coord_eq
#print axioms coins_outside
#print axioms coins_affine
#print axioms coins_single_group
#print axioms coins_folds
#print axioms coins_final
#print axioms coins_from_absorbed
end
end V2.Refine.OnlineProof
