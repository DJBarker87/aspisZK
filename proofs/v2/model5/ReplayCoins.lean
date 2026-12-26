import model5.ReplayParse

/-!
# Frozen PIN-3 Withdrawal Online Coin Reads (`V2Model.Model5.Replay`)

Proves `withdrawalSuccess : ∀ i : Test, (Run.Online.readCoins ...).isSome`, exact computable
`F5`/`G10` coin values for all 15 `Test` stages of `Run.Online.attempt`, and the exact
query-order permutation `withdrawalPerm : Fin 21 ≃ Fin 21` satisfying
`Withdrawal.order (withdrawalPerm j) = index v2Geometry Record.excluded r.w j`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Replay

open V2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Cost V2.Cost2 V2.Refine.Fwd8 V2Model V2Model.Withdrawal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

attribute [local irreducible] Withdrawal.view

/-! ### 1. Computable `F5` / `G10` coin values from `allOuts` -/

def coinF5 (s : ℕ) : F5 :=
  f5OfBaseP ((allOuts.getD s 0) % p ^ 5)

def coinG10 (s0 s1 : ℕ) : G10 :=
  ⟨coinF5 s0, coinF5 s1⟩

theorem reduce_out_eq (s : ℕ) (hs : s < 190) :
    RO.reduce v2EquivF_comp
      (digest (Withdrawal.packed 32 (allOuts[s]'(by rw [allOuts_len]; omega))).data 0) =
      (coinF5 s).toF := by
  rw [← sampleF5M_toF]
  unfold sampleF5M coinF5
  dsimp only [CostM.bind_val, CostM.mk_pure_val, CostM.tickRead, CostM.tickCmp, CostM.tickMul, CostM.tickAdd]
  rw [digest_packed_val _ (allOuts_lt ⟨s, by omega⟩)]
  have hio : s < allOuts.length := by rw [allOuts_len]; omega
  have hg : allOuts.getD s 0 = allOuts[s]'hio := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hio, Option.getD_some]
  rw [hg]

theorem not_mem_excluded_of_c1_ne_zero (x : F5) (h : x.c1 ≠ 0) : x.toF ∉ Record.excluded := by
  intro hm
  rw [Record.excluded, Finset.mem_image] at hm
  obtain ⟨m, _, heq⟩ := hm
  have h1 : (F5.ofM m).toF = x.toF := by
    change algebraMap M F m = x.toF at heq
    have hof : (F5.ofM m).toF = algebraMap M F m := by
      unfold F5.toF F5.ofM
      simp
    exact hof.trans heq
  have h2 := congrArg F5.c1 (f5EquivF.injective h1)
  exact h h2.symm

/-! ### 2. Exact `script` positions and `probe` lookups for all 15 `Test` stages -/

def findSlotPos (i : Test) (k : ℕ) : Option ℕ :=
  (findSlotNat i k producerTable.reverse).map Prod.fst

private theorem probe_stage_eq {i : Test} {k pos s ci cj : ℕ}
    (hk : k < arity i) (hpos : pos < 1287) (hs : s < 190)
    (hci : ci < (v2 v2EquivF_comp i).count) (hcj : cj < Exchange.width i)
    (hslot : findSlotPos i k = some pos)
    (hroute : routeNat s = some (pos, i, ci, cj)) :
    Run.probe v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded i k).pos i ⟨ci, hci⟩ ⟨cj, hcj⟩ =
      some (digest (Withdrawal.packed 32 (allOuts[s]'(by rw [allOuts_len]; omega))).data 0) := by
  unfold findSlotPos at hslot
  cases hfs : findSlotNat i k producerTable.reverse with
  | none => rw [hfs] at hslot; contradiction
  | some pr =>
    rw [hfs] at hslot
    have hpeq : pr.1 = pos := Option.some.inj hslot
    have hp : (Run.script withdrawalRecorded i k).pos = ⟨pos, hpos⟩ := by
      apply Fin.ext
      rw [(script_pos_root_of_findSlotNat i k hk pr.1 pr.2 hfs).1, hpeq]
    rw [hp]
    exact probe_at_squeeze v2EquivF_comp hs hpos hci hcj hroute

-- Batch check tables for multi-element stages
private theorem copy_routes_ok :
    ([2, 5, 8, 11] : List ℕ).zipIdx.all (fun p =>
      decide (routeNat p.1 = some (0, .copy, p.2, 0))) = true := by decide +kernel

private theorem equality_routes_ok :
    ([17, 20, 23, 26, 29, 32, 35, 38, 41, 44] : List ℕ).zipIdx.all (fun p =>
      decide (routeNat p.1 = some (16, .equality, p.2, 0))) = true := by decide +kernel

private theorem masked_routes_ok :
    (List.range 10).all (fun j =>
      decide (findSlotPos .masked j = some (52 + 3 * j)) &&
      decide (routeNat (53 + 3 * j) = some (52 + 3 * j, .masked, j, 0))) = true := by decide +kernel

private theorem affineBatch_routes_ok :
    (List.range 58).all (fun k =>
      decide (routeNat (89 + k) = some (88, .affineBatch, k, 0))) = true := by decide +kernel

private theorem finalRounds_routes_ok :
    (List.range 6).all (fun j =>
      decide (findSlotPos .finalRounds j = some (172 + 3 * j)) &&
      decide (routeNat (173 + 3 * j) = some (172 + 3 * j, .finalRounds, j, 0))) = true := by decide +kernel

private theorem ood_c1_ne_zero :
    (coinF5 83).c1 ≠ 0 ∧ (coinF5 84).c1 ≠ 0 ∧ (coinF5 85).c1 ≠ 0 := by decide +kernel

/-! ### 3. `readStream` witnesses for every non-round stage -/

def copySq (k : Fin 4) : ℕ := [2, 5, 8, 11].getD k.val 0
def eqSq (k : Fin 10) : ℕ := 17 + 3 * k.val
def oodSq (k : Fin 3) : ℕ := 83 + k.val

def oodOut (k : Fin 3) : Outside Record.excluded :=
  ⟨(coinF5 (oodSq k)).toF, by
    fin_cases k
    · exact not_mem_excluded_of_c1_ne_zero _ ood_c1_ne_zero.1
    · exact not_mem_excluded_of_c1_ne_zero _ ood_c1_ne_zero.2.1
    · exact not_mem_excluded_of_c1_ne_zero _ ood_c1_ne_zero.2.2⟩

theorem readStream_copy :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .copy 0).pos .copy
      (fun k : Fin 4 => (coinF5 (copySq k)).toF) := by
  intro k
  have hk_lt : k.val < 4 := k.isLt
  have hr : routeNat (copySq k) = some (0, .copy, k.val, 0) := by
    fin_cases k <;> decide +kernel
  have hs_lt : copySq k < 190 := by fin_cases k <;> decide
  refine ⟨_, probe_stage_eq (i := .copy) (k := 0) (pos := 0) (s := copySq k) (ci := k.val) (cj := 0)
    (by decide) (by decide) hs_lt k.isLt (by decide) (by decide +kernel) hr,
    reduce_out_eq (copySq k) hs_lt⟩

theorem readStream_theta :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .theta 0).pos .theta
      (fun _ : Fin 1 => (coinF5 14).toF) := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
  subst hk0
  exact ⟨_, probe_stage_eq (i := .theta) (k := 0) (pos := 13) (s := 14) (ci := 0) (cj := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), reduce_out_eq 14 (by decide)⟩

theorem readStream_equality :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .equality 0).pos .equality
      (fun k : Fin 10 => (coinF5 (eqSq k)).toF) := by
  intro k
  have hr : routeNat (eqSq k) = some (16, .equality, k.val, 0) := by
    have h := List.all_eq_true.mp equality_routes_ok
    have hlen : ([17, 20, 23, 26, 29, 32, 35, 38, 41, 44] : List ℕ).zipIdx.length = 10 := rfl
    have hmem := List.getElem_mem (show k.val < _ by rw [hlen]; exact k.isLt)
    have hval := of_decide_eq_true (h _ hmem)
    have heq : ([17, 20, 23, 26, 29, 32, 35, 38, 41, 44] : List ℕ).zipIdx[k.val]'(by rw [hlen]; exact k.isLt) =
        (eqSq k, k.val) := by
      fin_cases k <;> rfl
    rw [heq] at hval
    exact hval
  have hs_lt : eqSq k < 190 := by unfold eqSq; have := k.isLt; change k.val < 10 at this; omega
  exact ⟨_, probe_stage_eq (by decide) (by decide) hs_lt k.isLt (by decide) (by decide +kernel) hr,
    reduce_out_eq (eqSq k) hs_lt⟩

theorem readStream_mu :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .mu 0).pos .mu
      (fun _ : Fin 1 => (coinF5 47).toF) := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
  subst hk0
  exact ⟨_, probe_stage_eq (i := .mu) (k := 0) (pos := 46) (s := 47) (ci := 0) (cj := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), reduce_out_eq 47 (by decide)⟩

theorem readStream_eta :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .eta 0).pos .eta
      (fun _ : Fin 1 => (coinF5 50).toF) := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
  subst hk0
  exact ⟨_, probe_stage_eq (i := .eta) (k := 0) (pos := 49) (s := 50) (ci := 0) (cj := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), reduce_out_eq 50 (by decide)⟩

private theorem outside16_of_head {X Y : Type} {s : Finset Y} {g : X → Y}
    (f : Fin (Exchange.width .ood) → Option X) (u : X) (y : Outside s)
    (h0 : f ⟨0, by decide⟩ = some u) (hg : g u = y.val) :
    Partial.outside s g 16 f = some y := by
  have hne : g u ∉ s := hg ▸ y.property
  change (do let v ← f ⟨0, by decide⟩; if h : g v ∈ s then Partial.outside s g 15 (Fin.tail f) else some ⟨g v, h⟩) = _
  rw [h0]
  simp only [Option.bind_eq_bind, Option.bind_some, dite_eq_right hne]
  congr 1; exact Subtype.ext hg

theorem readStream_ood :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .ood 0).pos .ood
      oodOut := by
  intro k
  have hr : routeNat (oodSq k) = some (82, .ood, k.val, 0) := by
    fin_cases k <;> decide +kernel
  have hs_lt : oodSq k < 190 := by unfold oodSq; have := k.isLt; change k.val < 3 at this; omega
  have hp := probe_stage_eq (i := .ood) (k := 0) (pos := 82) (s := oodSq k) (ci := k.val) (cj := 0)
    (by decide) (by decide) hs_lt k.isLt (by decide) (by decide +kernel) hr
  have hk_eq : (⟨k.val, k.isLt⟩ : Fin (v2 v2EquivF_comp .ood).count) = k := Fin.ext rfl
  rw [hk_eq] at hp
  exact outside16_of_head (s := Record.excluded) (g := RO.reduce v2EquivF_comp)
    (Run.probe v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .ood 0).pos .ood k)
    _ (oodOut k) hp (reduce_out_eq (oodSq k) hs_lt)

theorem readStream_affineBatch :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .affineBatch 0).pos .affineBatch
      (fun k : Fin 58 => (coinF5 (89 + k.val)).toF) := by
  intro k
  have hk_lt : k.val < 58 := k.isLt
  have hr : routeNat (89 + k.val) = some (88, .affineBatch, k.val, 0) :=
    of_decide_eq_true (List.all_eq_true.mp affineBatch_routes_ok k.val (List.mem_range.mpr hk_lt))
  have hs_lt : 89 + k.val < 190 := by omega
  exact ⟨_, probe_stage_eq (by decide) (by decide) hs_lt k.isLt (by decide) (by decide +kernel) hr,
    reduce_out_eq (89 + k.val) hs_lt⟩

theorem readStream_kappa :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .kappa 0).pos .kappa
      (fun _ : Fin 1 => (coinF5 149).toF) := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
  subst hk0
  exact ⟨_, probe_stage_eq (i := .kappa) (k := 0) (pos := 148) (s := 149) (ci := 0) (cj := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), reduce_out_eq 149 (by decide)⟩

theorem readStream_fold0 :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .fold₀ 0).pos .fold₀
      (fun k : Fin 2 => (coinF5 (152 + k.val)).toF) := by
  intro k
  have hk_lt : k.val < 2 := k.isLt
  have hr : routeNat (152 + k.val) = some (151, .fold₀, k.val, 0) := by fin_cases k <;> decide +kernel
  have hs_lt : 152 + k.val < 190 := by omega
  exact ⟨_, probe_stage_eq (by decide) (by decide) hs_lt k.isLt (by decide) (by decide +kernel) hr,
    reduce_out_eq (152 + k.val) hs_lt⟩

theorem readStream_fold1 :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .fold₁ 0).pos .fold₁
      (fun k : Fin 2 => (coinF5 (156 + k.val)).toF) := by
  intro k
  have hk_lt : k.val < 2 := k.isLt
  have hr : routeNat (156 + k.val) = some (155, .fold₁, k.val, 0) := by fin_cases k <;> decide +kernel
  have hs_lt : 156 + k.val < 190 := by omega
  exact ⟨_, probe_stage_eq (by decide) (by decide) hs_lt k.isLt (by decide) (by decide +kernel) hr,
    reduce_out_eq (156 + k.val) hs_lt⟩

theorem readStream_queries :
    ∃ q : Sample,
      Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .queries 0).pos .queries
        (fun _ : Fin 1 => q) ∧
      Function.Injective Withdrawal.order ∧
      (∀ i : Fin 21, Withdrawal.order i ∈ q.val) ∧
      (∀ u ∈ q.val, ∃ i : Fin 21, Withdrawal.order i = u) := by
  obtain ⟨q, hscan, hinj, hmem, hsurj⟩ := traceScanTuple_spec withdrawalScanTuple
  exact ⟨q, hscan, hinj, hmem, hsurj⟩

theorem readStream_residual :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .residual 0).pos .residual
      (fun _ : Fin 1 => (coinF5 167).toF) := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
  subst hk0
  exact ⟨_, probe_stage_eq (i := .residual) (k := 0) (pos := 166) (s := 167) (ci := 0) (cj := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), reduce_out_eq 167 (by decide)⟩

theorem readStream_finalBatch :
    Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .finalBatch 0).pos .finalBatch
      (fun _ : Fin 1 => (coinF5 170).toF) := by
  intro k
  have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
  subst hk0
  exact ⟨_, probe_stage_eq (i := .finalBatch) (k := 0) (pos := 169) (s := 170) (ci := 0) (cj := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel), reduce_out_eq 170 (by decide)⟩

theorem probe_masked_eq (j : Fin 10) :
    Run.probe v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .masked j.val).pos .masked j (0 : Fin 1) =
      some (digest (Withdrawal.packed 32 (allOuts[53 + 3 * j.val]'(by rw [allOuts_len]; omega))).data 0) := by
  have hall := List.all_eq_true.mp masked_routes_ok j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact probe_stage_eq (i := .masked) (k := j.val) (pos := 52 + 3 * j.val) (s := 53 + 3 * j.val)
    (ci := j.val) (cj := 0) j.isLt (by omega) (by omega) j.isLt (by decide) hall.1 hall.2

theorem probe_finalRounds_eq (j : Fin 6) :
    Run.probe v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded .finalRounds j.val).pos .finalRounds j (0 : Fin 1) =
      some (digest (Withdrawal.packed 32 (allOuts[173 + 3 * j.val]'(by rw [allOuts_len]; omega))).data 0) := by
  have hall := List.all_eq_true.mp finalRounds_routes_ok j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact probe_stage_eq (i := .finalRounds) (k := j.val) (pos := 172 + 3 * j.val) (s := 173 + 3 * j.val)
    (ci := j.val) (cj := 0) j.isLt (by omega) (by omega) j.isLt (by decide) hall.1 hall.2

/-! ### 4. `withdrawalSuccess` and exact coin values on `Run.Online.attempt` -/

theorem withdrawalSuccess :
    ∀ i : Test, (Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded i).isSome := by
  intro i
  cases i
  case masked =>
    unfold Run.Online.readCoins Run.Online.collect
    have hall : ∀ j : Fin 10, (Run.probe v2EquivF_comp Withdrawal.view.1
        (Run.script withdrawalRecorded .masked j.val).pos .masked j (0 : Fin 1)).isSome := by
      intro j; exact congrArg Option.isSome (probe_masked_eq j)
    rw [dif_pos hall]; rfl
  case finalRounds =>
    unfold Run.Online.readCoins Run.Online.collect
    have hall : ∀ j : Fin 6, (Run.probe v2EquivF_comp Withdrawal.view.1
        (Run.script withdrawalRecorded .finalRounds j.val).pos .finalRounds j (0 : Fin 1)).isSome := by
      intro j; exact congrArg Option.isSome (probe_finalRounds_eq j)
    rw [dif_pos hall]; rfl
  case copy =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .copy).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_copy⟩]; rfl
  case theta =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .theta).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_theta⟩]; rfl
  case equality =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .equality).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_equality⟩]; rfl
  case mu =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .mu).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_mu⟩]; rfl
  case eta =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .eta).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_eta⟩]; rfl
  case ood =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .ood).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_ood⟩]; rfl
  case affineBatch =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .affineBatch).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_affineBatch⟩]; rfl
  case kappa =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .kappa).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_kappa⟩]; rfl
  case fold₀ =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .fold₀).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_fold0⟩]; rfl
  case fold₁ =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .fold₁).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_fold1⟩]; rfl
  case queries =>
    obtain ⟨q, hq, _⟩ := readStream_queries
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .queries).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, hq⟩]; rfl
  case residual =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .residual).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_residual⟩]; rfl
  case finalBatch =>
    change (Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded .finalBatch).isSome
    unfold Run.Online.issued; rw [dif_pos ⟨_, readStream_finalBatch⟩]; rfl

-- Uniqueness of `readStream` so `issued` picks our exact value!
private theorem readStream_unique {i : Test} {pos : Fin 1287}
    {v₁ v₂ : Fin (v2 v2EquivF_comp i).count → (v2 v2EquivF_comp i).Y}
    (h₁ : Run.readStream v2EquivF_comp Withdrawal.view.1 pos i v₁)
    (h₂ : Run.readStream v2EquivF_comp Withdrawal.view.1 pos i v₂) : v₁ = v₂ := by
  funext k
  cases i
  case ood =>
    exact Option.some.inj ((h₁ k).symm.trans (h₂ k))
  case queries =>
    have hk0 : k = ⟨0, by decide⟩ := by apply Fin.ext; change k.val = 0; have := k.isLt; change k.val < 1 at this; omega
    subst hk0
    exact Subtype.ext (Option.some.inj (h₁.symm.trans h₂))
  all_goals
    obtain ⟨y₁, hy₁, hr₁⟩ := h₁ k
    obtain ⟨y₂, hy₂, hr₂⟩ := h₂ k
    rw [← hr₁, ← hr₂, Option.some.inj (hy₁.symm.trans hy₂)]

theorem attempt_w_of_readStream (lv : Leaves Bytes) {i : Test} (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
    {v : Fin (v2 v2EquivF_comp i).count → (v2 v2EquivF_comp i).Y}
    (hr : Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded i 0).pos i v) :
    (Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
      withdrawalRecorded withdrawalSuccess lv).w i = v2Packing_comp i v := by
  have heq : Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded i =
      some (v2Packing_comp i v) := by
    have hi : Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded i =
        Run.Online.issued v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1 withdrawalRecorded i := by
      cases i <;> first | rfl | contradiction
    rw [hi]
    unfold Run.Online.issued
    have hex : ∃ v', Run.readStream v2EquivF_comp Withdrawal.view.1 (Run.script withdrawalRecorded i 0).pos i v' := ⟨v, hr⟩
    rw [dif_pos hex]
    congr 2
    exact readStream_unique hex.choose_spec hr
  change (Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
    withdrawalRecorded i).get (withdrawalSuccess i) = _
  simp only [heq, Option.get_some]

section CoinValues
def att (lv : Leaves Bytes) : Attempt v2Geometry 1287 :=
  Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
    Withdrawal.view.1 withdrawalRecorded withdrawalSuccess lv

variable (lv : Leaves Bytes)

theorem w_copy : (att lv).w .copy = (((coinF5 2).toF, (coinF5 5).toF), ((coinF5 8).toF, (coinF5 11).toF)) := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_copy]; rfl

theorem w_theta : (att lv).w .theta = (coinF5 14).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_theta]; rfl

theorem w_equality (k : Fin 10) : ((att lv).w .equality : Fin 10 → F) k = (coinF5 (17 + 3 * k.val)).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_equality]; rfl

theorem w_mu : (att lv).w .mu = (coinF5 47).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_mu]; rfl

theorem w_eta : (att lv).w .eta = (coinF5 50).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_eta]; rfl

theorem w_masked (j : Fin 10) : ((att lv).w .masked : Fin 10 → F) j = (coinF5 (53 + 3 * j.val)).toF := by
  change ((Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
    withdrawalRecorded .masked).get (withdrawalSuccess .masked)) j = _
  have hall : ∀ k : Fin 10, (Run.probe v2EquivF_comp Withdrawal.view.1
      (Run.script withdrawalRecorded .masked k.val).pos .masked k (0 : Fin 1)).isSome := by
    intro k; exact congrArg Option.isSome (probe_masked_eq k)
  have hcol : Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
      withdrawalRecorded .masked =
      some (fun k : Fin 10 => RO.reduce v2EquivF_comp
        ((Run.probe v2EquivF_comp Withdrawal.view.1
          (Run.script withdrawalRecorded .masked k.val).pos .masked k (0 : Fin 1)).get (hall k))) := by
    unfold Run.Online.readCoins Run.Online.collect
    rw [dif_pos hall]
  have hgetVal : (Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
      withdrawalRecorded .masked).get (withdrawalSuccess .masked) =
      fun k : Fin 10 => RO.reduce v2EquivF_comp
        ((Run.probe v2EquivF_comp Withdrawal.view.1
          (Run.script withdrawalRecorded .masked k.val).pos .masked k (0 : Fin 1)).get (hall k)) := by
    apply Option.some.inj
    rw [Option.some_get, hcol]; rfl
  rw [hgetVal]
  dsimp only
  have hp := probe_masked_eq j
  have hget : (Run.probe v2EquivF_comp Withdrawal.view.1
      (Run.script withdrawalRecorded .masked j.val).pos .masked j (0 : Fin 1)).get (hall j) =
      digest (Withdrawal.packed 32 (allOuts[53 + 3 * j.val]'(by rw [allOuts_len]; omega))).data 0 := by
    apply Option.some.inj
    rw [Option.some_get]; exact hp
  rw [hget]
  exact reduce_out_eq (53 + 3 * j.val) (by omega)

theorem w_ood : (att lv).w .ood = (oodOut 0, oodOut 1, oodOut 2) := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_ood]; rfl

theorem w_affineBatch (j : Fin 29) :
    ((att lv).w .affineBatch : Fin 29 → G) j = (coinG10 (89 + 2 * j.val) (89 + 2 * j.val + 1)).toG := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_affineBatch]
  change g10EquivPair (fun b : Fin 2 => (coinF5 (89 + (2 * j.val + b.val))).toF) = _
  unfold g10EquivPair coinG10
  simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero, F5.fromF_toF, Nat.add_assoc]

theorem w_kappa : (att lv).w .kappa = (coinF5 149).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_kappa]; rfl

theorem w_fold0 : (att lv).w .fold₀ = (coinG10 152 153).toG := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_fold0]
  change g10EquivPair (fun k : Fin 2 => (coinF5 (152 + k.val)).toF) = _
  unfold g10EquivPair coinG10
  simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero, F5.fromF_toF]

theorem w_fold1 : (att lv).w .fold₁ = (coinG10 156 157).toG := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_fold1]
  change g10EquivPair (fun k : Fin 2 => (coinF5 (156 + k.val)).toF) = _
  unfold g10EquivPair coinG10
  simp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero, F5.fromF_toF]

theorem w_residual : (att lv).w .residual = (coinF5 167).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_residual]; rfl

theorem w_finalBatch : (att lv).w .finalBatch = (coinF5 170).toF := by
  unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) readStream_finalBatch]; rfl

theorem w_finalRounds (j : Fin 6) : ((att lv).w .finalRounds : Fin 6 → F) j = (coinF5 (173 + 3 * j.val)).toF := by
  change ((Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
    withdrawalRecorded .finalRounds).get (withdrawalSuccess .finalRounds)) j = _
  have hall : ∀ k : Fin 6, (Run.probe v2EquivF_comp Withdrawal.view.1
      (Run.script withdrawalRecorded .finalRounds k.val).pos .finalRounds k (0 : Fin 1)).isSome := by
    intro k; exact congrArg Option.isSome (probe_finalRounds_eq k)
  have hcol : Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
      withdrawalRecorded .finalRounds =
      some (fun k : Fin 6 => RO.reduce v2EquivF_comp
        ((Run.probe v2EquivF_comp Withdrawal.view.1
          (Run.script withdrawalRecorded .finalRounds k.val).pos .finalRounds k (0 : Fin 1)).get (hall k))) := by
    unfold Run.Online.readCoins Run.Online.collect
    rw [dif_pos hall]
  have hgetVal : (Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp Withdrawal.view.1
      withdrawalRecorded .finalRounds).get (withdrawalSuccess .finalRounds) =
      fun k : Fin 6 => RO.reduce v2EquivF_comp
        ((Run.probe v2EquivF_comp Withdrawal.view.1
          (Run.script withdrawalRecorded .finalRounds k.val).pos .finalRounds k (0 : Fin 1)).get (hall k)) := by
    apply Option.some.inj
    rw [Option.some_get, hcol]; rfl
  rw [hgetVal]
  dsimp only
  have hp := probe_finalRounds_eq j
  have hget : (Run.probe v2EquivF_comp Withdrawal.view.1
      (Run.script withdrawalRecorded .finalRounds j.val).pos .finalRounds j (0 : Fin 1)).get (hall j) =
      digest (Withdrawal.packed 32 (allOuts[173 + 3 * j.val]'(by rw [allOuts_len]; omega))).data 0 := by
    apply Option.some.inj
    rw [Option.some_get]; exact hp
  rw [hget]
  exact reduce_out_eq (173 + 3 * j.val) (by omega)

def QueriesSpec (q : Sample) : Prop :=
  Function.Injective Withdrawal.order ∧
  (∀ i : Fin 21, Withdrawal.order i ∈ q.val) ∧
  (∀ u ∈ q.val, ∃ i : Fin 21, Withdrawal.order i = u)

theorem w_queries_eq : QueriesSpec ((att lv).w .queries) := by
  obtain ⟨q, hq, hinj, hmem, hsurj⟩ := readStream_queries
  have hwq : ((att lv).w .queries : Sample) = q := by
    unfold att; rw [attempt_w_of_readStream lv (by decide) (by decide) hq]; rfl
  change QueriesSpec ((att lv).w .queries : Sample)
  rw [hwq]
  exact ⟨hinj, hmem, hsurj⟩

/-- Exact permutation `Fin 21 ≃ Fin 21` linking `IOP.index` to `Withdrawal.order`. -/
private def permOfCoins {D : Geometry M F G} {m : Finset F} [Nonempty (Outside m)]
    (w : Coins D m) (h : QueriesSpec (w .queries)) : Fin 21 ≃ Fin 21 :=
  let q : Sample := w .queries
  let eOrd : Fin 21 ≃ q.val :=
    Equiv.ofBijective (fun i => ⟨Withdrawal.order i, h.2.1 i⟩)
      ⟨fun _ _ hab => h.1 (congrArg Subtype.val hab),
       fun ⟨u, hu⟩ => let ⟨i, hi⟩ := h.2.2 u hu; ⟨i, Subtype.ext hi⟩⟩
  (V2.Sound.IOP.order q).trans eOrd.symm

private theorem order_permOfCoins {D : Geometry M F G} {m : Finset F} [Nonempty (Outside m)]
    (w : Coins D m) (h : QueriesSpec (w .queries)) (j : Fin 21) :
    Withdrawal.order (permOfCoins w h j) = index D m w j := by
  unfold permOfCoins index
  dsimp only [Equiv.trans_apply]
  let q : Sample := w .queries
  let eOrd : Fin 21 ≃ q.val :=
    Equiv.ofBijective (fun i => ⟨Withdrawal.order i, h.2.1 i⟩)
      ⟨fun _ _ hab => h.1 (congrArg Subtype.val hab),
       fun ⟨u, hu⟩ => let ⟨i, hi⟩ := h.2.2 u hu; ⟨i, Subtype.ext hi⟩⟩
  exact congrArg Subtype.val (eOrd.apply_symm_apply (V2.Sound.IOP.order q j))

def withdrawalPerm : Fin 21 ≃ Fin 21 :=
  permOfCoins (att lv).w (w_queries_eq lv)

theorem order_withdrawalPerm (j : Fin 21) :
    Withdrawal.order (withdrawalPerm lv j) = index v2Geometry Record.excluded (att lv).w j :=
  order_permOfCoins (att lv).w (w_queries_eq lv) j

theorem rowIndex_withdrawalPerm (j : Fin 21) :
    Run.rowIndex v2Geometry (att lv) (withdrawalPerm lv) j = Withdrawal.order j := by
  unfold Run.rowIndex
  rw [← order_withdrawalPerm lv, Equiv.apply_symm_apply]

end CoinValues

#print axioms withdrawalSuccess
#print axioms w_affineBatch
#print axioms w_finalRounds
#print axioms rowIndex_withdrawalPerm
end V2Model.Model5.Replay
