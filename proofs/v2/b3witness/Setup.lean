import front.Audit
import front.Depth
import b3model.Figures

noncomputable section
namespace V2Model.B3Witness
open V2Model.D1Route V2Model.D1Route.Concrete V2Model.D1Route.Campaign
open V2Model.FG V2Model.FG.Capacity V2Model.Redirect3 V2Model.D1Route.RunsMeter
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Funds.BoundedCollision V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.Sound.IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

/-! ## Structural bounds on `prefixWork` -/

/-- Number of `.output` derivation hops in a path. -/
def pathDepth {h : ℕ} : Redirect3.Path h → ℕ
  | .deposit _ _ => 0
  | .external _ => 0
  | .output p _ _ => pathDepth p + 1

theorem work_union_le {h : ℕ} (A B : Finset (Redirect3.Path h)) :
    Concrete.work (A ∪ B) ≤ Concrete.work A + Concrete.work B := by
  have hsum := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := weight)
  unfold Concrete.work
  omega

theorem work_nodes_le {h : ℕ} (p : Redirect3.Path h) :
    Concrete.work (nodes p) ≤ 1 + 3 * pathDepth p := by
  induction p with
  | deposit l i =>
    simp [nodes, Concrete.work, weight, pathDepth]
  | external s =>
    simp [nodes, Concrete.work, weight, pathDepth]
  | output p j b ih =>
    have hinsert : Concrete.work (insert (.output p j b) (nodes p)) ≤
        weight (.output p j b) + Concrete.work (nodes p) := by
      unfold Concrete.work
      by_cases hm : Redirect3.Path.output p j b ∈ nodes p
      · rw [Finset.insert_eq_of_mem hm]; omega
      · rw [Finset.sum_insert hm]
    have hstep : Concrete.work (nodes (.output p j b)) ≤ 3 + Concrete.work (nodes p) := hinsert
    simp only [pathDepth]
    omega

theorem work_forest_le_of_depth {h : ℕ} (ps : List (Redirect3.Path h)) (d : ℕ)
    (hd : ∀ p ∈ ps, pathDepth p ≤ d) :
    Concrete.work (forest ps) ≤ ps.length * (1 + 3 * d) := by
  induction ps with
  | nil => simp [forest, Concrete.work]
  | cons p ps ih =>
    have hf : forest (p :: ps) = nodes p ∪ forest ps := by simp [forest]
    rw [hf]
    have h1 : Concrete.work (nodes p) ≤ 1 + 3 * d := by
      have := work_nodes_le p
      have := hd p (List.mem_cons_self ..)
      omega
    have h2 : Concrete.work (forest ps) ≤ ps.length * (1 + 3 * d) :=
      ih (fun q hq => hd q (List.mem_cons_of_mem p hq))
    have hu := work_union_le (nodes p) (forest ps)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Derived prefix-work bound from target count `T`, menu size `L`, and maximum path depth `d`. -/
theorem prefixWork_le_of_depth {I V : Type} [Fintype I] {h n r k : ℕ}
    (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g)
    (z : Redirect3.Sample h n r) (T L d : ℕ)
    (ht : (frame g W p z).wanted.length ≤ T)
    (hm : Fintype.card I ≤ L)
    (hdW : ∀ q ∈ (frame g W p z).wanted, pathDepth q.path ≤ d)
    (hdM : ∀ i : I, pathDepth (g.spend z.1 i).path ≤ d) :
    prefixWork g W p z ≤ (T + L) * (1 + 3 * d) := by
  unfold prefixWork
  have hu := work_union_le (forest ((frame g W p z).wanted.map Note.path)) (forest (paths g z.1))
  have hw := work_forest_le_of_depth ((frame g W p z).wanted.map Note.path) d (by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact hdW b hb)
  have hmenu := work_forest_le_of_depth (paths g z.1) d (by
    intro q hq
    unfold paths at hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact hdM i)
  have hlenW : ((frame g W p z).wanted.map Note.path).length ≤ T := by
    rw [List.length_map]; exact ht
  have hlenM : (paths g z.1).length ≤ L := by
    unfold paths
    rw [List.length_map, Finset.length_toList]
    exact hm
  have h1 : ((frame g W p z).wanted.map Note.path).length * (1 + 3 * d) ≤ T * (1 + 3 * d) :=
    Nat.mul_le_mul_right _ hlenW
  have h2 : (paths g z.1).length * (1 + 3 * d) ≤ L * (1 + 3 * d) :=
    Nat.mul_le_mul_right _ hlenM
  rw [Nat.add_mul]
  omega

/-- Derived prefix-work bound from at most `D` deposit roots and `2 * S` spend-backed output edges. -/
theorem prefixWork_of_spends {I V : Type} [Fintype I] {h n r k : ℕ}
    (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g)
    (z : Redirect3.Sample h n r) (D S : ℕ)
    (hRoots : (roots (forest ((frame g W p z).wanted.map Note.path) ∪
      forest (paths g z.1))).card ≤ D)
    (hEdges : (edges (forest ((frame g W p z).wanted.map Note.path) ∪
      forest (paths g z.1))).card ≤ 2 * S) :
    prefixWork g W p z ≤ D + 6 * S := by
  rw [prefixWork, splitWork]
  omega

/-- At chain depth `5 * 2^20`, a single target path costs `1 + 15 * 2^20 > 14 * 2^20`,
refuting the hard-coded `14 * 2^20` prefix cap when chain depth is unrestricted. -/
theorem chainDepth_refutes_14N :
    Concrete.work (nodes (chain (5 * 2^20))) = 1 + 15 * 2^20 ∧
    14 * 2^20 < Concrete.work (nodes (chain (5 * 2^20))) := by
  have h := (chainNodes (5 * 2^20)).1
  exact ⟨h, by omega⟩

/-! ## Parameterized setup allowance and campaign theorem -/

local notation "N" => (2 ^ 20 : ℕ)
local notation "Offers" => (2 ^ 40 : ℕ)
local notation "Q" => (2 ^ 96 : ℕ)

/-- Explicit setup allowance in Poseidon2-24 permutations with menu size `L` and prefix work `P`. -/
def setupAllowance (h D L P : ℕ) : ℕ := h + 10 * L + 3 * D + P

/-- Auxiliary allowance with explicit `(L, P)` at the V2 campaign budget `(N, Offers, 8N, 3N)`. -/
def auxParam (L P : ℕ) : ℕ := ceiling N N Offers (8 * N) (3 * N) L P

/-- Upper envelope `10*L + P ≤ 2^45` covering depth `5*2^20`, spend-backed `8N + 6*(Offers + 3N)`,
and offer-scale menu `L = 2^40`. -/
def auxCap : ℕ := ceiling N N Offers (8 * N) (3 * N) 0 (2 ^ 45)

theorem auxParam_eq (L P : ℕ) :
    auxParam L P =
      2972 * N + setupAllowance N (8 * N) L P + 57 * Offers +
        2 * (3 * N + Offers) + 3 * (Offers + 3 * N) := by
  unfold auxParam ceiling setupAllowance
  omega

theorem auxParam_le_cap {L P : ℕ} (hLP : 10 * L + P ≤ 2 ^ 45) :
    auxParam L P ≤ auxCap := by
  unfold auxParam auxCap ceiling
  omega

private theorem cap_counts :
    Q + auxCap + 6 < 2 ^ 128 := by decide

private theorem key96_cap :
    keyCost (N + 5 * N) N Offers (Q + auxCap) 6 < (1 : ℝ) / 2 ^ 66 := by
  norm_num [keyCost, exclusions, auxCap, ceiling, V2.Sound.p]

private theorem curves96_cap :
    (crBound (Q + auxCap + 4) : ℝ) < (1 : ℝ) / 2 ^ 117 ∧
    (saltCRBound (Q + auxCap + 6) : ℝ) < (1 : ℝ) / 2 ^ 115 ∧
    (design (Q + auxCap + 6) : ℝ) < (1 : ℝ) / 2 ^ 63 := by
  have a : crBound (Q + auxCap + 4) < (1 : ℚ) / 2 ^ 117 := by
    rw [crBound, ite_eq_left (by norm_num [pM, auxCap, ceiling]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM, auxCap, ceiling])
  have b : saltCRBound (Q + auxCap + 6) < (1 : ℚ) / 2 ^ 115 := by
    rw [saltCRBound, ite_eq_left (by norm_num [pM, auxCap, ceiling]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM, auxCap, ceiling])
  have c : design (Q + auxCap + 6) < (1 : ℚ) / 2 ^ 63 :=
    (min_le_right _ _).trans_lt (by norm_num [auxCap, ceiling])
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr c

private theorem keyCost_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    keyCost (N + 5 * N) N Offers t₁ 6 ≤ keyCost (N + 5 * N) N Offers t₂ 6 := by
  unfold keyCost exclusions
  have hs : t₁ - (N + 5 * N) ≤ t₂ - (N + 5 * N) := Nat.sub_le_sub_right h _
  have h1 : 2 * (N + 5 * N) * (t₁ - (N + 5 * N)) + 2 * (N + 5 * N) ^ 2 + 1 ≤
      2 * (N + 5 * N) * (t₂ - (N + 5 * N)) + 2 * (N + 5 * N) ^ 2 + 1 := by gcongr
  gcongr

private theorem crBound_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (h2 : (t₂ : ℚ) < (pM : ℚ) ^ 10) :
    crBound t₁ ≤ crBound t₂ := by
  have ht : (t₁ : ℚ) ≤ t₂ := Nat.cast_le.mpr h
  have h1 : (t₁ : ℚ) < (pM : ℚ) ^ 10 := lt_of_le_of_lt ht h2
  rw [crBound, ite_eq_left h1, crBound, ite_eq_left h2]
  apply min_le_min le_rfl
  have hc : (Nat.choose t₁ 2 : ℚ) ≤ Nat.choose t₂ 2 := Nat.cast_le.mpr (Nat.choose_le_choose 2 h)
  have hden2 : (0 : ℚ) < (pM : ℚ) ^ 24 - t₂ := by
    have : (pM : ℚ) ^ 10 ≤ (pM : ℚ) ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
    linarith
  have hden1 : (0 : ℚ) < (pM : ℚ) ^ 24 - t₁ := by linarith
  gcongr

private theorem saltCRBound_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (h2 : (t₂ : ℚ) < (pM : ℚ) ^ 10) :
    saltCRBound t₁ ≤ saltCRBound t₂ := by
  have ht : (t₁ : ℚ) ≤ t₂ := Nat.cast_le.mpr h
  have h1 : (t₁ : ℚ) < (pM : ℚ) ^ 10 := lt_of_le_of_lt ht h2
  rw [saltCRBound, ite_eq_left h1, saltCRBound, ite_eq_left h2]
  apply min_le_min le_rfl
  have hc : (Nat.choose t₁ 2 : ℚ) ≤ Nat.choose t₂ 2 := Nat.cast_le.mpr (Nat.choose_le_choose 2 h)
  have hden2 : (0 : ℚ) < (pM : ℚ) ^ 24 - t₂ := by
    have : (pM : ℚ) ^ 10 ≤ (pM : ℚ) ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
    linarith
  have hden1 : (0 : ℚ) < (pM : ℚ) ^ 24 - t₁ := by linarith
  gcongr

private theorem design_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    design t₁ ≤ design t₂ := by
  unfold design
  apply min_le_min le_rfl
  have ht : (t₁ : ℚ) ≤ t₂ := Nat.cast_le.mpr h
  gcongr

theorem param_bounds96 {L P : ℕ} (hLP : 10 * L + P ≤ 2 ^ 45) :
    let u := auxParam L P
    let K := keyCost (N + 5 * N) N Offers (Q + u) 6
    Q + u + 6 < 2 ^ 128 ∧
    K < (1 : ℝ) / 2 ^ 66 ∧
    (crBound (Q + u + 4) : ℝ) < (1 : ℝ) / 2 ^ 117 ∧
    (saltCRBound (Q + u + 6) : ℝ) < (1 : ℝ) / 2 ^ 115 ∧
    (design (Q + u + 6) : ℝ) < (1 : ℝ) / 2 ^ 63 ∧
    jointBound N Q u K saltCRBound < (659000014 : ℝ) / 10 ^ 9 / 2 ^ 37 ∧
    jointBound N Q u K design < (659000050 : ℝ) / 10 ^ 9 / 2 ^ 37 ∧
    V2Model.B3.Figures.total N Q u K saltCRBound < (659000014 : ℝ) / 10 ^ 9 / 2 ^ 37 ∧
    V2Model.B3.Figures.total N Q u K design < (659000050 : ℝ) / 10 ^ 9 / 2 ^ 37 := by
  intro u K
  have hle : u ≤ auxCap := auxParam_le_cap hLP
  have hrange : Q + u + 6 < 2 ^ 128 := lt_of_le_of_lt (by omega) cap_counts
  have hK : K < (1 : ℝ) / 2 ^ 66 :=
    (keyCost_mono (by omega : Q + u ≤ Q + auxCap)).trans_lt key96_cap
  have hlt4 : ((Q + auxCap + 4 : ℕ) : ℚ) < (pM : ℚ) ^ 10 := by norm_num [pM, auxCap, ceiling]
  have hlt6 : ((Q + auxCap + 6 : ℕ) : ℚ) < (pM : ℚ) ^ 10 := by norm_num [pM, auxCap, ceiling]
  have hN : (crBound (Q + u + 4) : ℝ) < (1 : ℝ) / 2 ^ 117 :=
    ((Rat.cast_le (K := ℝ)).mpr (crBound_mono (by omega) hlt4)).trans_lt curves96_cap.1
  have hS : (saltCRBound (Q + u + 6) : ℝ) < (1 : ℝ) / 2 ^ 115 :=
    ((Rat.cast_le (K := ℝ)).mpr (saltCRBound_mono (by omega) hlt6)).trans_lt curves96_cap.2.1
  have hB : (design (Q + u + 6) : ℝ) < (1 : ℝ) / 2 ^ 63 :=
    ((Rat.cast_le (K := ℝ)).mpr (design_mono (by omega))).trans_lt curves96_cap.2.2
  refine ⟨hrange, hK, hN, hS, hB, ?_, ?_, ?_, ?_⟩
  · refine (min_le_right _ _).trans_lt ?_
    linarith only [recovery96, hK, hN, hS]
  · refine (min_le_right _ _).trans_lt ?_
    linarith only [recovery96, hK, hN, hS, hB]
  · refine (min_le_right _ _).trans_lt ?_
    linarith only [V2Model.B3.Figures.recovery96, hK, hN, hS]
  · refine (min_le_right _ _).trans_lt ?_
    linarith only [V2Model.B3.Figures.recovery96, hK, hN, hS, hB]

/-- Parameterized campaign theorem with menu size `L` and prefix work `P` as explicit
parameters, preserving the headline `Q = 2^96` ceiling for all `(L, P)` with `10*L + P ≤ 2^45`. -/
theorem campaign96Param {I V S O : Type} {r : ℕ}
    (g : Game d1 I V N N r Offers) (W : Wallet g) (p : Pin.Pool g)
    (law : PMF (Keys N)) (report : Frame N Offers → Claim) [Fintype I] (s : Source N I)
    [Fintype S] (L P : ℕ) (hLP : 10 * L + P ≤ 2 ^ 45) {curve : ℕ → ℚ}
    (reg : Registry g W p) (a : Meter g W law Q)
    (ok : Agree g W s) (size : Sizes g W p Q (8 * N) (3 * N) L P)
    (salts : CR (runs g W p s law saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (runs g W p s law nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (runs g W p s law bindStep) Opening.collide 6 (inRange curve))
    (reuse : CR (runs g W p s law settlementStep) Opening.collide 6 (inRange curve))
    (claims : CR (runs g W p s law (claimStep report)) NullifierHashCR_24 4 (inRange crBound))
    (ideal : Model (Live.simTapeJoint law N r) (candidates g W) S O N (Q + auxParam L P))
    (cap : (curve (Q + auxParam L P + 6) : ℝ) ≤ (1 : ℝ) / 2 ^ 63) :
    let risk := mass (run g W law) (event (failure g W p report))
    r ≤ Q ∧ risk < (659000050 : ℝ) / 10 ^ 9 / 2 ^ 37 ∧
    (risk / (2 : ℝ) ^ 96) ^ 5 < 1 / (2 : ℝ) ^ 668 ∧
    (∀ z : Redirect3.Sample N N r,
      let b := plan g z.1
      let sim := Live.sim b.family b.client z.2
      (V2.Campaign.Pin3.runBatch sim.tr_pure_final (b.submit (Live.seen b.family b.client z.2))).cost.total ≤
        468396896893198269258311244185600 ∧
      ∀ (α : Type) (f : Step N Offers α),
        let tr := (actual g W p s f z).2.caller.filterMap Work.requestOf
        tr = sim.tr_ask ∧ tr.length = r ∧ TraceEmbed sim.P_tx tr sim.tr_pure_mid ∧
          sim.tr_pure_final.drop (r + 1124 * N - sim.tr_pure_mid.length) = sim.tr_pure_mid) ∧
    (∀ x v, ¬ failure g W p report x v → ∃ sw, (recovery g W).ok x sw ∧
      view g (recovery g W) (x, sw) = v ∧ ¬ spentTwice (ledger g W p (x, sw)) ∧
      ∀ i, let offer := (plan g x).submit v i
           g.accept v.1 offer → ∃ y, witness g W x sw i = some y ∧
             D1AirRelation offer.pay.toStatement v2Geometry y ∧
             Valid (Payment.Pin3.relation offer.pay.toStatement v2Geometry) y) := by
  intro risk
  obtain ⟨hrange, hK, hN, hS, _, _, _, _, _⟩ := param_bounds96 hLP
  have all := jointCampaign g W p reg law report s a ok size salts serials binding
    reuse claims hrange ideal
  have hjb : jointBound N Q (auxParam L P) (keyCost (N + 5 * N) N Offers (Q + auxParam L P) 6) curve <
      (659000050 : ℝ) / 10 ^ 9 / 2 ^ 37 := by
    refine (min_le_right _ _).trans_lt ?_
    linarith only [recovery96, hK, hN, hS, cap]
  have prob : risk < (659000050 : ℝ) / 10 ^ 9 / 2 ^ 37 :=
    all.2.2.2.2.2.trans_lt hjb
  refine ⟨all.1, prob, normalised96 ENNReal.toReal_nonneg prob.le, ?_, ?_⟩
  · intro z b sim
    exact ⟨(all.2.1 z).2.trans_eq counts.2.2.2.2.2.2.2.1,
      fun _ f => shared g W p s ok f z⟩
  · intro x v safe
    obtain ⟨sw, _, rfl, okR, _, _, _, _, once, _⟩ :=
      Classical.byContradiction (fun no => safe (.inr (.inr no)))
    refine ⟨sw, okR, rfl, once, ?_⟩
    intro i offer acc
    obtain ⟨y, got, air⟩ := valid g W x sw i okR acc
    exact ⟨y, got, air, Payment.Pin3.validD1_iff.mpr air⟩

/-- All six concrete `(L, P)` regimes satisfy `10 * L + P ≤ 2 ^ 45`. -/
theorem regimes_admissible :
    10 * N + 14 * N ≤ 2 ^ 45 ∧
    10 * N + (1 + 15 * N) ≤ 2 ^ 45 ∧
    10 * N + 32 * N ≤ 2 ^ 45 ∧
    10 * N + (8 * N + 6 * (Offers + 3 * N)) ≤ 2 ^ 45 ∧
    10 * (2 ^ 30) + 32 * N ≤ 2 ^ 45 ∧
    10 * Offers + (8 * N + 6 * (Offers + 3 * N)) ≤ 2 ^ 45 := by decide

#print axioms work_nodes_le
#print axioms work_forest_le_of_depth
#print axioms prefixWork_le_of_depth
#print axioms prefixWork_of_spends
#print axioms chainDepth_refutes_14N
#print axioms auxParam_eq
#print axioms param_bounds96
#print axioms campaign96Param
#print axioms regimes_admissible
end V2Model.B3Witness
