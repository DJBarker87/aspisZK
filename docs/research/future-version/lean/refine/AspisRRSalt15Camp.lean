import AspisRRSalt15Call

/-! RR-SALT round 15, item 3 (part 1): the campaign sum of the per-call NodeHit bound over the `n`
calls of `genR3`, with the derivation answers of ALL calls pre-sampled.

`ovAll D tape H t` is the oracle `H` overridden at the derivation addresses of every call `m < n`
by the matrices `t m : Fin 24 -> Om1` (the answers of the oracle there; the pre-sampling at the honest
derivation addresses of round 160). `ovExc m` is the same override for every call EXCEPT `m`. Under
global injectivity of the derivation addresses (`hg`; its failure is the seed-collision event,
charged to `C(8n,2)/(2^256 - 1)` in rounds 7 and 10):

* `ovAll_eq`: `ovAll H t = ovO m (ovExc m H t) (t m)`: the oracle seen by call `m` is the background
  `ovExc m H t`, which does not depend on `t m`, with call `m`'s own answers `t m` on top.
* `noTouch_ov_iff`: `NoTouch` of the view of `ovO H' s` holds iff it holds for `H'`.
* `campaign_nodehit_mean`: the mean over ALL the matrices `t` of the sum over `m < n` of the
  NodeHit quantity of call `m` under `ovAll H t`, restricted to the event that the view before call
  `m` contains no derivation address of call `m`, is at most the sum of round 13's per-call bounds at
  the cache sizes `Qv m + 6,291,457`. The proof applies `R3_experiment_call_nodehit` to the background
  `ovExc m H t` for every `t`, after splitting off coordinate `m` of `t` with round 193's
  `mean_split_coord` (the background does not read `t m`).

What the sum bounds and what it does not: it bounds the mean, over the uniform answers at the
derivation addresses of all the calls and for ANY fixed oracle `H` elsewhere, of the NodeHit
quantity on the event `NoTouch` for each call. The complement events (`NoTouch` failing, the
global injectivity `hg` failing) are charged separately (TouchLab arms, seed collision). The bound
on the mean of the experiment over a lazily sampled `H` outside the derivation addresses is not
derived here: for a fixed `H` the statement is conditional on that `H`, and the budget hypothesis
is a count of log entries on every oracle, as in round 10. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt15
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

/-- Round 13's per-call bound. -/
def nhCall (q : Nat) : ℚ :=
  nodeTotal q + (Bk q 24 + 24 * (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) +
    24 * (PalT / (2 : ℚ) ^ 256))

theorem nhCall_nonneg (q : Nat) : 0 ≤ nhCall q := by
  have h1 : 0 ≤ nodeTotal q := by unfold nodeTotal; positivity
  have h2 := Bk_nonneg 24 q
  have h3 : 0 ≤ (((262144).choose 2 : ℕ) : ℚ) / (2 : ℚ) ^ 256 := by positivity
  have h4 : 0 ≤ PalT / (2 : ℚ) ^ 256 := by
    have : (0 : ℚ) ≤ PalT := by unfold PalT; norm_num
    positivity
  unfold nhCall
  linarith

/-! ### The derivation addresses of all calls -/

/-- The derivation address of leaf `u` of stage `j` of call `m`, for every call `m < n`. -/
def derivAll {n : Nat} (D : R3Data) (tape : RTape) : Fin n × (Fin 24 × Fin 262144) → Bytes :=
  fun x => derivA D tape x.1.val x.2

/-- The oracle `K` overridden at the derivation addresses of every call by the matrices `t`. -/
def ovAll {n : Nat} (D : R3Data) (tape : RTape) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) : Bytes → State :=
  fun a => if h : ∃ x : Fin n × (Fin 24 × Fin 262144), derivAll D tape x = a then
    t (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2 else K a

/-- The same, except at the derivation addresses of call `m`. -/
def ovExc {n : Nat} (D : R3Data) (tape : RTape) (m : Fin n) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) : Bytes → State :=
  fun a => if h : ∃ x : Fin n × (Fin 24 × Fin 262144), x.1 ≠ m ∧ derivAll D tape x = a then
    t (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2 else K a

theorem ovAll_at {n : Nat} (D : R3Data) (tape : RTape)
    (hg : Function.Injective (derivAll (n := n) D tape)) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) (x : Fin n × (Fin 24 × Fin 262144)) :
    ovAll D tape K t (derivAll D tape x) = t x.1 x.2.1 x.2.2 := by
  unfold ovAll
  have h : ∃ x' : Fin n × (Fin 24 × Fin 262144), derivAll D tape x' = derivAll D tape x :=
    ⟨x, rfl⟩
  rw [dif_pos h]
  have := hg (Classical.choose_spec h)
  rw [this]

theorem ovAll_off {n : Nat} (D : R3Data) (tape : RTape) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) (a : Bytes)
    (h : ∀ x : Fin n × (Fin 24 × Fin 262144), derivAll D tape x ≠ a) :
    ovAll D tape K t a = K a := by
  unfold ovAll
  rw [dif_neg (fun ⟨x, hx⟩ => h x hx)]

theorem ovExc_at {n : Nat} (D : R3Data) (tape : RTape)
    (hg : Function.Injective (derivAll (n := n) D tape)) (m : Fin n) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) (x : Fin n × (Fin 24 × Fin 262144)) (hx : x.1 ≠ m) :
    ovExc D tape m K t (derivAll D tape x) = t x.1 x.2.1 x.2.2 := by
  unfold ovExc
  have h : ∃ x' : Fin n × (Fin 24 × Fin 262144), x'.1 ≠ m ∧
      derivAll D tape x' = derivAll D tape x := ⟨x, hx, rfl⟩
  rw [dif_pos h]
  have := hg (Classical.choose_spec h).2
  rw [this]

theorem ovExc_off {n : Nat} (D : R3Data) (tape : RTape) (m : Fin n) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) (a : Bytes) (h : ∀ x : Fin n × (Fin 24 × Fin 262144),
      x.1 ≠ m → derivAll D tape x ≠ a) :
    ovExc D tape m K t a = K a := by
  unfold ovExc
  rw [dif_neg (fun ⟨x, hx1, hx2⟩ => h x hx1 hx2)]

theorem derivInj_of_global {n : Nat} (D : R3Data) (tape : RTape)
    (hg : Function.Injective (derivAll (n := n) D tape)) (m : Fin n) :
    DerivInj D tape m.val := by
  intro ju ju' h
  have := hg (show derivAll D tape (m, ju) = derivAll D tape (m, ju') from h)
  exact congrArg Prod.snd this

theorem ovAll_eq {n : Nat} (D : R3Data) (tape : RTape)
    (hg : Function.Injective (derivAll (n := n) D tape)) (m : Fin n) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) :
    ovAll D tape K t = ovO D tape m.val (ovExc D tape m K t) (t m) := by
  have hinj := derivInj_of_global D tape hg m
  funext a
  by_cases hr : ∃ x : Fin n × (Fin 24 × Fin 262144), derivAll D tape x = a
  · obtain ⟨⟨m', ju⟩, rfl⟩ := hr
    by_cases hx : m' = m
    · subst hx
      rw [ovAll_at D tape hg]
      exact (ovO_at D tape m'.val hinj _ _ ju).symm
    · rw [ovAll_at D tape hg]
      rw [ovO_off D tape m.val _ _ _ (fun ju' h => by
        have := hg (show derivAll D tape (m, ju') = derivAll D tape (m', ju) from h)
        exact hx (congrArg Prod.fst this).symm)]
      exact (ovExc_at D tape hg m K t (m', ju) hx).symm
  · have hr' : ∀ x : Fin n × (Fin 24 × Fin 262144), derivAll D tape x ≠ a :=
      fun x hx => hr ⟨x, hx⟩
    rw [ovAll_off D tape K t a hr']
    rw [ovO_off D tape m.val _ _ _ (fun ju' h => hr' (m, ju') h)]
    exact (ovExc_off D tape m K t a (fun x _ => hr' x)).symm

theorem ovExc_update {n : Nat} (D : R3Data) (tape : RTape) (m : Fin n) (K : Bytes → State)
    (t : Fin n → Fin 24 → Om1) (s : Fin 24 → Om1) :
    ovExc D tape m K (Function.update t m s) = ovExc D tape m K t := by
  funext a
  unfold ovExc
  by_cases h : ∃ x : Fin n × (Fin 24 × Fin 262144), x.1 ≠ m ∧ derivAll D tape x = a
  · rw [dif_pos h, dif_pos h]
    rw [Function.update_of_ne (Classical.choose_spec h).1]
  · rw [dif_neg h, dif_neg h]

/-- `NoTouch` of the view of the overridden oracle holds iff it holds for the background. -/
theorem noTouch_ov_iff {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (m : Nat)
    (hinj : DerivInj D tape m) (H' : Bytes → State) (s : Fin 24 → Om1) :
    NoTouch D tape m (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape)
        (ovO D tape m H' s) C m).1 ↔
      NoTouch D tape m (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H' C m).1 := by
  constructor
  · intro nt'
    let ω0 : Fin 24 → Om1 := fun s' p => H' (derivA D tape m (s', p))
    have hK : ovO D tape m (ovO D tape m H' s) ω0 = H' := by
      funext a
      by_cases hr : ∃ ju, derivA D tape m ju = a
      · obtain ⟨ju, rfl⟩ := hr
        rw [ovO_at D tape m hinj]
      · have hr' : ∀ ju, derivA D tape m ju ≠ a := fun ju hju => hr ⟨ju, hju⟩
        rw [ovO_off D tape m _ _ a hr', ovO_off D tape m _ _ a hr']
    have := (viewR3_ov D tape C (ovO D tape m H' s) m ω0 nt').1
    rw [hK] at this
    rw [this]
    exact nt'
  · intro nt
    rw [(viewR3_ov D tape C H' m s nt).1]
    exact nt

/-! ### The campaign sum -/

/-- The sum over the calls of the NodeHit quantity of call `m`, restricted to the event that the view
before call `m` contains no derivation address of call `m`, under the oracle `H` overridden at the
derivation addresses of every call by `t`. -/
def NHtot {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (H : Bytes → State)
    (t : Fin n → Fin 24 → Om1) : ℚ :=
  ∑ m : Fin n, (if NoTouch D tape m.val
      (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) (ovAll D tape H t) C m.val).1
    then NodeHitCall D tape C (ovAll D tape H t) m.val else 0)

theorem campaign_nodehit_mean {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (H : Bytes → State) (hτ : D.tag ≠ 16)
    (hg : Function.Injective (derivAll (n := n) D tape)) (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State),
      (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m.val).1.length ≤ Qv m) :
    mean (fun t : Fin n → Fin 24 → Om1 => NHtot D tape C H t) ≤
      ∑ m : Fin n, nhCall (Qv m + 6291457) := by
  unfold NHtot
  rw [mean_sum_fin]
  apply Finset.sum_le_sum
  intro m _
  have hinj := derivInj_of_global D tape hg m
  let V : (Fin n → Fin 24 → Om1) → (Bytes → State) := fun t => ovExc D tape m H t
  let G : (Bytes → State) → (Fin 24 → Om1) → ℚ := fun V' s =>
    if NoTouch D tape m.val (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) V' C m.val).1
    then NodeHitCall D tape C (ovO D tape m.val V' s) m.val else 0
  have e : ∀ t : Fin n → Fin 24 → Om1,
      (if NoTouch D tape m.val
        (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) (ovAll D tape H t) C m.val).1
      then NodeHitCall D tape C (ovAll D tape H t) m.val else 0) = G (V t) (t m) := by
    intro t
    have h1 := ovAll_eq D tape hg m H t
    simp only [G, V]
    rw [h1]
    by_cases hnt : NoTouch D tape m.val (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape)
        (ovExc D tape m H t) C m.val).1
    · have hnt' := (noTouch_ov_iff D tape C m.val hinj (ovExc D tape m H t) (t m)).mpr hnt
      rw [if_pos hnt', if_pos hnt]
    · have hnt' : ¬ NoTouch D tape m.val (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape)
          (ovO D tape m.val (ovExc D tape m H t) (t m)) C m.val).1 := fun h =>
        hnt ((noTouch_ov_iff D tape C m.val hinj (ovExc D tape m H t) (t m)).mp h)
      rw [if_neg hnt', if_neg hnt]
  have inv : ∀ (t : Fin n → Fin 24 → Om1) (s : Fin 24 → Om1), V (Function.update t m s) = V t :=
    fun t s => ovExc_update D tape m H t s
  have split := mean_split_coord (A := Fin 24 → Om1) m V inv G
  have lhs : mean (fun t : Fin n → Fin 24 → Om1 =>
      (if NoTouch D tape m.val
        (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) (ovAll D tape H t) C m.val).1
      then NodeHitCall D tape C (ovAll D tape H t) m.val else 0)) =
      mean (fun t : Fin n → Fin 24 → Om1 => G (V t) (t m)) := by
    congr 1
    funext t
    exact e t
  rw [lhs, split]
  have pt : ∀ t : Fin n → Fin 24 → Om1,
      mean (fun s : Fin 24 → Om1 => G (V t) s) ≤ nhCall (Qv m + 6291457) := by
    intro t
    by_cases hnt : NoTouch D tape m.val (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape)
        (V t) C m.val).1
    · have := R3_experiment_call_nodehit D tape C (V t) m.val m.isLt hτ hinj (Qv m)
        (budget m (V t)) hnt
      simp only [G, if_pos hnt]
      exact this
    · simp only [G, if_neg hnt, mean_const]
      exact nhCall_nonneg _
  calc _ ≤ mean (fun _ : Fin n → Fin 24 → Om1 => nhCall (Qv m + 6291457)) :=
        FS.mean_mono pt
    _ = _ := mean_const _

#print axioms ovAll_eq
#print axioms noTouch_ov_iff
#print axioms campaign_nodehit_mean

end AspisRR.RoundSalt15
end
