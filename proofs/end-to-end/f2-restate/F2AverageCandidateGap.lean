import F2AverageCandidateTree
import F2AverageSiteCharge

/-! What remains unrestricted if public answers are arbitrary functions
of the draw. The answers below are mathematical encodings of candidates.
They are not claimed to be source answers. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.CandidateBits
open Classical F2Reduction F2WitnessIdeal IdealKeyRecovery WitnessHardnessN1 HonestCall
open F2Law ManySpend.FiniteLaw F2CountExt
open AspisR1.SpendRelation (Wspend)
attribute [local irreducible] Finset.univ read

def base : Wspend :=
  ⟨0,0,0,0,0,fun _ => (false,0),⟨0,0,0,0⟩,0,0,0,0⟩

def channel (z : Observation) : Option (Fin 8112) → Reply :=
  match z.cands with
  | [] => fun _ => none
  | (x,v) :: _ => answer x v

theorem channel_real {A : Type} (a : A) (z : Observation) :
    z.cands = (data base A).realCands a (channel z) := by
  have h := z.one
  unfold channel
  cases he : z.cands with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil => exact (data_actual base c.1 a c.2).symm
    | cons => simp [he] at h

theorem channel_fac {A : Type} (a : A) (k : Key) (z : Observation) :
    channel z = (data base A).ans a ((data base A).table a k) ↔ z.cands = [] := by
  unfold channel
  cases he : z.cands with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons c cs =>
    constructor
    · intro h
      have he : some c.1 = none := congrFun h none
      contradiction
    · simp

theorem channel_query (z : Observation) (x : AspisRR.Public) (v : Wspend)
    (h : (x,v) ∈ z.cands) :
    (ask base).kdfQs (channel z) realKDF = [(v.sk,none)] ∧
    (replies (channel z) (ask base)).length = 8113 := by
  have ho := z.one
  unfold channel
  cases he : z.cands with
  | nil => simp [he] at h
  | cons c cs =>
    cases cs with
    | cons => simp [he] at ho
    | nil =>
      have hc : (x,v) = c := by simpa [he] using h
      subst c
      exact (ask_actual base x v realKDF).2

variable {Ω B : Type} {U : Nat} {A : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (recorded : Ω → List PState) (rep : ∀ i, A i → Ω) (N : Nat)
    (logs : Ω → List B) (decode : B → Option Key) (rs : ∀ i, A i → Finset Ω)
    (obs : Ω → Observation) (F : Ω → Prop)

def fails (w : Ω) := ∃ i,
  channel (obs w) ≠ (data base (A i)).ans (aux i w)
    ((data base (A i)).table (aux i w) (key w i)) ∧
  (ask base).kdfQs (channel (obs w)) realKDF = [(key w i,none)] ∧
  (replies (channel (obs w)) (ask base)).length = 8113

theorem residual_gap
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (obs w).handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (obs w).cands → F w) :
    let R := siteMiss key aux recorded rep N logs decode rs obs F
    let G := guessed key aux (fun i => data base (A i))
    L.mass G ≤ (U:ℚ)*(1/p8) ∧
    L.mass R ≤ (U:ℚ)*(1/p8) + L.mass (fun w => R w ∧ ¬ G w ∧ fails key aux obs w) := by
  intro R G
  have hg : L.mass G ≤ (U:ℚ)*(1/p8) := by
    apply mass_exists_fin_le L (fun i w =>
      ((data base (A i)).toSim.toQAlg.toAlg.output (key w i) (aux i w)).1 = key w i)
    intro i
    have h := hu i 0 (fun _ => True)
    rw [F2WitnessIdeal.mass_true] at h
    apply le_trans _ h.le
    apply AspisRR.RealDelivered.mass_mono_support
    intro w _ hw
    rw [data_const] at hw
    exact ⟨Eq.symm (show (0 : Key) = key w i from hw),trivial⟩
  refine ⟨hg,le_trans ?_ ((AspisRR.RealComposition.mass_or_le L G _).trans
    (add_le_add hg le_rfl))⟩
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw hr
  by_cases g : G w
  · exact Or.inl g
  obtain ⟨i,x,v,hv,hk⟩ := win_candidate L key (fun z => (obs z).handed)
    (fun z => (obs z).cands) F hHon hCollRed w hw hr.1.1 hr.1.2.1
  refine Or.inr ⟨hr,g,i,fun h => ?_,?_⟩
  · rw [(channel_fac _ _ _).mp h] at hv
    exact List.not_mem_nil hv
  · rw [← hk]
    exact channel_query _ _ _ hv

#print axioms channel_real
#print axioms channel_fac
#print axioms channel_query
#print axioms residual_gap
end AspisE2E.F2Average.CandidateBits
