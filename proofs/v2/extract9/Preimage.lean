import extract9.Disclosure

noncomputable section
namespace V2Model.Extract9
open V2Model.B3 V2Model.B3.Joint3 V2Model.B3.Hist V2Model.B3.Together
open Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2
open V2.Sound.Geom V2.ZK3 V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k Q u m level : ℕ} {I V : Type}
local notation "μ" => Live.simTapeJoint (Extract7.keys h) n r

abbrev Algorithm (h n r k : ℕ) := Interface h → Live.Tape n r → Fin k → Option Key

/-- A complete execution record, including the number of wallet rows
queried through the interface. The relation must account for preprocessing. -/
structure Record (k : ℕ) where
  rows : ℕ
  bill : Work.Receipt k

abbrev Execution (h n r k : ℕ) :=
  Algorithm h n r k → (Sample h n r → Record k) → Prop

def preimage (a : Algorithm h n r k) (z : Sample h n r) :=
  ∃ i y, a (expose z.1) z.2 i = some y ∧ ∃ j, owner y = owner (z.1 j)

/-- Random-input multi-target Pre with correlated disclosures. Charge all
k final owner evaluations. Abort on a zero key under the original law. -/
def OwnerPreD1 (E : Execution h n r k) (level : ℕ) : Prop :=
  ∀ a log m t, E a log → h + 5*m ≤ t →
    (∀ z, GoodKey z.1 → (log z).rows ≤ m ∧ (log z).bill.total ≤ t) →
    mass μ (fun z => GoodKey z.1 ∧ preimage a z) ≤
      min 1 (keyCost (h+5*m) h k t 6 + cappedWork level (t+k))

def surcharge (level h k t : ℕ) : ℝ :=
  cappedWork level (t+k) + h / (V2.Sound.p : ℝ)^10

def ownerBound (level h k m t : ℕ) :=
  keyCost (h+5*m) h k t 6 + surcharge level h k t

private theorem abort :
    mass μ (fun z => ¬ GoodKey z.1) ≤ h / (V2.Sound.p : ℝ)^10 := by
  have fst (A B : Type) (a : PMF A) (b : PMF B) (p : A → Prop) :
      mass (a.bind fun x => b.map (Prod.mk x)) (fun z => p z.1) = mass a p := by
    unfold V2.Campaign.mass
    rw [PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def]
    congr 1
    rw [← PMF.bind_pure_comp]
    apply congrArg (PMF.bind a)
    funext x
    exact PMF.map_const b (decide (p x))
  exact (fst _ _ (Extract7.keys h) (simWorldLaw v2EquivF_comp n r)
    (fun x => ¬ GoodKey x)).trans_le (delta_uniform h)

variable (g : Game d1 I V h n r k) (w : Wallet g) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)
local notation "G" => extended g send
local notation "R" => recovery G (batch G P valid)

def algorithm : Algorithm h n r k :=
  fun p t i => (solve g w send P p t i).map keyPart

/-- No comparison against the honest keys is performed by the algorithm. -/
def paid (E : Execution h n r k) (m Q u : ℕ) :=
  ∃ log, E (algorithm g w send P) log ∧ ∀ z, GoodKey z.1 →
    (log z).rows ≤ m ∧ Work.charge (log z).bill.caller ≤ Q ∧
    Work.charge (log z).bill.extra ≤ u ∧
    Work.charge (log z).bill.batch = operational G P z

def ownerMatch (z : Sample h n r) :=
  ∃ i, Extract8.used g send P valid z i ∧
    ∃ a, answers G R z i = some a ∧ ∃ j, owner (keyPart a) = owner (z.1 j)

def freshMatch (z : Sample h n r) :=
  ∃ i, Extract8.used g send P valid z i ∧
    ∃ a, answers G R z i = some a ∧
      ((∃ j, owner (keyPart a) = owner (z.1 j)) ∨
       ∃ b ∈ targets G z.1 (view G R z), nf a = nf (b.input d1 z.1))

def eps := mass μ (freshMatch g send P valid)

theorem selected (z : Sample h n r) (found : Extract8.Campaign.selectedKey G R z) :
    ownerMatch g send P valid z := by
  obtain ⟨i,used,a,ha,j,hj⟩ := found
  exact ⟨i,used,a,ha,j,congrArg owner hj⟩

theorem classify (z : Sample h n r) (found : freshMatch g send P valid z) :
    ownerMatch g send P valid z ∨ nfHit G R z := by
  obtain ⟨i,used,a,ha,matchOwner | ⟨b,hb,eq⟩⟩ := found
  · exact .inl ⟨i,used,a,ha,matchOwner⟩
  by_cases same : a = b.input d1 z.1
  · refine .inl ⟨i,used,a,ha,b.key,congrArg owner ?_⟩
    rw [same]
    exact keyPart_joinInput _ _
  · have h₁ : a ∈ inputs G R z := List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨i,List.mem_finRange _,ha⟩)
    have h₂ : b.input d1 z.1 ∈ inputs G R z := List.mem_append_left _ (List.mem_map_of_mem hb)
    exact .inr (findCollision h₁ h₂ same eq)

variable {E : Execution h n r k}
    (pre : OwnerPreD1 E level)
    (meter : paid g w send P E m Q u)
    (rows : h + 5*m ≤ Extract7.budget Q u n k)
    (size : ∀ z, stepsExt (Hist.extended g send) P z ≤ workExt (Q + 1124*n) k n)

include pre meter rows size in
theorem owners : mass μ (ownerMatch g send P valid) ≤
    ownerBound level h k m (Extract7.budget Q u n k) := by
  obtain ⟨log,run,bill⟩ := meter
  have bound := pre (algorithm g w send P) log m (Extract7.budget Q u n k) run rows (by
    intro z good
    obtain ⟨l,hc,he,hb⟩ := bill z good
    have hb' : Work.charge (log z).bill.batch ≤ workExt (Q + 1124*n) k n := by
      rw [hb]
      apply Nat.le_trans (operational_le G P z)
      exact size z
    refine ⟨l,?_⟩
    rw [Work.Receipt.total,Extract7.budget]
    exact (Nat.add_le_add (Nat.add_le_add hc he) hb').trans_eq (Nat.add_assoc _ _ _))
  unfold ownerBound surcharge
  rw [← add_assoc]
  refine (yes_pure_decide_le μ (ownerMatch g send P valid) (fun z =>
    (GoodKey z.1 ∧ preimage (algorithm g w send P) z) ∨ ¬ GoodKey z.1) ?_).trans
      ((union μ _ _).trans (add_le_add (bound.trans (min_le_right _ _)) (abort (h := h) (n := n) (r := r))))
  rintro z ⟨i,_,a,ha,j,eq⟩
  by_cases ok : GoodKey z.1
  · refine .inl ⟨ok,i,keyPart a,?_,j,eq⟩
    rw [algorithm,solve_eq g w send P valid z.1 ok z.2]
    exact congrArg (Option.map keyPart) ha
  · exact .inr ok

include pre meter rows size in
theorem eps_le (serial : mass μ (nfHit G R) ≤ cappedWork level (Extract7.budget Q u n k + 4)) :
    eps g send P valid ≤ ownerBound level h k m (Extract7.budget Q u n k) +
      cappedWork level (Extract7.budget Q u n k + 4) :=
  (yes_pure_decide_le _ _ _ (classify g send P valid)).trans
    ((union μ _ _).trans (add_le_add (owners g w send P valid pre meter rows size) serial))

#print axioms selected
#print axioms classify
#print axioms owners
#print axioms eps_le
end V2Model.Extract9
