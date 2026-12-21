import extract6.Views
import extract6.TransferLog
import extract6.WithdrawalLog

noncomputable section
namespace V2Model.Extract6.Example
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Witness.ChainFixture V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- An independently sampled account, with a fixed submission and log.
The two offers do not depend on this account or on the simulator tape. -/
def game := { fixtureGame [] [] with submit := fun _ _ _ => B3Replay.offers }
def send : Submit game := fun _ _ _ _ => B3Replay.offers
def trace := Withdrawal.log ++ Transfer.log
def logs : ReplayLog (Fin 2 × Option B3Witness.Chain.CoupleOut) B3Witness.Chain.CoupleOut 2 2 2 :=
  ⟨fun _ t => (if t.2 0 = 0 then B3Replay.tr else ([],t.2 0) :: B3Replay.tr,
    [(0,none),(1,none)]),fun _ _ => trace⟩

local notation "G" => Hist.extended game send
local notation "R" => recovery G (batch G logs (validateOf game rfl))

def fixed : Answers 2 := fun i => ((Pin3.runBatch trace B3Replay.offers).val i).map V2.Redirect.opening

theorem constant (z : Sample 1 2 2) : answers G R z = fixed := rfl

abbrev Accounts := Fin 1 → Tail

def embed (x : Accounts) : Keys 1 :=
  fun i j => if h : j.val < 6 then x i ⟨j.val,h⟩ else 0

theorem observe_part (x : Accounts) : D1.part ∘ embed x = x := by
  funext i j
  simp [embed,D1.part]

def law := uniformOfFintype (Keys 1)

theorem uniform : WalletKeysIndependentUniform law := rfl

def restrict : Keys 1 →ₗ[V2.Sound.M] Accounts where
  toFun x := D1.part ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem image_eq : law.map restrict = uniformOfFintype Accounts :=
  V2.ZK.linear_uniform restrict fun y => ⟨embed y,observe_part y⟩

def gap : ℝ := 2 / (Fintype.card Tail : ℝ)

theorem small : 0 ≤ gap ∧ gap < 1 := by
  norm_num [gap,limbs,V2.Sound.p]

theorem drawn (test : Accounts → Prop) :
    mass (Live.simTapeJoint law 2 2) (fun z => test (restrict z.1)) =
      mass (uniformOfFintype Accounts) test := by
  let p := fun x => test (restrict x)
  rw [← image_eq]
  unfold V2.Campaign.mass Live.simTapeJoint
  rw [PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  have pure (x : Keys 1) :
      (simWorldLaw v2EquivF_comp 2 2).map (fun _ => decide (p x)) = PMF.pure (decide (p x)) :=
    PMF.map_const _ _
  change V2.ZK.yes (law.bind fun x => (simWorldLaw v2EquivF_comp 2 2).map (fun _ => decide (p x))) = _
  simp_rw [pure]
  rw [show (fun x => PMF.pure (decide (p x))) = PMF.pure ∘ (fun x => decide (p x)) from rfl,
    PMF.bind_pure_comp]

private theorem count {D : Type} [Fintype D] (b : Fin 2 → Option D)
    [f : Fintype (Fin 1 → D)] :
    (V2.Sound.event (fun x : Fin 1 → D => Ideal.matchKey x b)).card * Fintype.card D ≤
      2 * Fintype.card (Fin 1 → D) := by
  have h := Ideal.guesses b (id : Fin 1 → Fin 1)
  rw [Nat.mul_one] at h
  convert h using 2
  · apply congrArg (fun t : Finset (Fin 1 → D) => t.card)
    ext x
    simp [Ideal.matchKey]
  · exact congrArg (@Fintype.card (Fin 1 → D)) (Subsingleton.elim _ _)

theorem independent (b : Fin 2 → Option Tail) :
    mass (Live.simTapeJoint law 2 2) (fun z => Ideal.matchKey (D1.part ∘ z.1) b) ≤ gap := by
  apply le_trans (le_of_eq (drawn (fun x => Ideal.matchKey x b)))
  let hit := fun x : Accounts => Ideal.matchKey x b
  refine le_trans (le_of_eq ((yes_map_bool_eq_chance hit).trans (prob_eq_chance hit).symm)) ?_
  rw [V2.Sound.prob,gap,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := (Nat.cast_le (α := ℝ)).mpr (count b)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

def reader : Reader 2 1 Unit :=
  ⟨fun _ _ => (),fun _ => [],by simp,by intros; rfl⟩

def path : Routing 2 1 where
  ownerAt _ := 0
  changeOwner _ := 0
  source i := if i = 0 then .inl (0,0) else .inr 0
  inVal i := if i = 0 then 1000 else 363
  outVal i := if i = 0 then 600 else 250
  chgVal i := if i = 0 then 363 else 76
  feeVal _ := 37
  past := by decide
  posInput := by decide
  balanceEq := by decide
  valueHop := by decide
  ownerHop := by decide
  noDoubleChange := by decide
  distinctPublicSalt := by
    intro i j s t
    fin_cases i <;> fin_cases j <;> simp

def routing : Plan reader where
  suffix _ := 0
  route _ _ := path
  base _ _ _ := 0
  asset _ _ _ := 77
  before := by intros; exact ⟨rfl,rfl⟩
  output := by intros; exact ⟨rfl,rfl,rfl⟩

def budget : Budget reader (2^60) 2 where
  extra _ _ := ⟨[],[],[]⟩
  paid := by intro v π; change 11 ≤ 2^60; decide
  regime := by decide

def route : Route (Live.simTapeJoint law 2 2) (answers G R) Unit Unit 2 (2^60) gap where
  coins := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  reader _ := reader
  path _ := routing
  meter _ := budget
  guess _ _ _ _ := none
  compare := by
    simp only [constant]
    refine (independent _).trans (le_add_of_nonneg_left ?_)
    apply Finset.sum_nonneg
    intro s _
    unfold projected Unlink.chance
    exact mul_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem instanceBound :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      Nonempty (Route (Live.simTapeJoint law 2 2) (answers G R) Unit Unit 2 (2^60) δ) :=
  ⟨gap,small.1,small.2,⟨route⟩⟩

attribute [local irreducible] B3Replay.tr
theorem distinctObserved (x : Keys 1) (t : Live.Tape 2 2) :
    (logs.observe (plan G x) (t.1,fun _ => 0)).1 ≠
    (logs.observe (plan G x) (t.1,fun _ => 1)).1 := by
  intro eq
  have h := congrArg List.length eq
  have ne : (1 : V2.Sound.RO.Digest) ≠ 0 := by decide
  simp only [logs,ite_true,ne,ite_false,List.length_cons] at h
  exact Nat.ne_of_lt (Nat.lt_succ_self B3Replay.tr.length) h

#print axioms distinctObserved
#print axioms uniform
#print axioms constant
#print axioms independent
#print axioms instanceBound
end V2Model.Extract6.Example
