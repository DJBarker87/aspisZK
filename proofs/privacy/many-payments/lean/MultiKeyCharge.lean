import MultiKeys
import PublicCampaignKeyCharge

noncomputable section
open Classical
namespace ManySpend.MultiCampaign
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
local notation "Wire" => ManySpend2.AspisPublication.Publication
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P PTOP.AspisPrivacyCertificate62
open HonestCall.RevPublic
open scoped BigOperators
open PublicSampler (replaceSeed replaceSeed_at replaceSeed_other)
open PublicCampaign (walletLaw)

/-- Collision against any value determined by the shared table and all
other seeds. The replacement test is explicit, so independence is not inferred
from wallet marginals alone. -/
theorem law_nonce_bound (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin n) (world : World) (a : Fin PTOP.CallLawPivot.K)
    (event : HonestCall.Draw Unit Bytes State (Seed P) → Prop)
    (target : (↥D → State) → (Fin n → Seed P) → State)
    (independent : ∀ table other selected,
      event (drawOf P D n rest table
        (replaceSeed other k selected)) ↔
      nonceCoordinate P world a selected = target table other) :
    (law P D n rest (walletLaw mu nu keys)).mass event ≤
      1 / (2 : ℚ)^190 := by
  rw [law_selected P D n rest (walletLaw mu nu keys) k event]
  apply expectation_le_const
  intro table
  apply expectation_le_const
  intro other
  have eq : (fun selected => indicator (event
      (drawOf P D n rest table
        (replaceSeed other k selected)))) =
      (fun selected => indicator
        (nonceCoordinate P world a selected = target table other)) := by
    funext selected
    rw [independent]
  rw [eq]
  exact seed_nonce_bound P mu nu keys world a _

theorem draw_key (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (table : ↥D → State) (seeds : Fin n → Seed P)
    (i : Fin n) (mode : Nat → World) (a : Fin PTOP.CallLawPivot.K) :
    MultiKeys.coins P mode
      (drawOf P D n rest table seeds) i.val (a,.nonce) =
    nonceCoordinate P (mode i.val) a (seeds i) := by
  cases h : mode i.val <;> simp [MultiKeys.coins,nonceCoordinate,drawOf,seedAt,i.isLt,h]

theorem law_initial_key_atom (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin n) (mode : Nat → World) (a : Fin PTOP.CallLawPivot.K) (value : State) :
    (law P D n rest (walletLaw mu nu keys)).mass
      (fun d => MultiKeys.coins P mode d k.val (a,.nonce) = value) ≤
      1 / (2 : ℚ)^190 := by
  apply law_nonce_bound P
    D n rest mu nu keys k (mode k.val) a _ (fun _ _ => value)
  intro table other selected
  rw [draw_key,replaceSeed_at]

theorem law_cross_key_atom (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k j : Fin n) (ne : j ≠ k) (mode : Nat → World) (a b : Fin PTOP.CallLawPivot.K) :
    (law P D n rest (walletLaw mu nu keys)).mass
      (fun d => MultiKeys.coins P mode d k.val (a,.nonce) =
        MultiKeys.coins P mode d j.val (b,.nonce)) ≤
      1 / (2 : ℚ)^190 := by
  apply law_nonce_bound P
    D n rest mu nu keys k (mode k.val) a _
    (fun _ other => nonceCoordinate P (mode j.val) b (other j))
  intro table other selected
  rw [draw_key,draw_key,replaceSeed_at,replaceSeed_other other k j selected ne]


/-- Exact coordinate-pair charge for the NEW campaign law and provider keys.
Both schedules and both retained initial stores are included. The sole event
coverage premise is the reached horizon in the two actual logs. -/
theorem key_union_bound (D : Finset Bytes) (n : Nat)
    (rest : Rest P)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin n) (modes : Fin 2 → Nat → World) (initial simInitial : WalletStore)
    (logs : Fin 2 → Draw Unit Bytes State (Seed P) →
      Log (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
        (Q := Bytes) (A := State) (Ctx := Unit))
    (horizon : ∀ t d j r x, Entry.event (.request j r x) ∈ logs t d → j < n) :
    (law P D n rest (walletLaw mu nu keys)).mass
      (fun d => ∃ t, KeyClash
        (MultiKeys.batch P (modes t))
        (MultiKeys.initial P initial simInitial)
        k.val d (logs t d)) ≤
      (2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K +
        2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) /
          (2 : ℚ)^190 := by
  have bound := keyClash_mass
    (law P D n rest (walletLaw mu nu keys))
    n PTOP.CallLawPivot.K k.val k.isLt
    (fun t d i a => MultiKeys.coins P (modes t) d i (a,.nonce))
    (initial.nonces.map Prod.snd ++ simInitial.nonces.map Prod.snd) logs horizon
    (1 / (2 : ℚ)^190)
    (by
      intro t j hj a b
      have jlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      have ne : (⟨j,jlt⟩ : Fin n) ≠ k := by
        intro eq
        exact (Finset.mem_erase.mp hj).1 (congrArg Fin.val eq)
      exact law_cross_key_atom P
        D n rest mu nu keys k ⟨j,jlt⟩ ne (modes t) a b)
    (by
      intro t a b
      exact law_initial_key_atom P
        D n rest mu nu keys k (modes t) a _)
  unfold MultiKeys.batch MultiKeys.initial
  simpa only [List.length_append,List.length_map,div_eq_mul_inv,one_mul] using bound

end ManySpend.MultiCampaign
end
#print axioms ManySpend.MultiCampaign.law_nonce_bound
#print axioms ManySpend.MultiCampaign.law_initial_key_atom
#print axioms ManySpend.MultiCampaign.law_cross_key_atom
#print axioms ManySpend.MultiCampaign.key_union_bound
