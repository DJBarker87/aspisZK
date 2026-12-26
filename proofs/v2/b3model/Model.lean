import b3model.Coupling
import b3model.Instance

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound V2.Sound.IOP V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace One
def settled (x : X) : CampaignLedgerB3 :=
  ⟨[deposit x],[⟨pubOf (request x),wit x⟩]⟩

theorem afterPayment (x : X) :
    LedgerValidB3 d1 (settled x) ∧
    ∃ c ∈ notesB3 (settled x), c.origin = .spendChange 0 ∧ c.value = 0 ∧
       c.commitment = change x ∧ (fromOutput (request x) (payment x)).pair.hash = leaf x := by
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have eq : i = 0 := by simp [settled] at hi; omega
      subst i
      exact ⟨by change 0 < (10 : ℕ); decide,(deposit x).validPos,rfl⟩
    · intro i j hi hj
      simp only [settled,List.length_singleton] at hi hj
      exact fun ne => (ne (by omega)).elim
    · intro i hi
      have eq : i = 0 := by simp [settled] at hi; omega
      subst i
      exact payment x
    · intro i j hi hj
      simp only [settled,List.length_singleton] at hi hj
      exact fun ne => (ne (by omega)).elim
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl,rfl,?_,rfl⟩
    exact (payment x).1.changeEq.symm
#print axioms afterPayment
end One

variable {I V : Type} {h n r k : ℕ}
    (g : Game d1 I V h n r k) {geo : Geometry M F G}

/-- An unaccepted index needs a total entry for the bounded lists of inputs. -/
def recovered (menu : Menu g geo) (batch : Batch g geo) (unused : SpendEntryB3) : SpendsB3 g (recovery g batch) :=
  (entriesOfAir g (recovery g batch) unused (recoverAll g batch menu)).choose

theorem recovered_default {b : Batch g geo} (menu : Menu g geo) (unused : SpendEntryB3)
    (z : Sample h n r) (i : Fin k)
    (unacc : ¬ ((recovery g b).ok z.1 z.2 ∧ g.accept (view g (recovery g b) z).1 (offered g (recovery g b) z i))) :
    (recovered g menu b unused).extractB3 z i = unused :=
  (entriesOfAir g (recovery g b) unused (recoverAll g b menu)).choose_spec.2 z i unacc

variable {T : Type} [Fintype T] [Nonempty T] {Q u m : ℕ} [NeZero h]
    (menu : Menu g geo) (batch : Batch g geo) (p : Pool g)
    (law : PMF (Keys h)) (tapes : Tapes g T)
local notation "R" => recovery g batch
local notation "A" => fromTapes g T tapes

variable (unused : SpendEntryB3)
local notation "E" => recovered g menu batch unused
theorem adaptiveOfAir {S O : Type} [Fintype S] {curve : ℕ → ℚ}
    (reg : ∀ z, (R).ok z.1 z.2 → ∀ b ∈ targets g z.1 (view g R z),
    backed d1 z.1 (ledger g R E p z) b)
    (complete : Complete g R (poolHistory g R E p reg))
    (a : Meter g A law Q) (b : Replay g A R Q)
    (checks : ChecksB3 g R (poolHistory g R E p reg) law Q u 6) (binding : BindingB3 g R (poolHistory g R E p reg) E law Q u curve)
    (ideal : D1Route.Model (Live.simTapeJoint law n r) (answers g R) S O m (Q+u))
    (hsupp : ∀ x ∈ law.support, GoodKey x)
    (cap : Q ≤ 2^96) :
    let F := fullBoundB3 n Q u 6 (keyCost (h+5*m) h k (Q+u) 6) curve
    let actual := Live.jointCampaign law (A).real
    let sim := Live.jointCampaign law (simulated g A)
    mass actual (liftEvent (V := V) (unsound g R E)) ≤ min 1 (error n Q) ∧
    mass actual (liftEvent (V := V) fun x v => unsound g R E x v ∨ joint g R (poolHistory g R E p reg) E x v) ≤ F ∧
    mass actual (liftEvent (V := V) fun x v => altered g x v ∨ joint g R (poolHistory g R E p reg) E x v) ≤
      min 1 (F + mass actual (liftEvent (V := V) (conflict g))) ∧
    D1Route.sentinelAbortMass law GoodKey = 0 ∧ Close actual sim (D n r) ∧
    Close (actual.map (history g (openings g (walletOfAir g menu))))
      (sim.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 := by
  intro F actual sim
  have bound : BoundEntries g R E := (entriesOfAir g R unused (recoverAll g batch menu)).choose_spec.1
  have risk := routed g R (poolHistory g R E p reg) E law checks binding ideal
  obtain ⟨snd,_,both,rest⟩ := secureD1Adaptive g R (poolHistory g R E p reg) E law (walletOfAir g menu) A
    bound complete a b risk hsupp cap
  have same : (fun x v => unsound g R E x v ∨ joint g R (poolHistory g R E p reg) E x v) = joint g R (poolHistory g R E p reg) E :=
    funext fun x => funext fun v => propext (inclusive g R E (poolHistory g R E p reg) bound x v)
  rw [same]
  exact ⟨snd,both,rest⟩

#print axioms recovered
#print axioms recovered_default
#print axioms adaptiveOfAir
end V2Model.B3
