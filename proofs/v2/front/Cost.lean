import front.Assemble
import front.Sha

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}

open V2.Cost2.Security
open V2Model.D1Route.Campaign

/-- A single invocation consumes the target table prepared by runFront. -/
def invoke (f : Step h k α) (a : Prepared h k) : Option α × Work.Receipt k :=
  let r := a.receipt
  let t := eval (f r.data a.targets)
  (if r.data.enabled then t.1 else none,
    ⟨r.caller,r.sim ++ r.setup ++ calls k t.2,r.batch⟩)

def ceiling (n h k D T L P : ℕ) :=
  2972*n + h + 10*L + 3*D + P + 57*k + 2*(T+k) + 3*(k+T)

variable [Fintype I] {Q D T L P : ℕ} (g : Game d1 I V h n r k) (W : Wallet g)
    (p : Pin.Pool g) (s : Source h I) (law : PMF (Keys h))
local notation "Z" => Redirect3.Sample h n r
local notation "R" => recovery g W
local notation "μ" => Live.simTapeJoint law n r
local notation "u" => ceiling n h k D T L P

def actual (f : Step h k α) (z : Z) := invoke f (runFront g W p s z)

/-- The execution relation has no argument for a front, frame or program
producing a frame. The five games below fix the search as well. -/
def runs (f : Step h k α) : Runs Z α k :=
  fun dist out log => dist = μ ∧ ∀ z, actual g W p s f z = (out z,log z)

structure Sizes (Q D T L P : ℕ) : Prop where
  caller : ∀ z, Work.charge (reader g W z) ≤ Q
  menu : Fintype.card I ≤ L
  deposits : ∀ z, (frame g W p z).ledger.deposits.length ≤ D
  prefixes : ∀ z, prefixWork g W p z ≤ P
  targets : ∀ z, (frame g W p z).wanted.length ≤ T
  slots : ∀ z, (frame g W p z).ledger.spends.length ≤ k + T

def result (f : Step h k α) (z : Z) := (eval (execute f (frame g W p z))).1

theorem exact_run (ok : Agree g W s) (f : Step h k α) (z : Z) :
    let a := actual g W p s f z
    let b := frame g W p z
    a.1 = result g W p f z ∧ a.2.caller = reader g W z ∧
    Work.charge a.2.extra + Work.charge a.2.batch + pathWork b =
      Work.charge (simulated g z) + setup g W p z + 57*k + (eval (execute f b)).2 := by
  simp only [actual,front_eq g W p s ok,expected,invoke,result,eval_execute,charge_append,price_calls,
    show (frame g W p z).keys = z.1 from rfl, true_and]
  omega

theorem shared (ok : Agree g W s) (f : Step h k α) (z : Z) :
    let b := plan g z.1
    let sim := Live.sim b.family b.client z.2
    let tr := (actual g W p s f z).2.caller.filterMap Work.requestOf
    tr = sim.tr_ask ∧ tr.length = r ∧ TraceEmbed sim.P_tx tr sim.tr_pure_mid ∧
      sim.tr_pure_final.drop (r+1124*n - sim.tr_pure_mid.length) = sim.tr_pure_mid := by
  intro b sim tr
  have eq : tr = sim.tr_ask := by
    unfold tr
    rw [(exact_run g W p s ok f z).2.1,reader,replay]
    rfl
  have inv := execSim_invariants v2EquivF_comp b.family b.client z.2.1 z.2.2
  rw [eq]
  exact ⟨rfl,inv.ask_len,inv.embed,inv.final_drop⟩

theorem lower (ok : Agree g W s) (f : Step h k α) (z : Z) :
    h + 10 * Fintype.card I + 57*k ≤ (actual g W p s f z).2.total := by
  simp only [actual,front_eq g W p s ok,expected,invoke,Work.Receipt.total,charge_append,
    price_calls,setup]
  omega

theorem costed (ok : Agree g W s) (size : Sizes g W p Q D T L P)
    (f : Step h k α) (out : Z → Option α)
    (correct : ∀ z, result g W p f z = out z)
    (bound : ∀ z, let b := frame g W p z
      (eval (execute f b)).2 ≤ pathWork b + 2*(T+k) + 3*(k+T)) :
    Costed (runs g W p s law f) μ out Q u := by
  refine ⟨fun z => (actual g W p s f z).2,⟨rfl,fun z => ?_⟩,fun z => ?_⟩
  · exact Prod.ext ((exact_run g W p s ok f z).1.trans (correct z)) rfl
  · obtain ⟨_,eq,extra⟩ := exact_run g W p s ok f z
    refine ⟨eq.symm ▸ size.caller z,?_⟩
    have sim : Work.charge (simulated g z) ≤ 2972*n := sha (plan g z.1) z.2
    have menu := size.menu
    have deps := size.deposits z
    have paths := size.prefixes z
    have search := bound z
    unfold setup at extra
    dsimp only [ceiling]
    omega

variable (reg : Registry g W p)
local notation "H" => history g W p reg
local notation "E" => spends g W

def checked {curve : ℕ → ℚ} (ok : Agree g W s) (size : Sizes g W p Q D T L P)
    (salts : CR (runs g W p s law saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (runs g W p s law nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (runs g W p s law bindStep) Opening.collide 6 (inRange curve))
    (range : Q+u+6 < 2^128) : Checks g W p reg law Q u curve where
  salt := runs g W p s law saltStep
  null := runs g W p s law nullStep
  binding := runs g W p s law bindStep
  salts := salts
  serials := serials
  secure := binding
  range := range
  saltCalls := by
    apply costed g W p s law ok size
    · intro z; rw [result,salt_exact g W p reg]
    · intro z; simp only [salt_exact g W p reg]; omega
  nullCalls := by
    apply costed g W p s law ok size
    · intro z; rw [result,null_exact]
    · intro z
      have len : (targets g z.1 (view g R z)).length ≤ T := size.targets z
      have fil := List.length_filterMap_le (answers g R z) (List.finRange k)
      rw [List.length_finRange] at fil
      simp only [null_exact,inputs,List.length_append,List.length_map]
      omega
  bindingCalls := by
    apply costed g W p s law ok size
    · intro z; rw [result,bind_exact g W p reg]
    · intro z
      have len : (targets g z.1 (view g R z)).length ≤ T := size.targets z
      have sel := targetOpenings_length_le g R H z
      simp only [bind_exact g W p reg]
      omega

#print axioms exact_run
#print axioms shared
#print axioms lower
#print axioms costed
#print axioms checked
end V2Model.D1Route.Concrete
