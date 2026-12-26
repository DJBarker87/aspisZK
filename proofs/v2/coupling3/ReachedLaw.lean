import MaskPayment

noncomputable section
namespace V2.Coupling.Mask
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ZK3.Hybrid.Lazy
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

structure Request where
  oracle : MultiRho3.Hash
  input : Forest.Derivation.Public
  master : Digest
  attempt : Fin 8

def readRequest (a : Request) :=
  translated a.oracle 21345 (start (Universal.legacySeed a.oracle a.input a.master a.attempt))

def routed (e : Fin orderF ≃ F) (a : Request) :=
  let d := a.oracle (List.ofFn a.input.bytes)
  let w := MultiRho3.permSeed MultiRho3.aligned e a.input d a.oracle a.master
  Result.ok (MultiRho3.collect 21345 (Forest.tapes (w.expansion a.attempt)).1)

variable {Ω V : Type} (e : Fin orderF ≃ F) (μ : PMF Ω) (view : Ω → V)
  (next : Ω → Option Request)

/-- A request can depend on the entire shared table. Keep the surrounding
view and the absence of a request in the joint law. -/
theorem joint :
    μ.map (fun x => (view x, (next x).map readRequest)) =
      μ.map (fun x => (view x, (next x).map (routed e))) := by
  have step : readRequest = routed e := funext fun a =>
    payment a.oracle a.input a.master a.attempt e
  rw [step]

theorem eventDistance (event : V × Option (Result (Option (Fin 21345 → M))) → Prop) :
    |(μ.map (fun x => event (view x, (next x).map readRequest)) True).toReal -
      (μ.map (fun x => event (view x, (next x).map (routed e))) True).toReal| = 0 := by
  have step : readRequest = routed e := funext fun a =>
    payment a.oracle a.input a.master a.attempt e
  rw [step,sub_self,abs_zero]

def tape (a : Request) :=
  let d := a.oracle (List.ofFn a.input.bytes)
  pairs a.oracle (MultiRho3.expandSeed a.oracle a.input d a.master (a.attempt,0))

theorem direct (a : Request) :
    readRequest a = .ok (Route.consecutive 21345 (Route.flatten (tape a))) := by
  let key := MultiRho3.expandSeed a.oracle a.input (a.oracle (List.ofFn a.input.bytes))
    a.master (a.attempt,0)
  change translated a.oracle 21345 (start (block key)) = _
  rw [reads _ key 21345 _ 0 (initial _ _) (by decide)]
  have eq : rest a.oracle key 0 = Route.flatten (tape a) := by
    funext j
    rw [rest,Nat.zero_add]
    rfl
  rw [eq]

theorem transfer (n : ℕ) (X : Ω → Fin n → PrivateDraws.Pair)
    (f : Ω → Result (Option (Fin n → M)))
    (eq : ∀ x, f x = .ok (Route.consecutive n (Route.flatten (X x))))
    (h : μ.map X = ZK3.uniformOfFintype (Fin n → PrivateDraws.Pair)) :
    μ.map f = μ.map (fun x => Result.ok (MultiRho3.collect n (X x))) := by
  have law := Route.exactLaw n
  rw [← h,PMF.map_comp,PMF.map_comp] at law
  have lift := congrArg (fun z => PMF.map Result.ok z) law
  rw [PMF.map_comp,PMF.map_comp] at lift
  refine Eq.trans ?_ lift
  exact congrArg (fun g => μ.map g) (funext eq)

/-- The input distribution is arbitrary except for the marginal of the
legacy counter replies. No assumption on the other expansions is needed. -/
theorem fresh (request : Ω → Request)
    (h : μ.map (tape ∘ request) = ZK3.uniformOfFintype (Fin 21345 → PrivateDraws.Pair)) :
    μ.map (readRequest ∘ request) =
      μ.map (fun x => Result.ok (MultiRho3.collect 21345 (tape (request x)))) :=
  transfer μ 21345 (tape ∘ request) (readRequest ∘ request) (fun x => direct (request x)) h

#print axioms fresh
#print axioms joint
#print axioms eventDistance
end V2.Coupling.Mask
