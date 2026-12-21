import privd1.Paths

noncomputable section
namespace V2Model.PrivD1
open D1Route Redirect3 FG V2.Redirect2 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k : ℕ} {I V : Type} (g : Game d1 I V h n r k)
  (W : D1Route.Wallet g) (μ : PMF (Keys h))

local notation "G" => good g W
local notation "δ" => sentinelAbortMass μ G

/-- Extra coordinates for comparing the joint laws. The dialogue itself
receives only the disclosures specified by the game. -/
def requests (read : Keys h → I → Salts) :
    Keys h × Outcome I V → List (I × Disclosure × Salts)
  | (_, .sentinelAbort) => []
  | (x, .run out) => out.2.1.reverse.map fun i => (i,answer g x i,read x i)

def readCells (x : Keys h) : I → Salts :=
  if hx : G x then cells g W x hx else salts g x

theorem readCells_eq : readCells g W = salts g := by
  funext x i
  unfold readCells
  split
  · exact fromTrace g W x _ i
  · rfl

/-- Retain the oracle log, requests, client output and keys in both laws. -/
def history (read : Keys h → I → Salts) (p : PMF (Keys h × Outcome I V)) :=
  p.map fun z => (z,requests g read z)

theorem histories {p q : PMF (Keys h × Outcome I V)} {b : ℝ} (c : Close p q b) :
    Close (history g (readCells g W) p) (history g (salts g) q) b := by
  rw [readCells_eq]
  exact V2.SimSound3.Close.map c _

/-- No assumptions on the probability of a sentinel failure. Even a menu
which always fails has identical real and matched transcripts. -/
theorem allKeys :
    V2.Campaign.mass (run g W μ) isAbort = δ ∧
    Close (history g (readCells g W) (run g W μ))
      (history g (salts g) (matched g W μ)) ((1-δ) * D n r) ∧
    Close (history g (readCells g W) (run g W μ))
      (history g (salts g) (alwaysRun g μ)) (δ + (1-δ) * D n r) := by
  obtain ⟨matchedBound,alwaysBound⟩ := unconditional g W μ
  rw [add_comm δ]
  exact ⟨(refusalTest g W μ).1,histories g W matchedBound,histories g W alwaysBound⟩

theorem noRefusal (none : δ = 0) :
    Close (run g W μ) (alwaysRun g μ) (D n r) := by
  simpa only [none,sub_zero,one_mul,add_zero] using (unconditional g W μ).2

/-- The query ceiling follows from the recorded caller work. The posterior
is defined by the original preflight, independent of client choices. -/
theorem campaign {Q : ℕ} (a : Meter g W μ Q) (budget : Q ≤ 2^96) :
    let ν := posterior μ G (passOfMeter g W μ a)
    let E := D (2^20) (2^96)
    δ < 1 ∧ D n r ≤ E ∧
    (620900 / 10^45 < E ∧ E < 620901 / 10^45 ∧ E < 1 / (2:ℝ)^130) ∧
    Close (run g W ν) (matched g W ν) (D n r) ∧
    Close (history g (readCells g W) (run g W ν))
      (history g (salts g) (matched g W ν)) (D n r) ∧
    Close (run g W μ) (matched g W μ) ((1-δ) * E) ∧
    Close (run g W μ) (alwaysRun g μ) (δ + (1-δ) * E) := by
  intro ν E
  have pos := passOfMeter g W μ a
  obtain ⟨le,enc⟩ := ceiling g.limit ((reads g W μ a).trans budget)
  have scale := mul_le_mul_of_nonneg_left le (sub_pos.mpr pos).le
  have pass := (conditional g W μ pos).2.2.1
  obtain ⟨matchedBound,alwaysBound⟩ := unconditional g W μ
  refine ⟨pos,le,enc,pass,histories g W pass,matchedBound.mono scale,alwaysBound.mono ?_⟩
  rw [add_comm δ]
  exact add_le_add scale le_rfl

#print axioms readCells_eq
#print axioms histories
#print axioms allKeys
#print axioms noRefusal
#print axioms campaign
#print axioms V2.MultiRho3.runningPrivacy
#print axioms V2.MultiRho3.traceOrderLaw
#print axioms V2.Sound.IOP.Payment.Pin3.maskAt
#print axioms V2.Sound.IOP.Payment.Pin3.sameEdges
#print axioms V2.ZK3.Concrete.activeSize
#print axioms V2.ZK3.Concrete.inactiveSize
#print axioms V2.ZK3.Concrete.sizeFree
#print axioms V2Model.liveMasksD1
#print axioms V2Model.privacyD1_96
#check @campaign
end V2Model.PrivD1
