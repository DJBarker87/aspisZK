import AspisRRBlitzGlueHidden
import AspisRRRealSwap

set_option autoImplicit false
namespace AspisRR.BlitzB3fix.Leak
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSwap AspisRR.RealComposition

/-- A total toy base; no payment/security claim is made for its trivial relation. -/
def base : Provider Unit Unit Unit Unit Unit Nat Nat Unit Unit Unit Nat Unit Unit where
  publicOf := fun _ _ _ => ()
  allowed := fun _ _ => True
  allowedDecidable := fun _ _ => isTrue trivial
  wellFormed := fun _ => True
  relation := fun _ _ => True
  relationDecidable := fun _ _ => isTrue trivial
  fixedFamily := fun _ _ => True
  witnessFor := fun _ _ _ => ()
  witnessFromFamily := fun _ _ _ _ => trivial
  allowedWellFormed := fun _ _ _ _ => trivial
  allowedWitness := fun _ _ _ _ => trivial
  witnessValid := fun _ _ => True
  allocationTotal := fun _ _ => True
  witnessValid_added := fun _ _ _ _ => trivial
  allocation_total_added := fun _ _ _ => trivial
  observeRead := fun _ _ _ => ()
  simObserveRead := fun _ _ _ => ()
  initial := ()
  simInitial := ()
  sampler := fun _ _ _ _ _ _ => .done ((), ())
  code := fun _ _ _ _ _ _ _ _ => .done (some (), ())
  simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done (some (), ())⟩
  publicationStatement := fun _ => ()
  cost := fun _ => ⟨0, 2⟩
  charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 2⟩

/-- Read two coin-dependent children, then patch a function of their answers.
The persistent store and publication are both Unit. -/
def provider : ProgProvider Unit Unit Unit Unit Unit Nat Nat Unit Unit Unit Nat Unit Unit where
  base := base
  simulateP := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ seed =>
    .ask (2 * seed) (fun a => .ask (2 * seed + 1) (fun b =>
      .done ((some (), [(a + b + 1, 0)]), ())))⟩
  exposed := fun _ => []

/-- The attacker uses the two most recent addresses, and the fixed oracle H. -/
def recover (H : Nat → Nat) (v : Vis Unit Unit Nat Nat) : List Nat :=
  match v.2.2.reads with
  | (q₂, _) :: (q₁, _) :: _ => [H q₁ + H q₂ + 1]
  | _ => []

theorem recover_length (H : Nat → Nat) (v : Vis Unit Unit Nat Nat) : (recover H v).length ≤ 1 := by
  unfold recover
  split <;> simp

/-- The hybrid view DOES contain the current call's own simulator reads. -/
theorem history_hit (i : Nat) (σ : Nat × Nat) :
    hidHit provider i () () () () id OracleState.empty false (recover id) σ := by
  simp [hidHit, preTrace, provider, plift, embed, lift, PTrace.bind, PTrace.runFrom,
    OracleState.empty, effective, findPatch, shownB, install, recover]

/-- Refutation works for every coin law, not merely a deterministic coin pair. -/
theorem raw_fresh_forces_one (slaw : Nat → Law (Nat × Nat)) (eps delta : ℚ)
    (h : AspisRR.BlitzGlue.Hidden.PatchFresh provider slaw eps delta) : 1 ≤ eps + delta := by
  have hp := h 0 () () () () id OracleState.empty false 1 (recover id) (recover_length id)
  have hm : (slaw 0).mass (hidHit provider 0 () () () () id OracleState.empty false (recover id)) = 1 := by
    rw [mass_congr _ _ (fun _ => True) (fun σ => iff_true_intro (history_hit 0 σ)), mass_true]
  rw [hm] at hp
  simpa using hp

theorem raw_fresh_impossible (slaw : Nat → Law (Nat × Nat)) (eps delta : ℚ) (hsmall : eps + delta < 1) :
    ¬ AspisRR.BlitzGlue.Hidden.PatchFresh provider slaw eps delta :=
  fun h => (not_le_of_gt hsmall) (raw_fresh_forces_one slaw eps delta h)

#check @history_hit
#check @raw_fresh_forces_one
#check @raw_fresh_impossible
#print axioms history_hit
#print axioms raw_fresh_forces_one
#print axioms raw_fresh_impossible
end AspisRR.BlitzB3fix.Leak
