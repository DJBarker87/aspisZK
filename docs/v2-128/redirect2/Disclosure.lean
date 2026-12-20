import OwnerGame

noncomputable section
namespace V2.Redirect2
open V2.Redirect V2.Campaign V2.SimSound V2.Cost2 V2.Sound.Geom
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- All three functions are constructed from the public challenge before
running the adaptive client. The simulator supplies the full responses. -/
structure Plan (I V : Type) (n Q k : ℕ) where
  family : I → PublicPayment
  client : Client I V n Q
  submit : View I → Fin k → Offer

variable {I V : Type} {h m n Q k : ℕ} (d : Schedule h m)
  (build : Public h m → Plan I V n Q k)
local notation "μ" => simWorldLaw v2EquivF_comp n Q
local notation "P" x:max => build (publish d x)

def algorithm (p : Public h m) (sw : Tape n Q) : Answers k :=
  candidates (build p).family (build p).client (build p).submit sw

def batchSteps (p : Public h m) (sw : Tape n Q) : ℕ :=
  let b := build p
  (runBatch (sim b.family b.client sw).tr_pure_final (b.submit (seen b.family b.client sw))).cost.total

/-- Every slot is charged, including rejected offers on tapes where the
simulator fails. The length invariant does not require successful extraction. -/
theorem allSlots (p : Public h m) (sw : Tape n Q) :
    batchSteps build p sw ≤ 5912 * (Q + 1124*n) + 99014419355*k := by
  let b := build p
  have len : (sim b.family b.client sw).tr_pure_final.length = Q + 1124*n :=
    (execSim_invariants v2EquivF_comp b.family b.client sw.1 sw.2).final_len
  exact (runCost _ _).trans_eq (by rw [len])

variable (meter : Meter h m k (Tape n Q)) (U : ℕ)

/-- External obligation for the public reduction, including candidate
comparison, generation of the challenge and all work outside runBatch. -/
def accounted :=
  meter d μ (algorithm build) (fun p sw => U + batchSteps build p sw)

theorem chargedAll (paid : accounted d build meter U) :
    within meter d μ (algorithm build) (work n Q k U) := by
  refine ⟨_, paid, fun p sw => ?_⟩
  unfold work
  rw [add_assoc]
  exact Nat.add_le_add_left (allSlots build p sw) U

def covers :=
  ∀ (x : Keys h) (j : I), ∃ l, ((P x).family j).data.nullifier = nf (input d x l)

theorem covers_of_openings (w : ∀ x, HonestData (P x).family)
    (link : ∀ x j, ∃ l, opening (w x j).2.1.val = input d x l) :
    covers d build := by
  intro x j
  obtain ⟨l, eq⟩ := link x j
  have honest : nf (opening (w x j).2.1.val) = ((P x).family j).data.nullifier :=
    opened (s := ((P x).family j).data.toStatement) (D := (w x j).1) (w x j).2.1.property
  exact ⟨l, honest.symm.trans (congrArg nf eq)⟩

def wins (x : Keys h) (sw : Tape n Q) :=
  guessed x (algorithm build (publish d x) sw) ∨ clash d x (algorithm build (publish d x) sw)

def W (x : Keys h) := hit (P x).family (P x).client (P x).submit

theorem hit_game (links : covers d build) (x : Keys h) (sw : Tape n Q)
    (found : W d build x sw) : wins d build x sw := by
  obtain ⟨j, _, i, y, out, same⟩ := found
  obtain ⟨l, tag⟩ := links x j
  by_cases eq : y = input d x l
  · exact .inl ⟨i, y, out, d.idx l, (congrArg keyPart eq).trans (keyPart_input d x l)⟩
  · exact .inr ⟨i, y, out, l, eq, same.trans tag⟩

theorem diverted_game (links : covers d build) (x : Keys h) (sw : Tape n Q)
    (success : diverted (P x).family (P x).client (P x).submit (target (P x).family) sw) :
    wins d build x sw :=
  hit_game d build links x sw (diverted_hit _ _ _ sw success)

theorem no_remainder (links : covers d build) (x : Keys h) :
    remainder (P x).family (P x).client (P x).submit (target (P x).family) (wins d build x) = 0 := by
  have eq : (fun sw => diverted (P x).family (P x).client (P x).submit (target (P x).family) sw ∧
      ¬ wins d build x sw) = (fun _ => False) :=
    funext fun sw => propext ⟨fun h => h.2 (diverted_game d build links x sw h.1), False.elim⟩
  unfold remainder
  rw [eq]
  simp [V2.Campaign.mass, yes, PMF.map_apply]

theorem opening_probability (links : covers d build) (paid : accounted d build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    avg (fun x => mass μ (W d build x)) ≤ openingBound (work n Q k U) h m := by
  have cost := chargedAll d build meter U paid
  refine le_min ?_ ?_
  · exact (avg_mono (fun x => show mass μ (W d build x) ≤ 1 from yes_le_one _)).trans_eq
      (avg_const 1)
  · refine le_trans ?_ (add_le_add (pre _ _ _ _ cost) (cr _ _ _ _ cost))
    rw [← avg_add]
    exact avg_mono fun x => splitMass μ _ _ _ (hit_game d build links x)

#print axioms allSlots
#print axioms chargedAll
#print axioms covers_of_openings
#print axioms hit_game
#print axioms diverted_game
#print axioms no_remainder
#print axioms opening_probability
end V2.Redirect2
