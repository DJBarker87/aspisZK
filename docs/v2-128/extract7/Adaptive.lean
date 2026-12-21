import extract7.Routing

noncomputable section
namespace V2Model.Extract7
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V O : Type} {h n r k m t L : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)
    {c : Reader m h O} (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)

local notation "G" => Hist.extended g send
local notation "R" => recovery G (batch G P valid)
local notation "Y" => answers G R

abbrev Packet (k : ℕ) := Exchange.Trace × (Fin k → Offer)

def packet (x : Keys h) (w : Live.Tape n r) : Packet k :=
  let b := plan G x
  (P.trace b w,b.submit (P.observe b w))

def read (p : Packet k) : Answers k :=
  fun i => ((Pin3.runBatch p.1 p.2).val i).map V2.Redirect.opening

/-- The public reader runs even on rejected offers and unready tapes. -/
theorem perView (x : Keys h) (w : Live.Tape n r) :
    Y (x,w) = read (packet g send P x w) := rfl

def predicted (y : Accounts h) (a : Packet k) : Prop :=
  ∀ i d, candidates (read a) i = some d →
    ∀ π : Oracle, ∃ j, (draw path guess (π,y)).2 j = some d

/-- Count distinct inputs to the solver for which the reader can omit a candidate.
Neither membership test compares a candidate with the target key. -/
def residual (w : Live.Tape n r) : Finset (Packet k) :=
  (Finset.univ.filter fun x : Keys h => GoodKey x ∧
    ¬ predicted path guess (projKeys x) (packet g send P x w)).image
      (fun x => packet g send P x w)

def width : ℕ :=
  (Finset.range (Fintype.card (Keys h) + 1)).filter
    (fun l => ∃ w, (residual g send P path guess w).card = l) |>.sup id

theorem size (w : Live.Tape n r) :
    (residual g send P path guess w).card ≤ width g send P path guess := by
  have le : (residual g send P path guess w).card ≤ Fintype.card (Keys h) :=
    Finset.card_image_le.trans (Finset.card_le_univ _)
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le),w,rfl⟩)

theorem coverOfSize (bound : ∀ w, (residual g send P path guess w).card ≤ L) :
    Covers path guess Y L := by
  intro w
  let S := residual g send P path guess w
  let e := S.equivFin
  refine ⟨fun l => if hl : l.val < S.card then
    candidates (read (e.symm ⟨l.val,hl⟩).val) else fun _ => none,?_⟩
  intro x good i d hit
  rw [perView] at hit
  by_cases ok : predicted path guess (projKeys x) (packet g send P x w)
  · exact Or.inl (ok i d hit)
  right
  let a : S := ⟨packet g send P x w,Finset.mem_image.mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,ok⟩,rfl⟩⟩
  refine ⟨Fin.castLE (bound w) (e a),i,?_⟩
  simp only [Fin.val_castLE,dite_eq_left (e a).isLt]
  change candidates (read (e.symm (e a)).val) i = _
  rw [Equiv.symm_apply_apply]
  exact hit

/-- No condition on the information in start, the disclosures or the oracle replies. -/
def adaptive (meter : Budget c t k) :
    Route (Live.simTapeJoint (keys h) n r) Y Unit O m t
      (gap h k (width g send P path guess)) :=
  route path guess _ meter (coverOfSize g send P valid path guess (size g send P path guess))

def budget (Q u n k : ℕ) := Q + (u + Joint3.workExt (Q + 1124*n) k n)

theorem owner [NeZero h] {Q u : ℕ} (meter : Budget c (budget Q u n k) k) :
    mass (Live.simTapeJoint (keys h) n r) (fun z => guessed z.1 (Y z)) ≤
      keyCost (h+5*m) h k (budget Q u n k) 6 + gap h k (width g send P path guess) :=
  charge _ _ (adaptive g send P valid path guess meter)

/-- A history can retain b alternatives at each of r oracle calls, a at each
wallet reply and s at submission. Decode the entire solver input from that record. -/
theorem historyBound {a b s : ℕ}
    (decode : Live.Tape n r → ((Fin r → Fin b) × (Fin n → Fin a) × Fin s) → Packet k)
    (records : ∀ x w, GoodKey x → ∃ j, packet g send P x w = decode w j) :
    width g send P path guess ≤ b^r * (a^n * s) := by
  apply Finset.sup_le
  intro l hl
  obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hl).2
  have sub : residual g send P path guess w ⊆ Finset.univ.image (decode w) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj⟩ := records x w (Finset.mem_filter.mp hx).2.1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
  change l ≤ _
  rw [← hw]
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  simp

#print axioms perView
#print axioms adaptive
#print axioms owner
#print axioms historyBound
end V2Model.Extract7
