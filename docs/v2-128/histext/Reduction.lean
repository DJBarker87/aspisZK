import histext.Ledger
import histext.Adaptive
import histext.Routing

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Cost2 V2.Redirect Settlement Together

variable {I V : Type} {h n r k Q : ℕ} (g : Game d1 I V h n r k)
    (R : Recovery g) (E : SpendsB3 g R) (j : Journal g R E)
    (report : Sample h n r → Claim)
local notation "H" => Journal.history j

/-- The supporting tape must also explain every anchor in the journal. -/
def failure (x : Keys h) (v : View I) :=
  win g x v ∨ (altered g x v ∧ ¬ conflict g x v) ∨
  ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    let z := (x,sw)
    let L := (H).ledger z
    view g R z = v ∧ R.ok x sw ∧ LedgerValidB3 d1 L ∧ conserved L ∧
    authenticated (j.actions z) ∧ ¬ repeatedB3 L ∧ intact g R H E z ∧
    ¬ spentTwice L ∧ ¬ reported L (report z) ∧
    ∀ i, let a := (plan g x).submit v i
         g.accept v.1 a → ∃ hv : V2.Sound.IOP.Payment.validate a.pay = some a.pay.toStatement,
           let e := E.extractB3 z i
           e ∈ L.spends ∧ e.pub = publicPaymentOfValidated _ _ hv ∧ Spend e.pub e.wit

theorem includes (x : Keys h) (v : View I) (old : Together.bad g R H E report x v) :
    failure g R E j report x v := by
  refine old.imp_right (Or.imp_right fun no good => ?_)
  obtain ⟨sw,hs,eq,ok,live,bal,_,nr,safe,once,pair,all⟩ := good
  apply no
  refine ⟨sw,hs,eq,ok,live,bal,nr,safe,once,pair,?_⟩
  intro i a acc
  obtain ⟨hv,_,rest⟩ := all i acc
  exact ⟨hv,rest⟩

def hits (z : Sample h n r) :=
  losses g R H E report z ∨ breaks (j.actions z)

theorem reduce (reg : Complete g R H) (bound : BoundEntries g R E)
    (x : Keys h) (sw : Live.Tape n r) (hs : sw ∈ (simWorldLaw v2EquivF_comp n r).support)
    (bad : failure g R E j report x (view g R (x,sw))) (ok : R.ok x sw) :
    hits g R E j report (x,sw) := by
  let z := (x,sw)
  by_cases auth : authenticated (j.actions z)
  · left
    by_cases red : win g x (view g R z)
    · exact .inl (.inl (classifyB3 g R H z ok red))
    have live := (H).valid z ok
    by_cases repeated : repeatedB3 ((H).ledger z)
    · exact .inl (.inl (.inr (.inr (extractB3 live repeated))))
    by_cases twice : spentTwice ((H).ledger z)
    · exact .inr (.inr (settlementHit live twice))
    by_cases hit : reported ((H).ledger z) (report z)
    · exact .inr (.inl (claimHit repeated hit))
    by_cases theft : theftB3 g R H E z
    · exact .inl (.inr ((consumptionB3 g R H E z ok theft).resolve_left red))
    exfalso
    rcases bad.resolve_left red with ⟨changed,agree⟩ | no
    · exact (alternatives g x _ changed).elim red agree
    apply no
    refine ⟨sw,hs,rfl,ok,live,balance live,auth,repeated,?_,twice,hit,?_⟩
    · intro i a e acc c hc keyIndex own same
      obtain ⟨b,hb,orig,key,salt⟩ := reg z ok c hc keyIndex own
      by_contra denied
      have unauth : ¬ authorised g x (view g R z) b a := by
        rintro ⟨l,hl,eq,bytes⟩
        exact denied ⟨l,hl,eq.trans orig,bytes⟩
      rcases same with cm | nfEq
      · have own' : c.owner = owner (x b.key) := by rw [key]; exact own
        exact theft ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
      · exact red ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩
    · intro i a acc
      obtain ⟨hv,he⟩ := bound z ok i acc
      exact ⟨hv,j.settled z ok i acc,he,(E.correct z ok i acc).2⟩
  · exact .inr (campaign _ (j.order z ok) auth)

variable (law : PMF (Keys h)) (dist : Keys h → PMF (Live.CampaignOut I V))
local notation "μ" => Live.simTapeJoint law n r

theorem soundness (sim : SimulationB3 g R law dist Q) (entries : BoundEntries g R E) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (unsound g R E)) ≤
      min 1 (error n Q) := by
  refine le_min (yes_le_one _) ?_
  have t := transferB3 g R law dist sim (unsound g R E) (fun _ => False) (by
    intro x sw hs fail ok
    refine fail ⟨sw,hs,rfl,ok,?_⟩
    intro i a acc
    obtain ⟨hv,eq⟩ := entries (x,sw) ok i acc
    exact ⟨hv,eq,(E.correct (x,sw) ok i acc).2⟩)
  simpa [V2.Campaign.mass,V2.ZK.yes,PMF.map_apply] using t

theorem union {Ω : Type} (p : PMF Ω) (a b : Ω → Prop) :
    mass p (fun z => a z ∨ b z) ≤ mass p a + mass p b :=
  splitMass p _ a b (fun _ e => e)

theorem total (sim : SimulationB3 g R law dist Q) (reg : Complete g R H)
    (bound : BoundEntries g R E) {c : Costs} {t m : ℕ} {gap hist : ℝ}
    (keys : mass μ (ownerHit g R) ≤ keyCost (h+5*m) h k t 6 + gap)
    (serial : mass μ (nfHit g R) ≤ c.serial (t+4))
    (salt : mass μ (saltHitB3 g R H) ≤ c.salt (t+6))
    (opening : mass μ (bindingHitB3 g R H E) ≤ c.opening (t+6))
    (claim : mass μ (fun z => NullifierHashCR_24 (report z).pair) ≤ c.serial (t+4))
    (spent : mass μ (success (scan g R H) Opening.collide) ≤ c.opening (t+6))
    (tree : mass μ (breaks ∘ j.actions) ≤ hist) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (failure g R E j report)) ≤
      min 1 (error n Q + keyCost (h+5*m) h k t 6 + searches c t + gap + hist) := by
  refine le_min (yes_le_one _) ?_
  have tr := transferB3 g R law dist sim (failure g R E j report) (hits g R E j report)
    (reduce g R E j report reg bound)
  have first := (union μ (ownerHit g R) _).trans (add_le_add keys
    ((union μ (nfHit g R) (saltHitB3 g R H)).trans (add_le_add serial salt)))
  have left := (union μ (gamesB3 g R H) (bindingHitB3 g R H E)).trans
    (add_le_add first opening)
  have right := (union μ (fun z => NullifierHashCR_24 (report z).pair)
    (success (scan g R H) Opening.collide)).trans (add_le_add claim spent)
  have rest := (union μ (extendedB3 g R H E) _).trans (add_le_add left right)
  refine (tr.trans (add_le_add le_rfl ((union μ (losses g R H E report)
    (breaks ∘ j.actions)).trans (add_le_add rest tree)))).trans_eq ?_
  unfold searches
  ring

#print axioms includes
#print axioms reduce
#print axioms soundness
#print axioms total
end V2Model.B3.Hist
