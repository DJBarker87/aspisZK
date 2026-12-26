import extract8.Accepted

/- Adapted from redirect3/Reduction and histext/Reduction. Only the
fresh branch of the nullifier argument needs the account comparison.
The collision search still sees its original, unfiltered input. -/
noncomputable section
namespace V2Model.Extract8.Campaign
open V2Model.B3 V2Model.B3.Hist V2.Sound.RO.Exchange.Strict.Run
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

def selectedKey (z : Sample h n r) :=
  ∃ i, (R.ok z.1 z.2 ∧ g.accept (view g R z).1 (offered g R z i) ∧
    Live.fresh (plan g z.1).family (view g R z) (offered g R z i)) ∧
    ∃ a, answers g R z i = some a ∧ ∃ l, keyPart a = z.1 l

def problems (z : Sample h n r) :=
  selectedKey g R z ∨ nfHit g R z ∨ saltHitB3 g R H z

theorem classify (z : Sample h n r) (ok : R.ok z.1 z.2)
    (bad : win g z.1 (view g R z)) : problems g R E j z := by
  let x := z.1
  let v := view g R z
  let p := plan g x
  obtain ⟨i,acc,b,hb,eq,unauth⟩ := bad
  let a := p.submit v i
  have mem (d) (hd : d ∈ targets g x v) : d.input d1 x ∈ inputs g R z :=
    List.mem_append_left _ (List.mem_map_of_mem hd)
  by_cases fresh : Live.fresh p.family v a
  · obtain ⟨y,got,op⟩ := R.opened x z.2 ok i acc fresh
    by_cases same : y = b.input d1 x
    · exact .inl ⟨i,⟨ok,acc,fresh⟩,y,got,b.key,by rw [same]; exact keyPart_joinInput (x b.key) (b.path.salt d1 x)⟩
    · have hy : y ∈ inputs g R z := List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨i,List.mem_finRange _,got⟩)
      exact .inr (.inl (findCollision hy (mem b hb) same (op.trans eq)))
  · unfold Live.fresh at fresh
    push Not at fresh
    obtain ⟨j,hj,bytes⟩ := fresh
    let d := g.spend x j
    have hd : d ∈ targets g x v := List.mem_append_left _ (List.mem_map_of_mem hj)
    have serial : a.pay.nullifier = (g.wallet x j).data.nullifier :=
      Classical.byContradiction fun ne => publicBytes_ne_of_nullifier_ne ne bytes
    by_cases same : d.input d1 x = b.input d1 x
    · obtain ⟨u,hu,ou,su,_⟩ := (H).registered z ok d hd
      obtain ⟨w,hw,ow,sw,_⟩ := (H).registered z ok b hb
      have diff : u.origin ≠ w.origin := fun e =>
        unauth ⟨j,hj,ou.symm.trans (e.trans ow),bytes⟩
      have ss := (joinInput_injective same).2
      exact .inr (.inr (extractB3 ((H).valid z ok)
        ⟨u,hu,w,hw,diff,su.trans (ss.trans sw.symm)⟩))
    · exact .inr (.inl (findCollision (mem d hd) (mem b hb) same
        ((g.serial x j).trans (serial.symm.trans eq))))

def lossesHere (z : Sample h n r) :=
  (problems g R E j z ∨ bindingHitB3 g R H E z) ∨
    NullifierHashCR_24 (report z).pair ∨ success (scan g R H) Opening.collide z

def allCases (z : Sample h n r) :=
  lossesHere g R E j report z ∨ breaks (j.actions z)

theorem reduceFresh (reg : Complete g R H) (bound : BoundEntries g R E)
    (x : Keys h) (sw : Live.Tape n r) (hs : sw ∈ (simWorldLaw v2EquivF_comp n r).support)
    (bad : Hist.failure g R E j report x (view g R (x,sw))) (ok : R.ok x sw) :
    allCases g R E j report (x,sw) := by
  let z := (x,sw)
  by_cases auth : authenticated (j.actions z)
  · left
    by_cases red : win g x (view g R z)
    · exact .inl (.inl (classify g R E j z ok red))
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
      · have own' : c.owner = V2.Redirect2.owner (x b.key) := by rw [key]; exact own
        exact theft ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
      · exact red ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩
    · intro i a acc
      obtain ⟨hv,he⟩ := bound z ok i acc
      exact ⟨hv,j.settled z ok i acc,he,(E.correct z ok i acc).2⟩
  · exact .inr (campaign _ (j.order z ok) auth)

variable (law : PMF (Keys h)) (dist : Keys h → PMF (Live.CampaignOut I V))
local notation "μ" => Live.simTapeJoint law n r

theorem totalFresh (sim : SimulationB3 g R law dist Q) (reg : Complete g R H)
    (bound : BoundEntries g R E) {c : Costs} {t m : ℕ} {gap hist : ℝ}
    (keys : mass μ (selectedKey g R) ≤ keyCost (h+5*m) h k t 6 + gap)
    (serial : mass μ (nfHit g R) ≤ c.serial (t+4))
    (salt : mass μ (saltHitB3 g R H) ≤ c.salt (t+6))
    (opening : mass μ (bindingHitB3 g R H E) ≤ c.opening (t+6))
    (claim : mass μ (fun z => NullifierHashCR_24 (report z).pair) ≤ c.serial (t+4))
    (spent : mass μ (success (scan g R H) Opening.collide) ≤ c.opening (t+6))
    (tree : mass μ (breaks ∘ j.actions) ≤ hist) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (Hist.failure g R E j report)) ≤
      min 1 (error n Q + keyCost (h+5*m) h k t 6 + searches c t + gap + hist) := by
  refine le_min (yes_le_one _) ?_
  have tr := transferB3 g R law dist sim (Hist.failure g R E j report) (allCases g R E j report)
    (reduceFresh g R E j report reg bound)
  have first := (union μ (selectedKey g R) _).trans (add_le_add keys
    ((union μ (nfHit g R) (saltHitB3 g R H)).trans (add_le_add serial salt)))
  have left := (union μ (problems g R E j) (bindingHitB3 g R H E)).trans
    (add_le_add first opening)
  have right := (union μ (fun z => NullifierHashCR_24 (report z).pair)
    (success (scan g R H) Opening.collide)).trans (add_le_add claim spent)
  have rest := (union μ (fun z => problems g R E j z ∨ bindingHitB3 g R H E z) _).trans (add_le_add left right)
  refine (tr.trans (add_le_add le_rfl ((union μ (lossesHere g R E j report)
    (breaks ∘ j.actions)).trans (add_le_add rest tree)))).trans_eq ?_
  unfold searches
  ring

#print axioms classify
#print axioms reduceFresh
#print axioms totalFresh
end V2Model.Extract8.Campaign
