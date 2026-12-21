import extract7.Adaptive
import extract7.Selected
import extract6.Chain
import extract6.Gap

noncomputable section
namespace V2Model.Extract7
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace Example
open V2.ZK3.Campaign.Seeded.Online.Wire V2Model.B3Witness.Chain
open V2.Cost.CostM V2.Sound.Geom

abbrev Reply := Digest × Digest

def askAgain (d : Digest) : Exchange.Bytes := if d = 0 then [0] else [1]

def replies (w : Live.Tape 2 2) : Reply :=
  (w.2 0, if w.2 0 = 0 then w.2 0 else w.2 1)

def queries (p : Reply) : Exchange.Trace := [(askAgain p.1,p.2),([0],p.1)]

def choose (d : Digest) (p : PublicPayment) : Fin 2 :=
  if (d = 0) ↔ (p.data.nullifier 0 = 0) then 0 else 1

def offersAt (i j : Fin 2) : Offer :=
  if j = i then B3Replay.offers i else { B3Replay.offers j with proof := [] }

def pick (ds : List Disclosure) (d : Digest) : Fin 2 → Offer :=
  match ds with
  | a :: _ => offersAt (choose d a.payment)
  | [] => offersAt 0

def game : Game d1 (Fin 2) Reply 1 2 2 2 where
  start := Unit
  initialView _ := ()
  wallet := chainGame.wallet
  spend := chainGame.spend
  recipient := chainGame.recipient
  plaintext := chainGame.plaintext
  strategy _ := .ask [0] fun d =>
    .ask (askAgain d) fun e => .pay 0 fun _ _ => .pay 1 fun _ _ => .done (PMF.pure (d,e))
  submit _ v ds := pick ds ((v.1.head?.map Prod.snd).getD 0)
  accept := B3Replay.acceptsB3 2517
  inventory := chainGame.inventory
  serial := chainGame.serial
  limit := by decide

def send : Submit game := fun _ _ ds p => pick ds p.2

def branch (x : Keys 1) (w : Live.Tape 2 2) := choose (replies w).2 (req1 x)

/-- The recorded exchange supplies acceptance. The two extra oracle replies
are retained in the client's terminal value. -/
def logs : ReplayLog (Fin 2 × Option Reply) Reply 2 2 2 where
  observe _ w := (B3Replay.tr,[(1,some (replies w)),(0,some (replies w))])
  trace b w := Extract6.logAt (choose (replies w).2 (b.family (1,none)))

local notation "G" => Hist.extended game send
local notation "R" => recovery G (batch G logs (validateOf game rfl))
local notation "Y" => answers G R

def input (i : Fin 2) : Packet 2 := (Extract6.logAt i,offersAt i)

theorem selected (x : Keys 1) (w : Live.Tape 2 2) :
    (plan game x).submit (queries (replies w),[1,0]) = offersAt (branch x w) ∧
    Hist.offers game send x (queries (replies w),[1,0],replies w) = offersAt (branch x w) ∧
    packet game send logs x w = input (branch x w) ∧
    Y (x,w) = read (input (branch x w)) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Interpret both oracle calls with a shared table, then supply the prover
replies to the two continuations. -/
def play (H : Exchange.Bytes → Digest) (pay : Fin 2 → Result) :
    {n r : ℕ} → Client (Fin 2) Reply n r → Exchange.Trace → List (Fin 2) →
      PMF (Live.CampaignOut (Fin 2) Reply)
  | _,_,.ask b k,z,l => play H pay (k (H b)) ((b,H b)::z) l
  | _,_,.pay i k,z,l => play H pay (k (pay i)) z (i::l)
  | _,_,.done p,z,l => p.map (fun o => (z,l,o))

def table (w : Live.Tape 2 2) (b : Exchange.Bytes) :=
  if b = [0] then w.2 0 else w.2 1

theorem played (x : Keys 1) (w : Live.Tape 2 2) (pay : Fin 2 → Result) :
    play (table w) pay (plan game x).client [] [] =
      PMF.pure (queries (replies w),[1,0],replies w) := by
  have h : table w (askAgain (w.2 0)) = (replies w).2 := by
    by_cases e : w.2 0 = 0 <;> simp [table,askAgain,replies,e]
  change (PMF.pure (w.2 0, table w (askAgain (w.2 0)))).map
    (fun o => ([(askAgain (w.2 0),table w (askAgain (w.2 0))),([0],w.2 0)],[1,0],o)) = _
  rw [h,PMF.pure_map]
  rfl

theorem linkedSpends (x : Keys 1) :
    Spend (pubOf (game.wallet x 0)) (wit0 x) ∧ Spend (pubOf (game.wallet x 1)) (wit1 x) ∧
    (wit0 x).changeValue = 363 ∧ (wit1 x).inputValue = 363 ∧
    (wit1 x).pair.secondOccupied = true ∧ (wit1 x).changeValue = 76 ∧
    (wit1 x).salt = (wit0 x).changeSalt :=
  ⟨spend0 x,spend1 x,rfl,rfl,rfl,rfl,rfl⟩

theorem accepted (x : Keys 1) (w : Live.Tape 2 2) :
    (G).accept (Redirect3.view G R (x,w)).1 (offered G R (x,w) (branch x w)) := by
  change B3Replay.acceptsB3 2517 B3Replay.tr (offersAt (branch x w) (branch x w))
  rw [offersAt,ite_eq_left rfl]
  exact B3Replay.replay_accepts_both _

attribute [local irreducible] B3Replay.offers Pin3.runBatch

theorem solves (i : Fin 2) : ∃ y, read (input i) i = some y := by
  have ok : ∃ y, Extract6.run (Extract6.logAt i) (B3Replay.offers i) v2Scan = some y := by
    fin_cases i
    · exact hasAnswer _ _ _ _ Extract6.tVerified _
    · exact hasAnswer _ _ _ _ Extract6.wVerified _
  obtain ⟨y,hy⟩ := ok
  have eq : (Pin3.runBatch (Extract6.logAt i) (offersAt i)).val i = some y := by
    rw [Pin3.runBatch,bind_val,tabM_val]
    dsimp only
    rw [show offersAt i i = B3Replay.offers i from ite_eq_left rfl]
    exact hy
  exact ⟨_,congrArg (Option.map V2.Redirect.opening) eq⟩

theorem different (i j : Fin 2) (ne : i ≠ j) :
    offersAt i ≠ offersAt j ∧ read (input i) ≠ read (input j) := by
  obtain ⟨y,hit⟩ := solves i
  have miss (z : Exchange.Trace) :
      (Pin3.runBatch z (offersAt j)).val i = none :=
    blank _ _ _ (by rw [offersAt,ite_eq_right ne])
  constructor
  · intro h
    change ((Pin3.runBatch (Extract6.logAt i) (offersAt i)).val i).map _ = _ at hit
    rw [h,miss] at hit
    contradiction
  · intro h
    rw [h] at hit
    change ((Pin3.runBatch (Extract6.logAt j) (offersAt j)).val i).map _ = _ at hit
    rw [miss] at hit
    contradiction

theorem changes (x : Keys 1) (w : Live.Tape 2 2) :
    let u : Live.Tape 2 2 := (w.1,fun _ => 0)
    let v : Live.Tape 2 2 := (w.1,fun _ => 1)
    askAgain (replies u).1 ≠ askAgain (replies v).1 ∧
    (plan game x).submit (queries (replies u),[1,0]) ≠
      (plan game x).submit (queries (replies v),[1,0]) ∧
    (plan G x).submit (Redirect3.view G R (x,u)) ≠
      (plan G x).submit (Redirect3.view G R (x,v)) ∧ Y (x,u) ≠ Y (x,v) := by
  intro u v
  have ne : branch x u ≠ branch x v := by
    have one : (1 : Digest) ≠ 0 := by decide
    by_cases z : (req1 x).data.nullifier 0 = 0 <;>
      simp [branch,choose,replies,u,v,one,z]
  have d := different _ _ ne
  exact ⟨by change askAgain 0 ≠ askAgain (1 : Digest); decide,d.1,d⟩

theorem distinctLogs : Function.Injective Extract6.logAt := by
  have ne : Extract6.logAt 0 ≠ Extract6.logAt 1 := by
    have heads : ((Extract6.logAt 0).head?.map Prod.snd) ≠
        ((Extract6.logAt 1).head?.map Prod.snd) := by native_decide
    exact fun eq => heads (congrArg (fun l : Exchange.Trace => l.head?.map Prod.snd) eq)
  intro i j eq
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ne eq).elim
  · exact (ne eq.symm).elim
  · rfl

theorem supported (x : Keys 1) :
    ∃ u ∈ (simWorldLaw v2EquivF_comp 2 2).support,
    ∃ v ∈ (simWorldLaw v2EquivF_comp 2 2).support,
      Y (x,u) ≠ Y (x,v) ∧ logs.trace (plan G x) u ≠ logs.trace (plan G x) v := by
  obtain ⟨s,hs⟩ := (simTapeLaw v2EquivF_comp 2).support_nonempty
  have mem (d : Digest) : (s,fun _ => d) ∈ (simWorldLaw v2EquivF_comp 2 2).support := by
    unfold simWorldLaw
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨s,hs,?_⟩
    rw [PMF.support_map]
    exact ⟨_,V2.ZK.mem_support_uniformOfFintype _,rfl⟩
  let w : Live.Tape 2 2 := (s,fun _ => 0)
  let v : Live.Tape 2 2 := (s,fun _ => 1)
  have ne : Y (x,w) ≠ Y (x,v) := (changes x w).2.2.2
  refine ⟨w,mem 0,v,mem 1,ne,?_⟩
  intro same
  have eq : branch x w = branch x v := distinctLogs same
  apply ne
  rw [(selected x w).2.2.2,(selected x v).2.2.2,eq]

open V2Model.Extract6.Example (routing)

def guess : Ideal.Guess (PubView 2 1) Unit Tail 2 := fun v _ i =>
  if i = 0 then candidates (read (input 0)) 0 else some (v (.inr (0,.serial))).1

theorem nonemptyGuess (v : PubView 2 1) : ∃ d, guess v () 0 = some d := by
  obtain ⟨y,hy⟩ := solves 0
  simp only [guess,ite_true,candidates,hy,Option.map_some]
  exact ⟨_,rfl⟩

theorem cover : Covers routing guess Y 1 := by
  intro w
  refine ⟨fun _ => candidates (read (input 1)),?_⟩
  intro x _ i d hit
  rw [(selected x w).2.2.2] at hit
  generalize branch x w = j at hit
  fin_cases j
  · by_cases first : i = 0
    · subst i
      exact Or.inl fun _ => ⟨0,hit⟩
    · have miss := blank (Extract6.logAt 0) (offersAt 0) i (by rw [offersAt,ite_eq_right first])
      change (((Pin3.runBatch (Extract6.logAt 0) (offersAt 0)).val i).map _).map _ = _ at hit
      rw [miss] at hit
      contradiction
  · exact Or.inr ⟨0,i,hit⟩

def exampleRoute : Route (Live.simTapeJoint (keys 1) 2 2) Y Unit Unit 2 (2^60) (gap 1 2 1) :=
  route routing guess Y Extract6.Example.budget cover

theorem estimate :
    mass (Live.simTapeJoint (keys 1) 2 2) (fun z => guessed z.1 (Y z)) ≤
      keyCost 11 1 2 (2^60) 6 + gap 1 2 1 ∧
    0 ≤ gap 1 2 1 ∧ gap 1 2 1 < 1 := by
  have h := charge _ _ exampleRoute
  rw [show (1 + 5 * 2 : ℕ) = 11 from rfl] at h
  refine ⟨h,?_⟩
  norm_num [gap,limbs,V2.Sound.p]

#print axioms played
#print axioms selected
#print axioms linkedSpends
#print axioms accepted
#print axioms changes
#print axioms supported
#print axioms nonemptyGuess
#print axioms exampleRoute
#print axioms estimate
end Example
end V2Model.Extract7
