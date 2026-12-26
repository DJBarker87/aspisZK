import extract8.Routing

noncomputable section
namespace V2Model.Extract8.Selection
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.Extract7 V2.Sound.Geom V2.Sound.IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Abstract labels for a game at the Batch interface. No wire verifier. -/
def labels : V2.Redirect2.Key ↪ (Fin 21 → V2.Sound.Line₁) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    change Fintype.card (Fin 10 → V2.Sound.M) ≤ Fintype.card (Fin 21 → Fin 524288 × Fin 4)
    norm_num [Fintype.card_fun,V2.Sound.p]))

def named (a : V2.Redirect2.Key) : Offer :=
  { One.offer (Build.request a) with order := labels a }

def decode (o : Offer) := Function.invFun labels o.order

theorem decoded (a : V2.Redirect2.Key) : decode (named a) = a :=
  Function.leftInverse_invFun labels.injective a

variable (f : V2.Redirect2.Key → V2.Redirect2.Key)

/-- The initial observation selects a single labelled payment. There are
no requests, no hash calls, and no earlier payment to repeat. -/
def game : Game d1 Empty Unit 1 0 0 1 where
  start := Offer
  initialView x := named (f (x 0))
  wallet _ := Empty.elim
  spend _ := Empty.elim
  recipient := Empty.elim
  plaintext _ := Empty.elim
  strategy _ := .done (PMF.pure ())
  submit a _ _ _ := a
  accept _ a := ∃ b, a = named b
  inventory _ _ := []
  serial _ i := Empty.elim i
  limit := by decide

def reader : Batch (game f) v2Geometry where
  observe _ _ := ([],[])
  extract b _ i := some (Build.wTraceLog (decode (b.submit ([],[]) i)))
  ok _ _ := True
  validate x _ _ _ _ := Build.wData_validPublic (f (x 0))
  fresh x _ _ _ _ _ := by
    refine ⟨Build.wTraceLog (f (x 0)),?_,(exactAir _ _ _).mpr (Build.valid (f (x 0)))⟩
    change some (Build.wTraceLog (decode (named (f (x 0))))) = _
    rw [decoded]

local notation "G" => game f
local notation "R" => recovery G (reader f)

def output := answers G R

theorem correct (z : Sample 1 0 0) (i : Fin 1) :
    (R).ok z.1 z.2 ∧ (G).accept (Redirect3.view G R z).1 (offered G R z i) ∧
    Live.fresh (plan G z.1).family (Redirect3.view G R z) (offered G R z i) ∧
    (output f z i).map keyPart = some (f (z.1 0)) := by
  refine ⟨trivial,⟨_,rfl⟩,fun j => Empty.elim j,?_⟩
  change some (keyPart (V2.Redirect.opening (Build.wTraceLog (decode (named (f (z.1 0))))))) = _
  rw [decoded,openedWords (Build.valid _),Build.key]
  exact congrArg some (keyPart_joinInput _ _)

theorem event (z : Sample 1 0 0) :
    Ideal.matchKey (projKeys z.1) (candidates (output f z)) ↔
    D1.part (f (z.1 0)) = D1.part (z.1 0) := by
  have eq (i : Fin 1) : candidates (output f z) i = some (D1.part (f (z.1 0))) := by
    have e := congrArg (Option.map D1.part) (correct f z i).2.2.2
    rw [Option.map_map] at e
    exact e
  constructor
  · rintro ⟨i,j,h⟩
    rw [eq,Subsingleton.elim j 0] at h
    exact Option.some.inj h
  · exact fun e => ⟨0,0,(eq 0).trans (congrArg some e)⟩

/-- A full match for every sample rules out even a mixture of ideal readers. -/
theorem noRoute {m t : ℕ} {S O : Type} [Fintype S] (law : PMF (Sample 1 0 0))
    (small : keyCost (1+5*m) 1 1 t 6 + loss 1 1 < 1) :
    ¬ Nonempty (Route law (output id) S O m t (loss 1 1)) := by
  rintro ⟨d⟩
  have h := charge _ _ d
  have all : (fun z => guessed z.1 (output id z)) = fun _ => True := by
    funext z
    apply propext
    apply iff_true_intro
    have e := (correct id z 0).2.2.2
    cases eq : output id z 0 with
    | none => rw [eq] at e; contradiction
    | some y =>
      rw [eq] at e
      exact ⟨0,y,eq,0,Option.some.inj e⟩
  rw [all] at h
  have one : mass law (fun _ => True) = 1 := by
    simp [V2.Campaign.mass,V2.ZK.yes,-tsum_fintype]
  rw [one] at h
  exact small.not_ge h

theorem regime : keyCost (1+5*2) 1 1 (2^96) 6 + loss 1 1 < 1 := by
  norm_num [keyCost,Capacity.exclusions,loss,V2.Sound.p]

#print axioms decoded
#print axioms reader
#print axioms correct
#print axioms event
#print axioms noRoute
#print axioms regime
end V2Model.Extract8.Selection
