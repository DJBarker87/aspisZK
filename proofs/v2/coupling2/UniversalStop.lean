import UniversalAttempt
import UniversalPieces

noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable (H : MultiRho3.Hash) (p : Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (e : Fin orderF ≃ F) (l : Log) (r : Retry5.Trial)

def Scan :=
  let t := Trial.model e Trial.Domain.node (challenges (replies l i))
  t.circle ≠ none ∧ t.scan = none

def Pass :=
  let c := challenges (replies l i)
  let t := Trial.model e Trial.Domain.node c
  t.ready ∧ StrictRank.basis e c ∧ StrictRank.four t.joint

theorem scan : verdict e l i = .inr none ↔ Scan i e l := by
  unfold verdict StrictRank.check Scan
  dsimp only
  split_ifs <;> simp_all

theorem pass : verdict e l i = .inr (some (challenges (replies l i))) ↔ Pass i e l := by
  rw [verdict,StrictRank.publishes]
  simp only [Pass, and_true]

structure Decisions : Prop where
  scanError : r = .ok (.Err .Transcript) ↔ Scan i e l
  ranks : r = .ok (.Err .Rejected) ↔ ¬Scan i e l ∧ ¬Pass i e l

def Published :=
  ∀ v ranks, r = .ok (.Ok (v,ranks)) → ∀ q,
    chooseSet (challenges (replies l i)).1.2 = some q →
      ∃ b, Layout H p s i v b ∧ Publication.Pieces H p s i b (release l i q)

theorem stopAtLive (w : Coins) (tr : Fin 8 → Retry5.Trial)
    (steps : ∀ j, live e w l j → Classified H p s j (tr j) ∧
      Decisions j e l (tr j) ∧ Published H p s j l (tr j)) :
    AtLive e w l tr := by
  constructor
  · intro j hj left
    apply (steps j hj).2.1.ranks.mpr
    constructor
    · intro bad
      rw [(scan j e l).mpr bad] at left
      contradiction
    · intro win
      rw [(pass j e l).mpr win] at left
      contradiction
  · intro j hj err
    exact (steps j hj).2.1.scanError.mpr ((scan j e l).mp err)
  · intro j hj win q hq
    obtain ⟨cls,dec,pub⟩ := steps j hj
    rcases cls with reject | err | ⟨v,ranks,_,hit,_⟩
    · exact False.elim ((dec.ranks.mp reject).2 ((pass j e l).mp win))
    · have bad := (scan j e l).mpr (dec.scanError.mp err)
      rw [bad] at win
      cases win
    · obtain ⟨b,layout,h⟩ := pub v ranks hit q hq
      exact ⟨v,ranks,hit,assemble H p s j b v _ layout (Publication.compare _ _ _ _ _ _ h)⟩

#print axioms scan
#print axioms pass
#print axioms stopAtLive
end V2.Coupling.Universal
