import Replay10

noncomputable section
namespace V2.Coupling.R3.Risk
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange MultiRho3
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Lower7 Publication7 Fold10 ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
attribute [local irreducible] StrictRank.check Trial.pointsOf Concrete.blocks MultiRho3.logOf

variable (e : Fin orderF ≃ F) (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest)
  (w : Coins) (l : Log) (i : Fin 8) (t : Fin 8 → Retry5.Trial)
local notation "z₀" => (challenges (replies l i))

-- Rust checks the balanced rank. The model performs an additional test.
def branch :=
  if circles e (z₀).1.1 = none then t i = .ok (.Err .Rejected)
  else if chooseSet (z₀).1.2 = none then t i = .ok (.Err .Transcript)
  else if balancedSuccess e l i then published i t else t i = .ok (.Err .Rejected)

theorem noStop (run : branch e l i t) : ¬stop e w l i t := by
  rintro ⟨bad,notLow,notBoth⟩
  have hl := bad.1
  have mismatch := bad.2
  clear bad
  unfold branch at run
  split at run
  next h =>
    have left : (verdict e l i).isLeft := by
      unfold verdict StrictRank.check
      dsimp only [Trial.model,Concrete.attempt]
      rw [ite_eq_left h]; rfl
    rcases mismatch with a|⟨eq,_⟩|⟨eq,_⟩
    · exact a.2 run
    · rw [eq] at left; contradiction
    · rw [eq] at left; contradiction
  next c =>
    split at run
    next h =>
      have scan : verdict e l i = .inr none := by
        unfold verdict StrictRank.check
        dsimp only [Trial.model,Concrete.attempt]
        rw [ite_eq_right c,ite_eq_left h]
      rw [scan] at mismatch
      simp [run] at mismatch
    next q =>
      have noScan : verdict e l i ≠ .inr none := by
        unfold verdict StrictRank.check
        dsimp only [Trial.model,Concrete.attempt]
        rw [ite_eq_right c,ite_eq_right q]
        split_ifs <;> simp
      split at run
      next bal =>
        by_cases flag : indicator (Trial.pointsOf e Trial.Domain.node (Trial.remaining z₀))
        · exact notLow ⟨hl,run,bal,flag⟩
        · exact notBoth ⟨⟨hl,mismatch⟩,run,(winner e l i).mpr ⟨bal,flag⟩⟩
      next nb =>
        rcases mismatch with a|a|a
        · exact a.2 run
        · exact noScan a.1
        · exact nb ((winner e l i).mp a.1).1

-- Only the actual decomposition needs to agree, even if another
-- decomposition of the same byte string exists.
def checkpoint := ∃ v r b, t i = .ok (.Ok (v,r)) ∧ Layout H p s i v b ∧
  List.ofFn (fun j => lineIndex (b.indices j)) =
    List.ofFn (fun j => lineIndex (Wire.indices l i j)) ∧
  beforeCert H p s i b = front l i ∧ b.cert = Wire.certificate l i

theorem noContent (run : checkpoint H p s l i t) : ¬content e w l i t := by
  rintro ⟨⟨_,m⟩,_,win⟩
  obtain ⟨v,r,b,out,layout,serial,h,c⟩ := run
  rw [win] at m
  rcases m with a|a|a
  · cases a.1
  · cases a.1
  · exact a.2.2.2.2 ⟨v,r,out,by rw [tailBytes H l i p s b v layout serial,h,c]⟩

theorem onlyRank (run : ∀ j, live e w l j → branch e l j t)
    (data : ∀ j, live e w l j → verdict e l j = .inr (some (challenges (replies l j))) →
      checkpoint H p s l j t) :
    fault e w l t i ↔ lower e w l i t := by
  constructor
  · intro bad
    rcases (splitFault e w l i t).mp bad with a|a|a
    · exact a
    · exact False.elim (noStop e w l i t (run i bad.1) a)
    · exact False.elim (noContent e H p s w l i t (data i bad.1 a.2.2) a)
  · exact fun h => (lowerFault e w l i t h).1

#print axioms noStop
#print axioms noContent
#print axioms onlyRank
end V2.Coupling.R3.Risk
