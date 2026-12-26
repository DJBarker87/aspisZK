import Stop12
noncomputable section
namespace V2.Coupling.R3.Stop12
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open Risk Publication7 Fold10
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000
attribute [local irreducible] Trial.pointsOf Concrete.blocks StrictRank.basis
  StrictRank.four Lower7.passes Wire.encode
variable (e : Fin orderF ≃ F) (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
  (s : Digest) (w : Coins) (l : Log) (t : Fin 8 → Retry5.Trial)
  (i : Fin 8)
local notation "z₀" => challenges (replies l i)

theorem reached (h : live12 e w l i) : live e w l i := by
  refine ⟨h.1,fun j hj => ⟨(h.2 j hj).1,?_⟩⟩
  have r := (h.2 j hj).2
  unfold verdict12 StrictRank.check12 at r
  unfold verdict StrictRank.check
  dsimp only at r ⊢
  unfold StrictRank.rank12 at r
  split_ifs at * <;> simp_all only [Sum.isLeft_inl,Sum.isLeft_inr,Bool.false_eq_true] <;> tauto

theorem exactBranch (run : Risk.branch e l i t) :
    ((verdict12 e l i).isLeft → t i = .ok (.Err .Rejected)) ∧
    (verdict12 e l i = .inr none → t i = .ok (.Err .Transcript)) := by
  unfold verdict12
  rw [exactGuard]
  unfold Risk.branch balancedSuccess at run
  unfold Balanced.test
  dsimp only
  split at run
  next c =>
    rw [ite_eq_left c]
    exact ⟨fun _ => run,fun h => by cases h⟩
  next c =>
    rw [ite_eq_right c]
    split at run
    next d =>
      rw [ite_eq_left d]
      exact ⟨(fun h => by cases h),fun _ => run⟩
    next d =>
      rw [ite_eq_right d]
      split at run
      next pass =>
        rw [ite_eq_left ⟨pass.2.2.1,pass.2.2.2.1⟩,ite_eq_left pass.2.2.2.2]
        exact ⟨(fun h => by cases h),fun h => by cases h⟩
      next fail =>
        refine ⟨fun _ => run,?_⟩
        split_ifs <;> intro h <;> cases h

theorem published12 (ok : checkpoint H p s l i t) (q : Sound.Sample)
    (hq : chooseSet (z₀).1.2 = some q) :
    ∃ buf r, t i = .ok (.Ok (buf,r)) ∧
      ProverRefine2.bytes buf.val = Wire.encode (release l i q) i := by
  obtain ⟨buf,r,b,out,layout,serial,h,c⟩ := ok
  refine ⟨buf,r,out,?_⟩
  rw [tailBytes H l i p s b buf layout serial,h,c,Publication7.publication i l q hq,Wire.encode]
  rfl

variable (pub : PairForestTerminalStatement24) (tr : Trace24) (lo hi : SharedLoPoints)
local notation "T" => trial H pub tr s lo hi

theorem returned (a : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (b : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (run : ∀ j, live12 e w l j → Risk.branch e l j T)
    (data : ∀ j, live12 e w l j → balancedSuccess e l j → checkpoint H p s l j T) :
    Matches (Wire.serialise (finish12 e w l)) (driver H pub tr s) := by
  refine stopped e w l T ?_ _ (running H pub tr s lo hi a b)
  refine ⟨fun j live => (exactBranch e l T j (run j live)).1,
    fun j live => (exactBranch e l T j (run j live)).2,?_⟩
  intro j live win q hq
  unfold verdict12 at win
  rw [exactGuard] at win
  obtain ⟨c,d,f,g,h,_⟩ := (Balanced.win _ _ _).mp win
  exact published12 H p s l T j (data j live ⟨c,d,f,g,h⟩) q hq

#print axioms reached
#print axioms exactBranch
#print axioms published12
#print axioms returned
end V2.Coupling.R3.Stop12
