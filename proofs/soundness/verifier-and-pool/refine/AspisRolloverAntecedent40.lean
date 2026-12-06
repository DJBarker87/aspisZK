import AspisRolloverSites40

/-! Round 40. `CpiFrames26` (the adopted METAS-form unpassed-account clause at each System call
and at the Token call) and `SystemBodies26` (candidate row S at the System calls of the leg, not
adopted) for the rollover tree `RolloverRoot40 c`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix39
attribute [local instance] Classical.propDecidable

theorem token_frame40r (c : Ctx40R) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [tokenCall40r c] 0 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .rollover) c.a) (tokenCall40r c) := by
  intro reached key unpassed
  have metas : (Plan14 c.token c.V).instruction.accounts.val =
      [⟨(c.V 4).key,false,true⟩,⟨(c.V 3).key,false,false⟩,⟨(c.V 6).key,false,true⟩,⟨(c.V 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (c.V 4).key :=
    Ne.symm (unpassed ⟨(c.V 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (c.V 6).key :=
    Ne.symm (unpassed ⟨(c.V 6).key,false,true⟩ (by simp))
  change c40r c key = fin40r c key
  simp [c40r,CopiesPost10,sourceDifferent,vaultDifferent]

theorem rollover_cpi_frames40r (system : solana_pubkey.Pubkey) (c : Ctx40R)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c))) : CpiFrames26 (RolloverRoot40 c) := by
  show ChildFrames26 _
  have split := foldr_pred30 ChildFrames26 (fun _ _ => Iff.rfl) (sys40r c)
    (.seq (tokenCall40r c) (.seq (.atom (c40r c) (w1_40r c)) (.atom (w1_40r c) (w2_40r c))))
  refine split.2 ⟨legf.frames,?_,trivial,trivial⟩
  exact token_frame40r c

/-- Candidate row S (not adopted) at the System calls of the leg; the Token call and the two
writes need only the program ids. -/
theorem rollover_bodies40r (system : solana_pubkey.Pubkey) (c : Ctx40R) (different : system ≠ c.token)
    (legf : LegFacts40R system c.pool c.a c.lam (b40r c) (c.leg (b40r c))) : SystemBodies26 system (RolloverRoot40 c) := by
  show SysBodies26 system _
  have split := foldr_pred30 (SysBodies26 system) (fun _ _ => Iff.rfl) (sys40r c)
    (.seq (tokenCall40r c) (.seq (.atom (c40r c) (w1_40r c)) (.atom (w1_40r c) (w2_40r c))))
  refine split.2 ⟨legf.bodies,?_,trivial,trivial⟩
  intro program
  exact absurd program (Ne.symm different)

#print axioms token_frame40r
#print axioms rollover_cpi_frames40r
#print axioms rollover_bodies40r
end AspisRefine.BorrowFix40R
end
