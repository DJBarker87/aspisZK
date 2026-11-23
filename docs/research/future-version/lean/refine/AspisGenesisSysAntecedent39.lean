import AspisGenesisSysSites39

/-! Round 39. `CpiFrames26` (the adopted METAS-form unpassed-account clause at every direct
child call) and `SystemBodies26` (candidate row S, not adopted) for the root `GenesisRoot39 c`
with any System leg that satisfies `LegFacts39`. The System calls are covered by the leg's own
per-call facts; the Token call by the same argument as in round 38 at the end state of the
leg. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix39
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
open AspisRefine.BorrowFix38
attribute [local instance] Classical.propDecidable

theorem token_frame39 (c : Ctx39) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [tokenCall39 c] 0 (Plan14 c.token c.V).instruction
      (Settle26 (layout26 .genesis) c.a) (tokenCall39 c) := by
  intro reached key unpassed
  have metas : (Plan14 c.token c.V).instruction.accounts.val =
      [⟨(c.V 4).key,false,true⟩,⟨(c.V 3).key,false,false⟩,⟨(c.V 6).key,false,true⟩,⟨(c.V 5).key,true,false⟩] := rfl
  rw [metas] at unpassed
  have sourceDifferent : key ≠ (c.V 4).key :=
    Ne.symm (unpassed ⟨(c.V 4).key,false,true⟩ (by simp))
  have vaultDifferent : key ≠ (c.V 6).key :=
    Ne.symm (unpassed ⟨(c.V 6).key,false,true⟩ (by simp))
  change c39 c key = fin39 c key
  simp [c39,CopiesPost10,sourceDifferent,vaultDifferent]

theorem genesis_cpi_frames39 (system : solana_pubkey.Pubkey) (c : Ctx39)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c))) : CpiFrames26 (GenesisRoot39 c) := by
  show ChildFrames26 _
  have split := foldr_pred30 ChildFrames26 (fun _ _ => Iff.rfl) (sys39 c)
    (.seq (tokenCall39 c) (.seq (.atom (c39 c) (w1_39 c)) (.atom (w1_39 c) (w2_39 c))))
  refine split.2 ⟨legf.frames,?_,trivial,trivial⟩
  exact token_frame39 c

/-- Candidate row S (not adopted) at the System calls of the leg; the Token call and the two
writes need only the program ids. -/
theorem genesis_bodies39 (system : solana_pubkey.Pubkey) (c : Ctx39) (different : system ≠ c.token)
    (legf : LegFacts39 system c.pool c.a c.lam (b39 c) (c.leg (b39 c))) : SystemBodies26 system (GenesisRoot39 c) := by
  show SysBodies26 system _
  have split := foldr_pred30 (SysBodies26 system) (fun _ _ => Iff.rfl) (sys39 c)
    (.seq (tokenCall39 c) (.seq (.atom (c39 c) (w1_39 c)) (.atom (w1_39 c) (w2_39 c))))
  refine split.2 ⟨legf.bodies,?_,trivial,trivial⟩
  intro program
  exact absurd program (Ne.symm different)

#print axioms token_frame39
#print axioms genesis_cpi_frames39
#print axioms genesis_bodies39
end AspisRefine.BorrowFix39
end
