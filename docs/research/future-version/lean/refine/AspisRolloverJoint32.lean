import AspisRolloverStatement32
import AspisRolloverWitness31
import AspisRolloverWhole30

/-! Round 32, item 3. One tuple (the round 30 witness trace) for the whole premise
conjunction of `deposit_layer1_32`:

  `HandlerSuccess30 ∧ Antecedent31 ∧ CpiFrames26 root ∧ SystemBodies26 system root
   ∧ SystemBuilderBound32`

together with `ObsConsistent30` and the adopted `poolSystemTokenDistinct`.

`Antecedent31` contains `HelperLink31` (proved on the tuple from the observations by
`helper_link_witness31`) and `LastSystemCopyRow31`, an instance of the adopted
copy-out row. That instance quantifies over every argument tuple of the opaque
`invoke_signed_copy_v1`. It is derived here from the observation of the one call
the execution made plus the statement of the interpretation I_e of the external
(join statement 4(a)): `OkOnlyAt32`, the external returns `Ok` only at the call the
execution actually made. `OkOnlyAt32` is a hypothesis about I_e, not a row; it is
satisfiable by the interpretation that returns an error elsewhere.

The builder premise is the stronger `SystemBuilderAccounts31`, taken once as a
hypothesis together with the observed builder equation (it is the same equation as
the builder conjunct of `ObsCreate30`); the witness side needs its existence
conjuncts (`sys_frame30`). `bound_of_accounts32` gives `SystemBuilderBound32`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix30 AspisRefine.PoolHash3 AspisRefine.PoolHash30 AspisRefine.PoolHash2
attribute [local instance] Classical.propDecidable

/-- Interpretation I_e of the opaque copy-out external (join statement 4(a)): it returns
`Ok` only at the call the execution actually made. -/
def OkOnlyAt32 (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize) : Prop :=
  ∀ ix' infos' seeds' index' copy', account_write.invoke_signed_copy_v1 ix' infos' seeds' index' =
    .ok (.Ok copy') → ix' = ix ∧ infos' = infos ∧ seeds' = seeds ∧ index' = index

theorem sys_cases32 (s t : Execution21) (b1 c1 b2 c2 : PhysicalAccountState)
    (sys : List Execution21) (tok rest : Execution21)
    (h : Body26 sys tok rest = Body26 [s] t (.seq (.atom b1 c1) (.atom b2 c2))) :
    sys = [] ∨ sys = [s] ∨ sys = [s,t] := by
  unfold Body26 at h
  rcases sys with _ | ⟨p, _ | ⟨p2, _ | ⟨p3, ps3⟩⟩⟩
  · left; rfl
  · right; left
    simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at h
    rw [h.1]
  · right; right
    simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at h
    rw [h.1,h.2.1]
  · exfalso
    simp only [List.foldr_cons,List.foldr_nil,Execution21.seq.injEq] at h
    obtain ⟨-,-,-,h4⟩ := h
    cases ps3 <;> simp [List.foldr_cons,List.foldr_nil] at h4

/-- The adopted copy-out row instance at the last System call, from the observed call and
the interpretation `OkOnlyAt32`. -/
theorem last_copy_row_of_env32 (system : solana_pubkey.Pubkey) (c : Ctx30) (systemToken : system ≠ c.token)
    (ixSystem : c.ix.program_id = system) (seeds : Slice (Slice U8))
    (obs : account_write.invoke_signed_copy_v1 c.ix (SysSlice30 c.a) (SignerSeeds30 seeds) 1#usize =
      .ok (.Ok (CreatedPage30 c.pool c.lam)))
    (env : OkOnlyAt32 c.ix (SysSlice30 c.a) (SignerSeeds30 seeds) 1#usize) :
    LastSystemCopyRow31 c.a (RolloverRoot30 c) := by
  intro entryIx b w2 sys tok rest hroot q hq ix infos seeds' index reached copy' account hrun hidx
  have hbody := (Execution21.call.inj hroot).2.2.2.2.2.2
  have hbody' : Body26 sys tok rest = Body26 [sysCall30 c] (tokenCall30 c)
      (.seq (.atom (c30 c) (w1_30 c)) (.atom (w1_30 c) (w2_30 c))) := hbody.symm
  rcases sys_cases32 _ _ _ _ _ _ sys tok rest hbody' with rfl | rfl | rfl
  · simp at hq
  · have hq' : sysCall30 c = q := by simpa using hq
    subst hq'
    obtain ⟨-,signers,bf,af,body,hq'⟩ := reached
    simp only [sysCall30,Execution21.call.injEq] at hq'
    obtain ⟨hix,hinfos,-⟩ := hq'
    obtain ⟨e1,e2,e3,e4⟩ := env ix infos seeds' index copy' hrun
    subst e1 e2 e3 e4
    have same := core.result.Result.Ok.inj (Result.ok_injective (hrun.symm.trans obs))
    have index : Slice.index_usize (SysSlice30 c.a) 1#usize = .ok (c.a 3) := by
      rw [sysSlice30_eq]
      first
      | rfl
      | (simp [Slice.index_usize,SystemInfos26,layout26,Slice.from]; rfl)
    have acc := Result.ok_injective (hidx.symm.trans index)
    subst acc
    rw [same]
    exact copy_row_consequent31 c
  · have hq' : tokenCall30 c = q := by simpa using hq
    subst hq'
    obtain ⟨-,signers,bf,af,body,hq'⟩ := reached
    simp only [tokenCall30,Execution21.call.injEq] at hq'
    obtain ⟨hix,-⟩ := hq'
    obtain ⟨e1,-,-,-⟩ := env ix infos seeds' index copy' hrun
    subst e1
    have h := tokenCall_program30 c
    rw [hix,ixSystem] at h
    exact (systemToken h).elim

#print axioms sys_cases32
#print axioms last_copy_row_of_env32
end AspisRefine.BorrowFix31
end
