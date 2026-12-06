import AspisRolloverShape30

/-! Round 31. The instructions built by `create_or_allocate_pda_copy_v1` and its
final System call, computed from the emitted definition. The helper builds the
instruction list from the rent sysvar value, the two amounts returned by
`fresh_account_creation_amounts_v1` and the unseeded System builders; its final
call is `invoke_signed_copy_v1` on the three cloned infos with index 1. The
list is determined by the run: the rent value, the amounts and the builders are
functions of the arguments. -/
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
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

/-- The three infos the helper passes to every System call. -/
def SysSlice31 (payer account sysacct : solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 3#usize [payer,account,sysacct])

theorem sysSlice31_eq (a : Nat → solana_account_info.AccountInfo) :
    SysSlice31 (a 9) (a 3) (a 10) = SystemInfos26 (layout26 .rollover) a := sysSlice30_eq a

/-- The instructions the helper builds, in order, as determined by its arguments:
one `create_account` when the account holds no lamports; otherwise `transfer`
(when the deficit is nonzero), `allocate` and `assign`. -/
def HelperInstrs31 (payer account sysacct : solana_account_info.AccountInfo) (exact : Usize)
    (owner : solana_pubkey.Pubkey) (is : List solana_instruction.Instruction) : Prop :=
  ∃ (rentVal : solana_rent.Rent) (req accl : U64),
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rentVal) ∧
    processor.fresh_account_creation_amounts_v1 payer payer.owner account sysacct exact rentVal =
      .ok (.Ok (req,accl)) ∧
    ((accl = 0#u64 ∧ ∃ i, solana_system_interface.instruction.create_account payer.key account.key req
        (UScalar.cast .U64 exact) owner = .ok i ∧ is = [i]) ∨
     (accl ≠ 0#u64 ∧ core.num.U64.saturating_sub req accl ≠ 0#u64 ∧ ∃ i1 i2 i3,
        solana_system_interface.instruction.transfer payer.key account.key
          (core.num.U64.saturating_sub req accl) = .ok i1 ∧
        solana_system_interface.instruction.allocate account.key (UScalar.cast .U64 exact) = .ok i2 ∧
        solana_system_interface.instruction.assign account.key owner = .ok i3 ∧ is = [i1,i2,i3]) ∨
     (accl ≠ 0#u64 ∧ core.num.U64.saturating_sub req accl = 0#u64 ∧ ∃ i2 i3,
        solana_system_interface.instruction.allocate account.key (UScalar.cast .U64 exact) = .ok i2 ∧
        solana_system_interface.instruction.assign account.key owner = .ok i3 ∧ is = [i2,i3]))

theorem lift_inv31 {α : Type} {x y : α} (h : lift x = .ok y) : y = x :=
  (Result.ok_injective (show Result.ok x = Result.ok y from h)).symm

theorem cf_inv31 {T E : Type} (r : core.result.Result T E) {cf}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    left
    exact ⟨v,rfl,(Result.ok_injective h).symm⟩
  | Err e =>
    right
    exact ⟨e,rfl,(Result.ok_injective h).symm⟩

theorem ite_ok_inv31 {α : Type} {c : Prop} [Decidable c] {A B : Result α} {r : α}
    (h : (if c then A else B) = .ok r) : (c ∧ A = .ok r) ∨ (¬c ∧ B = .ok r) := by
  by_cases hc : c
  · left; exact ⟨hc,by rw [if_pos hc] at h; exact h⟩
  · right; exact ⟨hc,by rw [if_neg hc] at h; exact h⟩

theorem fail_inv31 {R : Type} (e : solana_program_error.ProgramError) (rt rt1 : R)
    (copy : account_write.AccountCopyV1)
    (h : (do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          account_write.AccountCopyV1 (core.convert.FromSame solana_program_error.ProgramError)
          (core.result.Result.Err e)
        Result.ok (r,rt)) = .ok (core.result.Result.Ok copy,rt1)) : False := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem helper_shape31 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (runtime runtime1 : R) (payer account sysacct : solana_account_info.AccountInfo) (exact : Usize)
    (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8)) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_v1 inst runtime payer account sysacct exact owner seeds =
      .ok (.Ok copy,runtime1)) :
    ∃ (is : List solana_instruction.Instruction) (rt : R) (ix : solana_instruction.Instruction),
      HelperInstrs31 payer account sysacct exact owner is ∧ is.getLast? = some ix ∧
      inst.invoke_signed_copy_v1 rt ix (SysSlice31 payer account sysacct) (SignerSeeds30 seeds) 1#usize =
        .ok (.Ok copy,runtime1) := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  obtain ⟨r0,hr0,h1⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf0,hcf0,h2⟩ := bind_ok_inv _ _ _ h1
  rcases cf_inv31 _ hcf0 with ⟨rentVal,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · exact (fail_inv31 e _ _ _ h2).elim
  obtain ⟨r1,hr1,h3⟩ := bind_ok_inv _ _ _ h2
  obtain ⟨cf1,hcf1,h4⟩ := bind_ok_inv _ _ _ h3
  rcases cf_inv31 _ hcf1 with ⟨⟨req,accl⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · exact (fail_inv31 e _ _ _ h4).elim
  obtain ⟨⟨ai,back0⟩,c0,h5⟩ := bind_ok_inv _ _ _ h4
  obtain ⟨⟨ai1,back1⟩,c1,h6⟩ := bind_ok_inv _ _ _ h5
  obtain ⟨⟨ai2,back2⟩,c2,h7⟩ := bind_ok_inv _ _ _ h6
  have e0 := cloneRow _ _ _ c0
  have e1 := cloneRow _ _ _ c1
  have e2 := cloneRow _ _ _ c2
  subst e0 e1 e2
  rcases ite_ok_inv31 h7 with ⟨zero,h8⟩ | ⟨zero,h8⟩
  · obtain ⟨i,hi,h9⟩ := bind_ok_inv _ _ _ h8
    obtain rfl := lift_inv31 hi
    obtain ⟨i1,hb,h10⟩ := bind_ok_inv _ _ _ h9
    obtain ⟨s,hs,h11⟩ := bind_ok_inv _ _ _ h10
    obtain rfl := lift_inv31 hs
    obtain ⟨s1,hs1,h12⟩ := bind_ok_inv _ _ _ h11
    obtain rfl := lift_inv31 hs1
    exact ⟨[i1],runtime,i1,⟨rentVal,req,accl,hr0,hr1,Or.inl ⟨zero,i1,hb,rfl⟩⟩,rfl,h12⟩
  · obtain ⟨d,hd,h9⟩ := bind_ok_inv _ _ _ h8
    obtain rfl := lift_inv31 hd
    rcases ite_ok_inv31 h9 with ⟨deficit,h10⟩ | ⟨deficit,h10⟩
    · obtain ⟨i,hi,h11⟩ := bind_ok_inv _ _ _ h10
      obtain ⟨s,hs,h12⟩ := bind_ok_inv _ _ _ h11
      obtain rfl := lift_inv31 hs
      obtain ⟨pair,hpair,h13⟩ := bind_ok_inv _ _ _ h12
      obtain ⟨r2,rt1,rfl⟩ : ∃ a b, pair = (a,b) := ⟨pair.1,pair.2,rfl⟩
      obtain ⟨cf2,hcf2,h14⟩ := bind_ok_inv _ _ _ h13
      rcases cf_inv31 _ hcf2 with ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      swap
      · exact (fail_inv31 e _ _ _ h14).elim
      obtain ⟨c1',hc1,h15⟩ := bind_ok_inv _ _ _ h14
      obtain rfl := lift_inv31 hc1
      obtain ⟨i2,hb2,h16⟩ := bind_ok_inv _ _ _ h15
      obtain ⟨s1,hs1,h17⟩ := bind_ok_inv _ _ _ h16
      obtain rfl := lift_inv31 hs1
      obtain ⟨s2,hs2,h18⟩ := bind_ok_inv _ _ _ h17
      obtain rfl := lift_inv31 hs2
      obtain ⟨pair3,hpair3,h19⟩ := bind_ok_inv _ _ _ h18
      obtain ⟨r3,rt2,rfl⟩ : ∃ a b, pair3 = (a,b) := ⟨pair3.1,pair3.2,rfl⟩
      obtain ⟨cf3,hcf3,h20⟩ := bind_ok_inv _ _ _ h19
      rcases cf_inv31 _ hcf3 with ⟨u3,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      swap
      · exact (fail_inv31 e _ _ _ h20).elim
      obtain ⟨i3,hb3,h21⟩ := bind_ok_inv _ _ _ h20
      obtain ⟨s3,hs3,h22⟩ := bind_ok_inv _ _ _ h21
      obtain rfl := lift_inv31 hs3
      obtain ⟨s4,hs4,h23⟩ := bind_ok_inv _ _ _ h22
      obtain rfl := lift_inv31 hs4
      have dne : core.num.U64.saturating_sub req accl ≠ 0#u64 := by simpa using deficit
      exact ⟨[i,i2,i3],rt2,i3,⟨rentVal,req,accl,hr0,hr1,Or.inr (Or.inl ⟨zero,dne,i,i2,i3,hi,hb2,hb3,rfl⟩)⟩,
        rfl,h23⟩
    · obtain ⟨c1',hc1,h11⟩ := bind_ok_inv _ _ _ h10
      obtain rfl := lift_inv31 hc1
      obtain ⟨i1,hb,h12⟩ := bind_ok_inv _ _ _ h11
      obtain ⟨s,hs,h13⟩ := bind_ok_inv _ _ _ h12
      obtain rfl := lift_inv31 hs
      obtain ⟨s1,hs1,h14⟩ := bind_ok_inv _ _ _ h13
      obtain rfl := lift_inv31 hs1
      obtain ⟨pair,hpair,h15⟩ := bind_ok_inv _ _ _ h14
      obtain ⟨r2,rt1,rfl⟩ : ∃ a b, pair = (a,b) := ⟨pair.1,pair.2,rfl⟩
      obtain ⟨cf2,hcf2,h16⟩ := bind_ok_inv _ _ _ h15
      rcases cf_inv31 _ hcf2 with ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      swap
      · exact (fail_inv31 e _ _ _ h16).elim
      obtain ⟨i2,hb2,h17⟩ := bind_ok_inv _ _ _ h16
      obtain ⟨s2,hs2,h18⟩ := bind_ok_inv _ _ _ h17
      obtain rfl := lift_inv31 hs2
      obtain ⟨s3,hs3,h19⟩ := bind_ok_inv _ _ _ h18
      obtain rfl := lift_inv31 hs3
      have dz : core.num.U64.saturating_sub req accl = 0#u64 := by
        by_contra hne
        exact deficit (bne_iff_ne.mpr hne)
      exact ⟨[i1,i2],rt1,i2,⟨rentVal,req,accl,hr0,hr1,Or.inr (Or.inr ⟨zero,dz,i1,i2,hb,hb2,rfl⟩)⟩,rfl,h19⟩

#print axioms helper_shape31
end AspisRefine.BorrowFix31
end
