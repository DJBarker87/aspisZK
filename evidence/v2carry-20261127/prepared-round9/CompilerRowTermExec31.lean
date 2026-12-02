import CompilerRowTermCube31
import CompilerRowWrapper30
import I3PartialHypS7
import CompilerRowPartialZero23S7
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- On a spend input the transition of the typed public is the compile's own public statement. -/
theorem transition_eq31 (pub : r0.Public) (compiled : I1.Compilation) (hspend : SpendInputPair28 pub compiled)
    (pv : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
    (h : r0.Public.transition pub = ok pv) : pv = compiled.public_statement := by
  rcases hspend with ⟨p,w,ctx,s,he,hp⟩ | ⟨p,w,ctx,s,he,hp⟩
  · subst hp
    unfold r0.Public.transition r0.Public.semantic at h
    try simp only [] at h
    unfold private_public at h
    simp only [bind_ok] at h
    exact (Result.ok_injective h).symm
  · subst hp
    unfold r0.Public.transition r0.Public.semantic at h
    try simp only [] at h
    unfold withdrawal_public at h
    simp only [bind_ok] at h
    exact (Result.ok_injective h).symm

theorem sp_transition31 (pub : r0.Public) (compiled : I1.Compilation) (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (h : r0.Public.semantic pub = ok sp) : sp.transition = compiled.public_statement := by
  rcases hspend with ⟨p,w,ctx,s,he,hp⟩ | ⟨p,w,ctx,s,he,hp⟩
  · subst hp
    unfold r0.Public.semantic at h
    simp only [] at h
    unfold private_public at h
    have e := Result.ok_injective h
    subst e
    rfl
  · subst hp
    unfold r0.Public.semantic at h
    simp only [] at h
    unfold withdrawal_public at h
    have e := Result.ok_injective h
    subst e
    rfl

/-- The semantic packed polynomial (all lanes, with the public digest lanes) vanishes at every Boolean row, from the
spend input and the column agreements. -/
theorem sem_zero31 (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (platform : I1.PlatformWord64)
    (pub : r0.Public) (compiled : I1.Compilation) (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (columns : QColumns) (hag23 : ColumnsAgree23 columns compiled) (hagC : ColumnsAgreeCopy27 columns compiled)
    (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (rr / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (hagP : ColumnsAgreePartial23 columns compiled) (j : Nat) :
    (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z succ xor
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z) j).eval x = 0 := by
  rcases hspend with ⟨p,w,ctx,s,he,hpub⟩ | ⟨p,w,ctx,s,he,hpub⟩
  · subst hpub
    unfold r0.Public.semantic at hsp
    simp only [] at hsp
    exact terminal_summands_zero_transfer30 std mapRow optU32 andT platform p w ctx s compiled he sp hsp columns hag23 hagC
      point z succ xor x rr hr0 hp hz hs hx hagP j
  · subst hpub
    unfold r0.Public.semantic at hsp
    simp only [] at hsp
    exact terminal_summands_zero_withdrawal30 std mapRow optU32 andW platform p w ctx s compiled he sp hsp columns hag23 hagC
      point z succ xor x rr hr0 hp hz hs hx hagP j

#print axioms transition_eq31
#print axioms sp_transition31
#print axioms sem_zero31
end I3
