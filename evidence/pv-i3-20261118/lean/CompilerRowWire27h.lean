import CompilerRowWire27g
import CompilerRowInactive26f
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

/-- Lane identification of the copy opening polynomials (item 4).  The oracle's copy summand reads the sixteen
opening lanes as `selectedOpeningPolynomial claims 0` and the helper lane as `claims 26`, where `claims` is the
flattened `actualSelectedPolynomial columns pt` (`completeCompositionPolynomial`).  Both are `claimAtPolynomial` at
statement 0, by `flattenPolynomial_cell` (`0 * 28 + i = i`). -/
theorem hz_lane27 (columns : QColumns) (pt : Fin 10 → Polynomial QM31Exact) (i : Nat) (hi : i < 16) :
    selectedOpeningPolynomial (actualSelectedPolynomial columns pt) 0 i = claimAtPolynomial columns pt 0 i := by
  unfold selectedOpeningPolynomial guardedPolynomial actualSelectedPolynomial
  rw [if_pos hi]
  have := flattenPolynomial_cell (claimAtPolynomial columns pt) 0 i (by omega) (by omega)
  simpa using this

theorem hph_lane27 (columns : QColumns) (pt : Fin 10 → Polynomial QM31Exact) :
    actualSelectedPolynomial columns pt 26 = claimAtPolynomial columns pt 0 26 := by
  unfold actualSelectedPolynomial
  have := flattenPolynomial_cell (claimAtPolynomial columns pt) 0 26 (by omega) (by omega)
  simpa using this

/-- Copy summand at every Boolean row, with the per-execution wiring DERIVED from the emitted prove entry's
successful return.  Antecedents: adopted rows (`StdVecReserveContents`, `sort_unstable`, `dedup`, `trailing_zeros`,
`Vec::as_slice`; all owner-adopted 16 November); the named exclusion (allocation failure) is not a hypothesis;
`hrun`, the emitted entry `prove_masked_with_attempt` returned `Ok` (per execution); `hbind`, the caller's binding of
`pub` to `compiled` (an input-validity fact: the two are independent arguments of the entry, see `CallerBound27`);
`hsp`, `sp` is the terminal's semantic public statement of `pub`; the Boolean point hypothesis `hp` on the
coordinate polynomials.  DERIVED here (no longer hypotheses): helper wiring `hs4 hap hh1 hsem`, `hag`, `hhelper`, the
lane identifications `hz hph`, the variant join `hvar`/`hsame`, `BankShape` of both banks (I1 `i1_target` on the
compile entry), canonical `lambda` and `chi` (`qm31_sample`). -/
theorem copy_summand_zero27 (platform : I1.PlatformWord64)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov)
    (dedupRow : StdVecDedupU16Adopted16Nov) (trailing : StdU16TrailingZerosAdopted16Nov)
    (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation)
    (variant : transport.Variant) (hash : H) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding : Array Std.U8 32#usize) (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (nonce_store : T2) (check : C) (ns : T2) (ck : C)
    (pa : (alloc.vec.Vec Std.U8) × prover.MaskedFixtureAudit)
    (hrun : prover.prove_masked_with_attempt dg chk st pub compiled variant hash context binding attempt
      nonce_store check = ok (core.result.Result.Ok pa, ns, ck))
    (hbind : CallerBound27 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact) (rr : Nat) (hr0 : rr < 1024)
    (hp : ∀ i, i < 10 → (coord i).eval x = if (rr / 2^(9-i)) % 2 = 0 then 0 else 1) :
    ∃ (built : host_semantic.BuiltSemantics H)
      (pv : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1),
      r0.Public.transition pub = ok pv ∧
      (copyOraclePolynomial built.challenges.lambda (absQM31 built.challenges.chi)
        (pointHighPolynomial coord) (pointLowPolynomial coord)
        (selectedOpeningPolynomial (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val)) 0)
        (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val) 26)
        pv.live_snapshot.next_pair_index (copyVariantModel sp.variant)).eval x = 0 := by
  obtain ⟨noised_c1, noised, material, applied, c1, d, g, h1p, pv, built, hv, s4, s6, h1, hcl, hap, hfrom, hlen,
    hlam, hchi, hpv, hhelp, hs4, hap2, hh1, hsem⟩ :=
    entry_wire27 platform asSlice dg chk st pub compiled variant hash context binding attempt nonce_store check ns ck
      pa hrun
  have hst := callerbound_storage27 pub compiled hbind
  have hframe := mask_frame_copy26 platform compiled noised_c1 noised material applied hcl hap
  have hag := columns_agree_copy26 platform compiled hst dg
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) noised applied.mask_only_c1 c1 h1 g d
    built.columns hfrom (fun i hi => le_of_eq (hlen i hi)) hsem hframe
  have hcan : I1.CanonicalCompilation compiled := by
    rcases hbind with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
    · exact (I1.i1_target platform).1 p w ctx s compiled he
    · exact (I1.i1_target platform).2 p w ctx s compiled he
  have hvar := callerbound_variant27 pub compiled hbind sp hsp
  refine ⟨built, pv, hpv, ?_⟩
  have key := copy_summand_zero_all26 platform contents sortRow dedupRow trailing compiled
    pv.live_snapshot.next_pair_index built.challenges.lambda built.challenges.chi hcan.1 hcan.2.1 hlam hchi hv hhelp
    (copyVariantModel sp.variant) hvar built.columns hag s4 (Array.to_slice h1p) s6 hs4 hap2 c1 h1 g d hh1 hsem
    coord (selectedOpeningPolynomial (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val)) 0)
    (actualSelectedPolynomial built.columns (fun i : Fin 10 => coord i.val) 26) x rr hr0 hp
    (fun i hi => hz_lane27 _ _ i hi) (hph_lane27 _ _)
  exact key

open Lean Elab Command in
/-- Fails if the named declaration's type mentions the rejected row. -/
elab "#no_rows72c " ids:ident* : command => do
  for id in ids do
    let n := id.getId
    let env ← getEnv
    let some ci := env.find? n | throwError "unknown {n}"
    if (ci.type.find? fun e => e.isConstOf `I2.StdVecReserveRows72Success).isSome then
      throwError "{n} mentions StdVecReserveRows72Success"
    logInfo m!"{n}: no StdVecReserveRows72Success in the statement"
#no_rows72c I3.copy_summand_zero27 I3.entry_wire27 I3.material_wire27 I3.build_wire27 I3.callerbound_variant27

#print axioms hz_lane27
#print axioms hph_lane27
#print axioms copy_summand_zero27
end I3
