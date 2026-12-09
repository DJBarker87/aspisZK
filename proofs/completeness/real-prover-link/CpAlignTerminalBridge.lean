import PlatformWord
import CpAlignSemRounds
import CpVerifTerminal
import AspisSemanticPublicProjection

/-!
# CpAlign Stage 24a: Closed Terminal Bridge via `CpVerifTerminal` (`CpAlignTerminalBridge`)

Discharges the `hterm` hypothesis of `CpAlignSemRounds.{rustSem_oracle_eq_oracle23,
rustSem_round_eq_interpolate23}` with **ZERO `TerminalCrossEmission` assumption**, directly
using `gm-cpverif`'s sealed `CpVerif.TerminalBridge.x1_terminal_qm31_ok_implies_pa` and
`AspisRefine.Semantic.terminal_qm31_model_refines`:

1. `pa_r0_semantic_eq_sourceSemantic`:
   `ProverAspis...r0.Public.semantic (I3.publicOf32 c.payment c.compiled) = ok (CompileB.sourceSemantic c.payment c.compiled)`.
2. `digestPublicCanonical_of_canonSemanticPublic` & `pubCanon_of_canonSemanticPublic`:
   extracts both `I3.DigestPublicCanonical` (for `I3.complete_terminal_parts_polynomial`) and
   `AspisRefine.TerminalW7.PubCanon` (for `AspisRefine.Semantic.terminal_qm31_model_refines`)
   from `CpVerif.TerminalBridge.CanonPublicFee`.
3. `absQM31_terminal_eq_of_same_model_pub`:
   any two `AspisX1...r0.Public` encodings whose `semanticPublic` projects to the same
   `R0P.Public WideExact` produce the exact same `absQM31` output on `r0.Public.terminal_qm31`.
4. **`honestTermFn_eq_sourceTerminal_closed`**:
   proves `qm31Equiv.symm (honestTermFn ... pre claims pt) = CompileB.sourceTerminal c.payment c.compiled ...`
   directly from `CpVerif.TerminalBridge.x1_terminal_qm31_ok_implies_pa` +
   `I3.complete_terminal_parts_polynomial` + `I3.completeTerminal_congr42` (marking
   `I3.completeTerminalPolynomial` locally irreducible to avoid kernel/elaborator blowup).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Result Polynomial
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1 hiding childIndex
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.IdentifyW6 AspisRefine.TerminalW7 AspisRefine.TerminalW10
open AspisRefine.Semantic
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick PTOP.ComposeArithmetic23P PTOP.EarlyRows
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink.VerifyBridge CpVerif CpVerif.TerminalBridge

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal pvG Native.domain
  NonVacuityW12.honestTrace honestReg I3.completeTerminalPolynomial

/-! ## 1. `r0.Public.semantic` and Canonicity Projections -/

theorem pa_r0_semantic_eq_sourceSemantic (c : CompiledPayment) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (I3.publicOf32 c.payment c.compiled) =
      ok (CompileB.sourceSemantic c.payment c.compiled) := by
  cases c.payment with
  | PrivateTransfer p => rfl
  | Withdrawal p => rfl

private theorem baseWord42_canon (x : M31Exact) : PVQM31.CanonM31 (I3.baseWord42 x) :=
  ZMod.val_lt x

private theorem emittedRep42_canon_tb (z : QM31Exact) :
    PVQM31.CanonQM31 (I3.emittedRep42 z) :=
  ⟨⟨baseWord42_canon z.re.re, baseWord42_canon z.re.im⟩,
   ⟨baseWord42_canon z.im.re, baseWord42_canon z.im.im⟩⟩

private theorem rep_eq_trQM31_emittedRep42 (z : QM31Exact) :
    TerminalW7.rep z = trQM31 (I3.emittedRep42 z) := by
  apply CpVerif.absQM31_inj_x1 _ _ (TerminalW7.rep_canon z)
    ((CpVerif.canonQM31_iff _).mp (emittedRep42_canon_tb z))
  rw [TerminalW7.abs_rep]
  exact (I3.abs_emittedRep42 z).symm

theorem digestPublicCanonical_of_canonSemanticPublic
    (sp : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (h : CanonSemanticPublic sp) :
    I3.DigestPublicCanonical sp where
  anchor q hq := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.anchor ⟨j, by have := sp.anchor.property; scalar_tac⟩
  nullifier q hq := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.nullifier ⟨j, by have := sp.nullifier.property; scalar_tac⟩
  recipient a ha q hq := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.recipient a ha ⟨j, by have := a.property; scalar_tac⟩
  change q hq := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.change ⟨j, by have := sp.change.property; scalar_tac⟩
  frontier a ha q hq := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.frontier ⟨k, by have := sp.transition.live_snapshot.frontier.property; scalar_tac⟩
      ⟨j, by have := (sp.transition.live_snapshot.frontier.val[k]'hk).property; scalar_tac⟩
  next_root q hq := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.next_root ⟨j, by have := sp.transition.candidate_afterstate.next_root.property; scalar_tac⟩
  next_frontier a ha q hq := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact h.next_frontier ⟨k, by have := sp.transition.candidate_afterstate.next_frontier.property; scalar_tac⟩
      ⟨j, by have := (sp.transition.candidate_afterstate.next_frontier.val[k]'hk).property; scalar_tac⟩

theorem pubCanon_of_canonSemanticPublic
    (sp : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (h : CanonSemanticPublic sp) :
    TerminalW7.PubCanon (trSemanticPublic sp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    have hlt : j.val < sp.anchor.val.length := by rw [sp.anchor.property]; exact j.isLt
    change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt sp.anchor j)
    simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt] using h.anchor ⟨j.val, hj⟩
  · intro j
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    have hlt : j.val < sp.nullifier.val.length := by rw [sp.nullifier.property]; exact j.isLt
    change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt sp.nullifier j)
    simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt] using h.nullifier ⟨j.val, hj⟩
  · intro v hv j
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    cases hr : sp.recipient with
    | none => simp [trSemanticPublic, hr] at hv
    | some a =>
      simp [trSemanticPublic, hr] at hv
      subst hv
      have hlt : j.val < a.val.length := by rw [a.property]; exact j.isLt
      change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt a j)
      simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt] using h.recipient a hr ⟨j.val, hj⟩
  · intro j
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    have hlt : j.val < sp.change.val.length := by rw [sp.change.property]; exact j.isLt
    change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt sp.change j)
    simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt] using h.change ⟨j.val, hj⟩
  · intro k j
    have hk : k.val < 20 := by have := k.isLt; scalar_tac
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    have hkl : k.val < sp.transition.live_snapshot.frontier.val.length := by
      rw [sp.transition.live_snapshot.frontier.property]; exact k.isLt
    have hjl : j.val < (sp.transition.live_snapshot.frontier.val[k.val]'hkl).val.length := by
      rw [(sp.transition.live_snapshot.frontier.val[k.val]'hkl).property]; exact j.isLt
    change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt
      (AspisRefine.Semantic.arrayAt sp.transition.live_snapshot.frontier k) j)
    simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hkl, List.getElem?_eq_getElem hjl] using
      h.frontier ⟨k.val, hk⟩ ⟨j.val, hj⟩
  · intro j
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    have hlt : j.val < sp.transition.candidate_afterstate.next_root.val.length := by
      rw [sp.transition.candidate_afterstate.next_root.property]; exact j.isLt
    change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt
      sp.transition.candidate_afterstate.next_root j)
    simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt] using h.next_root ⟨j.val, hj⟩
  · intro k j
    have hk : k.val < 20 := by have := k.isLt; scalar_tac
    have hj : j.val < 8 := by have := j.isLt; scalar_tac
    have hkl : k.val < sp.transition.candidate_afterstate.next_frontier.val.length := by
      rw [sp.transition.candidate_afterstate.next_frontier.property]; exact k.isLt
    have hjl : j.val < (sp.transition.candidate_afterstate.next_frontier.val[k.val]'hkl).val.length := by
      rw [(sp.transition.candidate_afterstate.next_frontier.val[k.val]'hkl).property]; exact j.isLt
    change PVQM31.CanonM31 (AspisRefine.Semantic.arrayAt
      (AspisRefine.Semantic.arrayAt sp.transition.candidate_afterstate.next_frontier k) j)
    simpa [AspisRefine.Semantic.arrayAt, Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hkl, List.getElem?_eq_getElem hjl] using
      h.next_frontier ⟨k.val, hk⟩ ⟨j.val, hj⟩
  · exact h.asset_id
  · exact h.withdrawal_amount

/-! ## 2. Same-Model-Public Equality for `AspisX1...terminal_qm31` -/

private theorem semanticPublic_eq_of_mapPublic_maskEmbed
    (sp1 sp2 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (heq : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic sp1) =
      AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic sp2)) :
    AspisRefine.Semantic.semanticPublic sp1 = AspisRefine.Semantic.semanticPublic sp2 := by
  have hinj : Function.Injective AspisRefine.Semantic.maskEmbed :=
    AspisRefine.WideW1X.liftQ.injective
  have hv := congrArg R0P.Public.variant heq
  have ha := congrArg R0P.Public.anchor heq
  have hn := congrArg R0P.Public.nullifier heq
  have has := congrArg R0P.Public.assetId heq
  have hr := congrArg R0P.Public.recipient heq
  have hch := congrArg R0P.Public.change heq
  have hwa := congrArg R0P.Public.withdrawalAmount heq
  have hnpi := congrArg R0P.Public.nextPairIndex heq
  have hfr := congrArg R0P.Public.snapshotFrontier heq
  have hnr := congrArg R0P.Public.nextRoot heq
  have hnf := congrArg R0P.Public.nextFrontier heq
  have hpool := congrArg R0P.Public.pool heq
  have hdd := congrArg R0P.Public.deploymentDomain heq
  have hdest := congrArg R0P.Public.destination heq
  have hfee := congrArg R0P.Public.fee_amount heq
  have hpay := congrArg R0P.Public.fee_payout_token_account heq
  have hdel := congrArg R0P.Public.delivery_digest heq
  have haseq := congrArg R0P.Public.anchor_sequence heq
  cases h1 : AspisRefine.Semantic.semanticPublic sp1 with
  | mk v1 a1 n1 as1 r1 ch1 wa1 npi1 fr1 nr1 nf1 pool1 dd1 dest1 fee1 pay1 del1 aseq1 =>
    cases h2 : AspisRefine.Semantic.semanticPublic sp2 with
    | mk v2 a2 n2 as2 r2 ch2 wa2 npi2 fr2 nr2 nf2 pool2 dd2 dest2 fee2 pay2 del2 aseq2 =>
      rw [h1, h2] at hv ha hn has hr hch hwa hnpi hfr hnr hnf hpool hdd hdest hfee hpay hdel haseq
      dsimp only [AspisR1.SpendDataMap.mapPublic, AspisR1.SpendDataMap.digest] at hv ha hn has hr hch hwa hnpi hfr hnr hnf hpool hdd hdest hfee hpay hdel haseq
      congr 1
      · funext j; exact hinj (congrFun ha j)
      · funext j; exact hinj (congrFun hn j)
      · exact hinj has
      · cases r1 <;> cases r2 <;> simp_all
        funext j; exact hinj (congrFun hr j)
      · funext j; exact hinj (congrFun hch j)
      · cases wa1 <;> cases wa2 <;> simp_all
      · funext k j; exact hinj (congrFun (congrFun hfr k) j)
      · funext j; exact hinj (congrFun hnr j)
      · funext k j; exact hinj (congrFun (congrFun hnf k) j)

theorem absQM31_terminal_eq_of_same_model_pub
    (pub1 pub2 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (sp1 sp2 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hsem1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub1 = .ok sp1)
    (hsem2 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub2 = .ok sp2)
    (pc1 : TerminalW7.PubCanon sp1) (pc2 : TerminalW7.PubCanon sp2)
    (hsame : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic sp1) =
      AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic sp2))
    (claims : Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array AspisX1.aspis_core.field.QM31 10#usize)
    (ch : AspisX1.aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ r j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (AspisRefine.Semantic.arrayAt claims r) j))
    (cp : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt point j))
    (clam : AspisRefine.CanonQM31 ch.lambda) (cchi : AspisRefine.CanonQM31 ch.chi)
    (ctheta : AspisRefine.CanonQM31 ch.theta)
    (czc : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt ch.zc j))
    (cmu : AspisRefine.CanonQM31 ch.mu)
    (out1 out2 : AspisX1.aspis_core.field.QM31)
    (h1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub1 claims point ch = .ok (.Ok out1))
    (h2 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub2 claims point ch = .ok (.Ok out2)) :
    AspisRefine.absQM31 out1 = AspisRefine.absQM31 out2 := by
  have hdig1 := fun (o : AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (s : AspisRefine.Semantic.Selectors)
      (hz : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt o.z j))
      (_ : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt o.succ_z j))
      (_ : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt o.xor12_z j))
      (hh : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.high j))
      (hl : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.low j)) =>
    AspisRefine.Semantic.SemBFact_public_digest_packed sp1 o s hh hl hz
      pc1.1 pc1.2.1 pc1.2.2.1 pc1.2.2.2.1 pc1.2.2.2.2.1 pc1.2.2.2.2.2.1 pc1.2.2.2.2.2.2.1
  have hdig2 := fun (o : AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (s : AspisRefine.Semantic.Selectors)
      (hz : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt o.z j))
      (_ : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt o.succ_z j))
      (_ : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt o.xor12_z j))
      (hh : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.high j))
      (hl : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt s.low j)) =>
    AspisRefine.Semantic.SemBFact_public_digest_packed sp2 o s hh hl hz
      pc2.1 pc2.2.1 pc2.2.2.1 pc2.2.2.2.1 pc2.2.2.2.2.1 pc2.2.2.2.2.2.1 pc2.2.2.2.2.2.2.1
  have hm1 := (AspisRefine.Semantic.terminal_qm31_model_refines
    sp1 claims point ch cc cp ctheta pc1.2.2.2.2.2.2.2.1 pc1.2.2.2.2.2.2.2.2 hdig1
    (AspisRefine.Semantic.SemBFact_evaluate_with_selectors sp1 ch.lambda ch.chi clam cchi)
    pub1 hsem1 czc cmu out1 h1).2
  have hm2 := (AspisRefine.Semantic.terminal_qm31_model_refines
    sp2 claims point ch cc cp ctheta pc2.2.2.2.2.2.2.2.1 pc2.2.2.2.2.2.2.2.2 hdig2
    (AspisRefine.Semantic.SemBFact_evaluate_with_selectors sp2 ch.lambda ch.chi clam cchi)
    pub2 hsem2 czc cmu out2 h2).2
  rw [hm1, hm2, semanticPublic_eq_of_mapPublic_maskEmbed sp1 sp2 hsame]

/-! ## 3. Main Closed Terminal Bridge (`honestTermFn_eq_sourceTerminal_closed`) -/

/-- **Stage 24a — Closed Terminal Evaluator Alignment (ZERO `TerminalCrossEmission` assumption)**:
Proves `honestTermFn` (G32) equals `CompileB.sourceTerminal` (PVSim) directly via `gm-cpverif`'s
sealed `CpVerif.TerminalBridge.x1_terminal_qm31_ok_implies_pa`! -/
theorem honestTermFn_eq_sourceTerminal_closed
    (platform : I1.PlatformWord64)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (c : CompiledPayment)
    (x : R0P.Public SemanticPublicWire.M31)
    (out : alloc.vec.Vec U8) (pub : AspisRR.Public)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (I3.publicOf32 c.payment c.compiled) = ok (.Ok out))
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map byteAbs) = some pub)
    (hparse : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (hchecks_pa : TerminalW10.PublicChecks
      (trSemanticPublic (CompileB.sourceSemantic c.payment c.compiled)))
    (pubR : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (spX1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hsem : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pubR = .ok spX1)
    (hpub_sw : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic spX1) = AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon spX1) (checks : TerminalW10.PublicChecks spX1)
    (pre : Fin 14 → QM31Exact)
    (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact) :
    qm31Equiv.symm (honestTermFn pubR spX1 hsem pc checks pre claims pt) =
      CompileB.sourceTerminal c.payment c.compiled
        (fun p l => qm31Equiv.symm (claims p (uLane l)))
        (List.ofFn (fun i => qm31Equiv.symm (pt i)))
        (semChalOfPre pre) := by
  let pubPA := I3.publicOf32 c.payment c.compiled
  let spPA := CompileB.sourceSemantic c.payment c.compiled
  have hsemPA : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pubPA = ok spPA :=
    pa_r0_semantic_eq_sourceSemantic c
  have hpubFee : CanonPublicFee pubPA := canonPublicFee_of_pa_public_bytes pubPA out hout
  have hcsp : CanonSemanticPublic spPA := hpubFee.1 spPA hsemPA
  have hcpub : I3.DigestPublicCanonical spPA := digestPublicCanonical_of_canonSemanticPublic spPA hcsp
  have hpcPA : TerminalW7.PubCanon (trSemanticPublic spPA) := pubCanon_of_canonSemanticPublic spPA hcsp
  obtain ⟨spPA', hsemPA', hsemX1'⟩ := pa_public_semantic_eq_x1 pubPA
  have hsp_eq : spPA' = spPA := Result.ok_injective (hsemPA'.symm.trans hsemPA)
  subst hsp_eq
  -- Project `trPublic pubPA` to `pubE x` via `public_semantic_projection`
  have hx1_pb : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (trPublic pubPA) = ok (.Ok out) := by
    have hmap_id : ∀ v : alloc.vec.Vec U8, mapVec id v = v := by
      intro v; cases v with | mk s => cases s; simp [mapVec]
    have h := (pa_public_bytes_lift pubPA (.Ok out) hout).1
    simpa [HasTr.tr, mapCoreResult, hmap_id] using h
  have habs_pub : AspisRefine.Semantic.absPublic (trPublic pubPA) = .ok (some pub) := by
    unfold AspisRefine.Semantic.absPublic
    rw [hx1_pb, bind_ok]
    exact congrArg Result.ok hpubOf
  have hproj := AspisRefine.Semantic.public_semantic_projection (trPublic pubPA) pub
    (trSemanticPublic spPA) x habs_pub hsemX1' hparse
  have hsame : AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic spX1) =
      AspisR1.SpendDataMap.mapPublic AspisRefine.Semantic.maskEmbed
        (AspisRefine.Semantic.semanticPublic (trSemanticPublic spPA)) := by
    rw [hpub_sw, hproj.2.2]
  -- Build canonical PA arrays for `claims`, `pt`, `pre`
  let claimsPA3 : Array (Array ProverAspis.aspis_core.field.QM31 29#usize) 3#usize :=
    Array.from (List.ofFn (fun i : Fin 3 =>
      Array.from (List.ofFn (fun j : Fin 29 => I3.emittedRep42 (claims i j))) (by simp))) (by simp)
  let pointPA : Array ProverAspis.aspis_core.field.QM31 10#usize :=
    Array.from (List.ofFn (fun k : Fin 10 => I3.emittedRep42 (pt k))) (by simp)
  let zcPA : Array ProverAspis.aspis_core.field.QM31 10#usize :=
    Array.from (List.ofFn (fun k : Fin 10 => I3.emittedRep42 (pre ⟨3 + k.val, by omega⟩))) (by simp)
  let chPA : ProverAspis.aspis_core.state_only_prefix.r0.Challenges :=
    { lambda := I3.emittedRep42 (pre 0), chi := I3.emittedRep42 (pre 1),
      theta := I3.emittedRep42 (pre 2), zc := zcPA,
      mu := I3.emittedRep42 (pre 13), eta := I3.emittedRep42 0 }
  have hcanon_claims3 : HasCanon.canon claimsPA3 := by
    intro row hrow el hel
    simp only [claimsPA3, Array.from_val, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    simp only [Array.from_val, List.mem_ofFn] at hel
    obtain ⟨j, rfl⟩ := hel
    exact emittedRep42_canon_tb _
  have hcanon_point : HasCanon.canon pointPA := by
    intro el hel
    simp only [pointPA, Array.from_val, List.mem_ofFn] at hel
    obtain ⟨k, rfl⟩ := hel
    exact emittedRep42_canon_tb _
  have hcanon_zc : HasCanon.canon zcPA := by
    intro el hel
    simp only [zcPA, Array.from_val, List.mem_ofFn] at hel
    obtain ⟨k, rfl⟩ := hel
    exact emittedRep42_canon_tb _
  have hcanon_ch : CanonChallenges chPA :=
    ⟨emittedRep42_canon_tb _, emittedRep42_canon_tb _, emittedRep42_canon_tb _,
     hcanon_zc, emittedRep42_canon_tb _, emittedRep42_canon_tb _⟩
  -- Match `claimsA`, `pointA`, `honestChal pre` with `mapArray ... claimsPA3`, `mapArray trQM31 pointPA`, `trChallenges chPA`
  let claimsA : Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize :=
    TerminalW7.arrOf (fun i => TerminalW7.arrOf (fun j =>
      TerminalW7.rep (claims ⟨i.val, by have := i.isLt; scalar_tac⟩ ⟨j.val, by have := j.isLt; scalar_tac⟩)))
  let pointA : Array AspisX1.aspis_core.field.QM31 10#usize :=
    TerminalW7.arrOf (fun k => TerminalW7.rep (pt ⟨k.val, by have := k.isLt; scalar_tac⟩))
  have hclaims_eq : claimsA = mapArray (mapArray trQM31) claimsPA3 := by
    apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp [claimsA, TerminalW7.arrOf, mapArray, claimsPA3])
    intro i hi1 hi2
    apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp [claimsA, TerminalW7.arrOf, mapArray, claimsPA3])
    intro j hj1 hj2
    simp only [claimsA, TerminalW7.arrOf, mapArray_val, claimsPA3, Array.from_val,
      List.getElem_map, List.getElem_ofFn, rep_eq_trQM31_emittedRep42]
  have hpoint_eq : pointA = mapArray trQM31 pointPA := by
    apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp [pointA, TerminalW7.arrOf, mapArray, pointPA])
    intro k hk1 hk2
    simp only [pointA, TerminalW7.arrOf, mapArray_val, pointPA, Array.from_val,
      List.getElem_map, List.getElem_ofFn, rep_eq_trQM31_emittedRep42]
  have hch_eq : honestChal pre = trChallenges chPA := by
    have hzc_eq : (honestChal pre).zc = mapArray trQM31 zcPA := by
      apply array_eq_of_val_eq_l; apply List.ext_getElem (by simp [honestChal, TerminalW7.arrOf, mapArray, zcPA])
      intro k hk1 hk2
      simp only [honestChal, TerminalW7.arrOf, mapArray_val, zcPA, Array.from_val,
        List.getElem_map, List.getElem_ofFn, rep_eq_trQM31_emittedRep42]
    unfold trChallenges
    dsimp only [chPA]
    rw [← hzc_eq]
    unfold honestChal
    simp only [rep_eq_trQM31_emittedRep42]
  -- Run `TerminalW10.terminal_qm31_total` on BOTH `pubR` (giving `honestTermFn`) and `trPublic pubPA`
  have hccA : ∀ i j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (AspisRefine.Semantic.arrayAt claimsA i) j) :=
    fun i j => by simp only [claimsA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
  have hcpA : ∀ k, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt pointA k) :=
    fun k => by simp only [pointA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
  have hczcA : ∀ k, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (honestChal pre).zc k) :=
    fun k => by simp only [honestChal, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _
  have hspec1 := Classical.choose_spec (TerminalW10.terminal_qm31_total
    pubR spX1 hsem pc checks claimsA pointA (honestChal pre) hccA hcpA
    (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) hczcA (TerminalW7.rep_canon _))
  obtain ⟨out2, hout2, -⟩ := TerminalW10.terminal_qm31_total
    (trPublic pubPA) (trSemanticPublic spPA) hsemX1' hpcPA hchecks_pa claimsA pointA (honestChal pre)
    hccA hcpA (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) hczcA (TerminalW7.rep_canon _)
  have habs_sw_pa : honestTermFn pubR spX1 hsem pc checks pre claims pt =
      AspisRefine.absQM31 out2 :=
    absQM31_terminal_eq_of_same_model_pub pubR (trPublic pubPA)
      spX1 (trSemanticPublic spPA) hsem hsemX1' pc hpcPA hsame claimsA pointA (honestChal pre)
      hccA hcpA (TerminalW7.rep_canon _) (TerminalW7.rep_canon _) (TerminalW7.rep_canon _)
      hczcA (TerminalW7.rep_canon _) _ out2 hspec1.1 hout2
  -- Bridge X1 → PA via `CpVerif.TerminalBridge.x1_terminal_qm31_ok_implies_pa`!
  rw [hclaims_eq, hpoint_eq, hch_eq] at hout2
  obtain ⟨hpa_term, -⟩ := x1_terminal_qm31_ok_implies_pa hco htz
    pubPA hpubFee claimsPA3 pointPA chPA out2
    hcanon_claims3 hcanon_point hcanon_ch hout2
  -- Extract `ProverAspis...terminal_parts` from `hpa_term`
  let sel_fn : Fin 84 → ProverAspis.aspis_core.field.QM31 := fun i =>
    I3.emittedRep42 (claims ⟨i.val / 28, by omega⟩ ⟨i.val % 28, by omega⟩)
  have hsel_call : ∀ i : Fin 84,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        claimsPA3 (UScalar.ofNatCore i.val (by scalar_tac)) = ok (sel_fn i, claimsPA3) := by
    intro i
    have hi : i.val < 84 := i.isLt
    have hdiv_lt : i.val / 28 < 3 := by omega
    have hrem_lt : i.val % 28 < 28 := by omega
    let ud : Usize := UScalar.ofNatCore (i.val / 28) (by scalar_tac)
    let ur : Usize := UScalar.ofNatCore (i.val % 28) (by scalar_tac)
    have hdiv : (UScalar.ofNatCore i.val (by scalar_tac) : Usize) / 28#usize = ok ud := by
      obtain ⟨r, hr, hrv⟩ := UScalar.div_spec (x := UScalar.ofNatCore i.val (by scalar_tac)) (y := 28#usize) (by decide)
      have : r = ud := UScalar.eq_of_val_eq (by simpa [ud] using hrv)
      rw [← this]; exact hr
    have hrem : (UScalar.ofNatCore i.val (by scalar_tac) : Usize) % 28#usize = ok ur := by
      obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.rem_spec (x := UScalar.ofNatCore i.val (by scalar_tac)) (y := 28#usize) (by decide))
      have : r = ur := UScalar.eq_of_val_eq (by simpa [ur] using hrv)
      rw [← this]; exact hr
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
    rw [hdiv, bind_ok, hrem, bind_ok,
      array_index_usize_eq claimsPA3 ud (by simp [ud]; omega), bind_ok,
      array_index_usize_eq _ ur (by simp [ur]; omega), bind_ok]
    simp only [claimsPA3, sel_fn, Array.from_val, List.getElem_ofFn, ud, ur, UScalar.ofNatCore_val_eq]
  obtain ⟨selected, hsel_pa, esel_pa⟩ := CpVerif.PackedBridge.pa_from_fn_eval 84#usize
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    claimsPA3 sel_fn hsel_call
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31 at hpa_term
  rw [hsel_pa, bind_ok, hsemPA, bind_ok] at hpa_term
  obtain ⟨tp_res, htp_res, hmap_res⟩ := CpLink.VerifyBridge.res_bind_eq_ok hpa_term
  cases tp_res with
  | Err e =>
    simp [core.result.Result.map, core.result.Result.map_err,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_2.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestSemanticTerminalErrorV1Error.call_once] at hmap_res
  | Ok tup =>
    rcases tup with ⟨outPA, aPA, mPA, gPA⟩
    have houtPA_eq : outPA = untrQM31 out2 := by
      simp [core.result.Result.map, core.result.Result.map_err,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleQM31ArrayQM3116ArrayQM3110QM31QM31.call_once] at hmap_res
      exact hmap_res
    subst houtPA_eq
    -- Step 3: Evaluate `outPA` via `I3.complete_terminal_parts_polynomial` + `I3.completeTerminal_congr42`
    have hcanon_sel : ∀ q ∈ selected.val, PVQM31.CanonQM31 q := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hj84 : j < (84#usize).val := by rw [← selected.property]; exact hj
      rw [esel_pa ⟨j, hj84⟩]
      exact emittedRep42_canon_tb _
    let pPoly : Nat → Polynomial QM31Exact := fun j =>
      if hj : j < 84 then C (claims ⟨j / 28, by omega⟩ ⟨j % 28, by omega⟩) else 0
    let coordPoly : Nat → Polynomial QM31Exact := fun j =>
      if hj : j < 10 then C (pt ⟨j, hj⟩) else 0
    have ep : ∀ j, j < 84 → (pPoly j).eval 0 = PVQM31.absQM31 selected[j]! := by
      intro j hj
      have hj' : j < selected.val.length := by rw [selected.property]; exact hj
      simp only [pPoly, hj, ↓reduceDIte, Polynomial.eval_C, Array.getElem!_Nat_eq,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        esel_pa ⟨j, hj⟩, sel_fn, I3.abs_emittedRep42]
    have ecoord : ∀ j, j < 10 → (coordPoly j).eval 0 = PVQM31.absQM31 pointPA[j]! := by
      intro j hj
      simp only [coordPoly, hj, ↓reduceDIte, Polynomial.eval_C, pointPA, Array.getElem!_Nat_eq,
        Array.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, Option.getD_some,
        I3.abs_emittedRep42]
    have hfee_canon : PVQM31.CanonM31 spPA.fee_amount := by
      have hlt : spPA.fee_amount.val < 2 ^ 30 := hpubFee.2 spPA hsemPA
      change spPA.fee_amount.val < 2147483647
      omega
    obtain ⟨-, houtPA_poly⟩ := I3.complete_terminal_parts_polynomial platform
      spPA ⟨hcpub, hfee_canon⟩ selected pointPA chPA.lambda chPA.chi chPA.theta chPA.mu
      (untrQM31 out2) gPA zcPA hcanon_zc (emittedRep42_canon_tb _)
      aPA mPA hcanon_sel hcanon_point (emittedRep42_canon_tb _) (emittedRep42_canon_tb _)
      (emittedRep42_canon_tb _) hcsp.asset_id hcsp.withdrawal_amount
      pPoly coordPoly 0 ep ecoord htp_res
    have habs_untr : PVQM31.absQM31 (untrQM31 out2) = AspisRefine.absQM31 out2 := rfl
    rw [habs_sw_pa, ← habs_untr, houtPA_poly]
    unfold CompileB.sourceTerminal I3.terminal40
    change qm31Equiv.symm _ = _
    have hchi : PVQM31.absQM31 chPA.chi = pre 1 := I3.abs_emittedRep42 _
    have htheta : PVQM31.absQM31 chPA.theta = pre 2 := I3.abs_emittedRep42 _
    have hmu : PVQM31.absQM31 chPA.mu = pre 13 := I3.abs_emittedRep42 _
    have hzc : (fun i : Fin 10 => PVQM31.absQM31 zcPA[i.val]!) = fun i => pre ⟨3 + i.val, by omega⟩ := by
      funext i
      simp only [zcPA, Array.getElem!_Nat_eq, Array.from_val, List.getElem!_eq_getElem?_getD,
        List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some, I3.abs_emittedRep42]
    have hcongr : I3.completeTerminalPolynomial spPA
        chPA.lambda (PVQM31.absQM31 chPA.chi) (PVQM31.absQM31 chPA.theta) (PVQM31.absQM31 chPA.mu)
        (fun i => PVQM31.absQM31 zcPA[i.val]!) pPoly coordPoly =
        I3.completeTerminalPolynomial spPA
        (I3.emittedRep42 (pre 0)) (pre 1) (pre 2) (pre 13)
        (fun i => pre ⟨3 + i.val, by omega⟩)
        (I3.claims40 (I3.terminalTransport42 PTOP.Satisfier.base (I3.canonicalEmbedding42 PTOP.Satisfier.base))
          (fun p l => qm31Equiv.symm (claims p (uLane l))))
        (fun i => C ((List.ofFn (fun j => qm31Equiv.symm (pt j))).getD i 0)) := by
      rw [hchi, htheta, hmu, hzc]
      apply I3.completeTerminal_congr42
      · intro w hw l hl
        have hlt : w * 28 + l < 84 := by omega
        have hdiv : (w * 28 + l) / 28 = w := by omega
        have hmod : (w * 28 + l) % 28 = l := by omega
        simp only [pPoly, I3.claims40, hlt, hdiv, hmod, hw, hl, ↓reduceDIte]
        have hul : uLane ⟨l, by omega⟩ = ⟨l, by omega⟩ := by unfold uLane; simp [hl]
        rw [hul]; rfl
      · have hlt : (26 : Nat) < 84 := by decide
        have hdiv : (26 : Nat) / 28 = 0 := by decide
        have hmod : (26 : Nat) % 28 = 26 := by decide
        simp only [pPoly, I3.claims40, hlt, hdiv, hmod, ↓reduceDIte,
          show ¬ (26 < 16) by decide, ↓reduceIte]
        have hul : uLane (16 : Fin 17) = 26 := by unfold uLane; simp
        rw [hul]; rfl
      · intro i
        simp only [coordPoly, i.isLt, ↓reduceDIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
        rfl
    exact congrArg (fun p : Polynomial QM31Exact => qm31Equiv.symm (p.eval 0)) hcongr

end CpAlign
end
