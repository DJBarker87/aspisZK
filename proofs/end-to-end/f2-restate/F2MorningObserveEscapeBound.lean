import F2MorningRplEscapeBound
import F2LawConcrete

/-! Quantitative raw-SHA escape bound for the actual `observe` / `F2MorningHeadline`
campaign under `Law.sigmaD Phi (drawLaw sched rest b dom s c')`, at the unchanged
`idxTableCarrier` domain and for any off-domain SHA replacement. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open Classical HonestCall HonestCall.Rev2
open AspisE2E.F2Law AspisE2E.F2WitnessIdeal AspisE2E.F2Keyed
open AspisRRPageOut3Final7 AspisRRPageOut3Contract AspisRRPageOut
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRROwnFree
open AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRFastDec
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.PublicCampaign ManySpend.RrFix
open PTOP.Satisfier PTOP.R2L PTOP.R2L.C PTOP.R2L.S8 PTOP.R2L.Asm2 PTOP.R2L.FixClosure PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card

private theorem sigmaD_mass_le_const {I : Type} {D : I → Type}
    (Phi : Law I) (L : ∀ i, Law (D i)) (ev : (Σ i, D i) → Prop) (c : ℚ)
    (h : ∀ i ∈ Phi.weights.map Prod.fst, (L i).mass (fun d => ev ⟨i, d⟩) ≤ c) :
    (Law.sigmaD Phi L).mass ev ≤ c := by
  have hsum : ∀ (ws : List (I × ℚ)),
      (∀ z ∈ ws, 0 ≤ z.2) →
      (∀ z ∈ ws, (L z.1).mass (fun d => ev ⟨z.1, d⟩) ≤ c) →
      (ws.flatMap fun z => (L z.1).weights.map fun y => ((⟨z.1, y.1⟩ : Σ i, D i), z.2 * y.2)).foldr
        (fun x acc => (if ev x.1 then x.2 else 0) + acc) 0 ≤ (ws.map Prod.snd).sum * c := by
    intro ws
    induction ws with
    | nil => intros; simp
    | cons z ws ih =>
      intro hnn hle
      have h1 : (L z.1).mass (fun d => ev ⟨z.1, d⟩) ≤ c := hle z List.mem_cons_self
      have hz0 : 0 ≤ z.2 := hnn z List.mem_cons_self
      have hrec := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
        (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      have hhead :
          ((L z.1).weights.map fun y => ((⟨z.1, y.1⟩ : Σ i, D i), z.2 * y.2)).foldr
            (fun x acc => (if ev x.1 then x.2 else 0) + acc) 0 =
          z.2 * (L z.1).mass (fun d => ev ⟨z.1, d⟩) := by
        unfold Law.mass
        induction (L z.1).weights with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.foldr_cons, List.sum_cons, ihy]
          split_ifs <;> ring
      have hfold_app : ∀ (l1 l2 : List ((Σ i, D i) × ℚ)),
          (l1 ++ l2).foldr (fun x acc => (if ev x.1 then x.2 else 0) + acc) 0 =
          l1.foldr (fun x acc => (if ev x.1 then x.2 else 0) + acc) 0 +
          l2.foldr (fun x acc => (if ev x.1 then x.2 else 0) + acc) 0 := by
        intro l1 l2
        induction l1 with
        | nil => simp
        | cons a l1 ihl => simp only [List.cons_append, List.foldr_cons, ihl, add_assoc]
      simp only [List.flatMap_cons, hfold_app, hhead, List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hz0) hrec
  have hfold_sum : ∀ (l : List ((Σ i, D i) × ℚ)),
      (l.map fun x => if ev x.1 then x.2 else 0).sum =
      l.foldr (fun x acc => (if ev x.1 then x.2 else 0) + acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ihl => simp only [List.map_cons, List.sum_cons, List.foldr_cons, ihl]
  unfold Law.mass Law.sigmaD
  dsimp only
  rw [hfold_sum]
  have hle := hsum Phi.weights Phi.nonnegative (fun z hz => h z.1 (List.mem_map_of_mem hz))
  rw [Phi.normalized, one_mul] at hle
  exact hle

/-- Per-tape quantitative raw-SHA escape bound for the exact `observe` /
`F2MorningHeadline` campaign under any off-domain SHA replacement agreeing
with `d.oracle` on `dom`. -/
theorem observe_escape_bound_at_tape {I S UA W Aux : Type}
    (Phi : Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (i : I) (hi : i ∈ Phi.weights.map Prod.fst)
    (replace : TapeDraw sched i → Bytes → State)
    (hReplace : ∀ d q, q ∈ dom → replace d q = d.oracle q) :
    let rows := compiledRows (sched i)
    let fb := fixedFallback (sched i).length (hnonempty i)
    let en := fixedEntry (sched i).length (hnonempty i)
    let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
      platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
      (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let side_s := sideTag side0 s
    let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
      (own (publicSchedule (sched i)) (aux i)) () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    (drawLaw sched rest b dom s c' i).mass
      (fun d => campaignEscapes RPL_s Env () Cmod_s dom { d with oracle := replace d }) ≤
      rplEscapeEps (pageOutBudget b) := by
  dsimp only
  let rows := compiledRows (sched i)
  let fb := fixedFallback (sched i).length (hnonempty i)
  let en := fixedEntry (sched i).length (hnonempty i)
  let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
    platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
    (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
  let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
    (payloadSerializer compactProofVecOfPublication) exposed
  let side_s := sideTag side0 s
  let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges
    (payloadSerializer compactProofVecOfPublication) exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
  let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
    rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
  let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
    (own (publicSchedule (sched i)) (aux i)) () A'
  let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
  let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
  rw [← campaignEscapes_public_mass RPL_s Env () Cmod_s (drawLaw sched rest b dom s c' i) dom replace hReplace]
  have hA' : OwnInClass (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b) A' :=
    pageOutMaskWrap2_inClass walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext (own (publicSchedule (sched i)) (aux i)) b
      (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0) (hC i hi)
  have hbound := rpl_escape_bound_of_idxTableCarrier rows fb en side0 initial simInitial cost charges
    (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
    (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b) dom A' hA' (hdom i hi) s
  exact hbound

/-- Joint `Law.sigmaD` quantitative raw-SHA escape bound for the exact `observe`
campaign at the unchanged `idxTableCarrier` domain, with release-scale linear
bound `≤ (1 / 10^5) * (b.work + 1526 * b.calls + b.submissions + b.calls) / 2^100`. -/
theorem observe_escape_bound_sigmaD {I S UA W Aux : Type}
    (Phi : Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (s0 : S)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (A_avail : Nat → Fin 16 → Bool)
    (rngCap : Nat → Nat)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (hc : b.calls ≤ 2 ^ 20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
    (s : Equiv.Perm State) (c' : Bank.Coins)
    (replace : ∀ i, TapeDraw sched i → Bytes → State)
    (hReplace : ∀ i d q, q ∈ dom → replace i d q = d.oracle q) :
    (Law.sigmaD Phi (drawLaw sched rest b dom s c')).mass (fun ω =>
      if hi : ω.1 ∈ Phi.weights.map Prod.fst then
        let i := ω.1
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
          (payloadSerializer compactProofVecOfPublication) exposed
        let side_s := sideTag side0 s
        let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges
          (payloadSerializer compactProofVecOfPublication) exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
          (own (publicSchedule (sched i)) (aux i)) () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        campaignEscapes RPL_s Env () Cmod_s dom { ω.2 with oracle := replace i ω.2 }
      else False) ≤
      ((1 : ℚ) / 10 ^ 5) *
        ((((b.work + 1526 * b.calls : Nat) : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100) := by
  refine le_trans (sigmaD_mass_le_const Phi (drawLaw sched rest b dom s c') _ (rplEscapeEps (pageOutBudget b)) ?_)
    (rplEscapeEps_linear_bound (pageOutBudget b) hc)
  intro i hi
  simp only [dite_eq_left hi]
  exact observe_escape_bound_at_tape Phi sched hnonempty aux availState ioOk ioNext s0
    contents_exact htz A_avail rngCap initial simInitial cost charges exposed D d0 pad rest
    own camp b dom hdistinct hreturned hwt het hmu hnu hC hdom s c' i hi (replace i) (hReplace i)

#print axioms observe_escape_bound_at_tape
#print axioms observe_escape_bound_sigmaD
end AspisE2E.F2Morning.Probe
