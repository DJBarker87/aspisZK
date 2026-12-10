import AspisHonestComposeW8
import AspisHonestMatchW9
import AspisHonestActiveW10

/-! Honest arithmetic composition with sparse read agreement, replacing the impossible
whole-word identification of W6/W8. This remains conditional on the explicit run premises.
Active-row identification follows from the registry, schedule and sort/dedup facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.ComposeW9
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisV8R15.ExactTowerBase AspisWideTower
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5 HonestRunW5
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8
open AspisR1.R3SemanticRemainingJoins
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

def HonestW9 : CompleteV2.Arith.HonestRun :=
  fun x w H p q tr data q0 => ∃ c : Choices, Holds c x H p q tr data ∧
    (∃ r : RustSem, Writes r (semAt (c.S H data q) H c.pub (c.st data q) c.semRule)
        (fun i => chalVal (chalAt (c.S H data q) H c.pub (c.st data q) i.val)) data ∧
      Refines r x ∧ TraceOK r x w) ∧
    MatchW9.MatchW9 data q q0

theorem to_w5 : ∀ x w H p q tr data q0, HonestW9 x w H p q tr data q0 →
    HonestW5 x w H p q tr data q0 := by
  rintro x w H p q tr data q0 ⟨c, h, -, -⟩
  exact ⟨c, h⟩

theorem A_semantic_w9 : ∀ x w H p q tr data q0, HonestW9 x w H p q tr data q0 →
    SpendRelation.Rspend x w → EquationEndpoint x ((typedRows p q tr).take 33) data := by
  rintro x w H p q tr data q0 ⟨c, h, ⟨r, hw, hr, ht⟩, -⟩ -
  obtain ⟨z0, z1, hlen, hread, -, -⟩ := opening_read c.D c.E (c.S H data q) H c.pub (c.st data q)
    c.semRule c.root c.c1 c.c2 h.sem_rows p q 40 (by omega) _ _ h.open_rows.r25 h.open_rows.r26
  rw [h.transcript]
  exact endpoint_of_rust r x w _ data _ _ _ _ hlen z0 z1 hread hw hr ht

theorem six_w9 : ∀ x w H p q tr data q0, HonestW9 x w H p q tr data q0 →
    CompleteV2.Arith.Q0Facts data q0 ∧ (∀ i, MatchingSupport.match0 data (q i)) ∧
      (∀ i, MatchingSupport.match1 data (q i)) := by
  rintro x w H p q tr data q0 ⟨-, -, -, hm⟩
  exact MatchW9.six_of_matchW9 data q q0 hm

/-- `arithmetic_complete` at `HonestW9`: every attachment discharged. -/
theorem arithmetic_w9 :
    ∀ (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → AspisV8R19.SourceDuplexStep.State)
      (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW),
      SpendRelation.Rspend x w → HonestW9 x w H p q tr data q0 →
      queries (AspisOneTx.take33 tr) = some q →
      AspisR33.arithmeticSR33 p q tr = true :=
  CompleteV2.Arith.arithmetic_complete HonestW9
    (fun x w H p q tr data q0 h => pub_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))
    (fun x w H p q tr data q0 h => A_fields_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))
    (fun x w H p q tr data q0 h => A_read_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))
    A_semantic_w9
    (fun x w H p q tr data q0 h _ => (six_w9 x w H p q tr data q0 h).1.1)
    (fun x w H p q tr data q0 h _ => (six_w9 x w H p q tr data q0 h).1.2.1)
    (fun x w H p q tr data q0 h _ => (six_w9 x w H p q tr data q0 h).1.2.2.1)
    (fun x w H p q tr data q0 h _ => (six_w9 x w H p q tr data q0 h).1.2.2.2)
    (fun x w H p q tr data q0 h _ => (six_w9 x w H p q tr data q0 h).2.1)
    (fun x w H p q tr data q0 h _ => (six_w9 x w H p q tr data q0 h).2.2)
    (fun x w H p q tr data q0 h => A_final_w5 x w H p q tr data q0 (to_w5 x w H p q tr data q0 h))

section Assembly
variable (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)

theorem honestW9_of (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sched : List (Fin 2 → Fin 1024)) (hsched : reg.map HelperColumnW8.RLink.row = sched)
    (sorted : List (Fin 1024)) (hsorted : ∀ b, b ∈ sorted ↔ b ∈ ActiveW10.schedRows sched) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hpole : HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T))
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOK r x w)
    (hmatch : MatchW9.MatchW9 data q q0) :
    HonestW9 x w H p q tr data q0 := by
  have hact := ActiveW10.hact_rust IdentifyW6.lift (WideW1X.pubE x)
    (WideW1X.mapTrace WideW1X.embed T) reg hreg sched hsched sorted hsorted
  have h26 := HelperColumnW8.refines_i r x T reg (fun b => ActiveW10.activeRows sorted b = true) padQ hrun hpadE hp hact hreg hM hpole
  have hR : Refines r x := TerminalW7.refines_of r x h26
    (MaskRefinesW8.refines_ii r hmask) hc t
  have hY := Y_row25 c.o (r.claimsFn r.alpha)
    (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) h25
  have eY := congrArg MatchingSupport.Data.Y h.data_eq
  have hW : Writes r (semAt (c.S H data q) H c.pub (c.st data q) c.semRule)
      (fun i => chalVal (chalAt (c.S H data q) H c.pub (c.st data q) i.val)) data := by
    refine ⟨fun i => ?_, h14, hcoef, fun j l => ?_, fun l => ?_⟩
    · rw [hchQ]
      exact ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows i
    · rw [eY]
      exact hY.1 j l
    · rw [eY]
      exact hY.2 l
  exact ⟨c, h, ⟨r, hW, hR, htrace⟩, hmatch⟩

end Assembly

/-- The composed statement. For a `WalletHonest64` payment and a run in `Holds` (W5's honest
run, which `honestW5_wallet64` provides at every oracle off the row-31 event, the first counted
event), with the clauses that are still open supplied as premises, the verifier's arithmetic
check accepts. Every premise after `h` is listed in RECORD-W10.md with its status. -/
theorem complete_w9 (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : Wallet64W7.WalletHonest64 x w) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
    (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sched : List (Fin 2 → Fin 1024)) (hsched : reg.map HelperColumnW8.RLink.row = sched)
    (sorted : List (Fin 1024)) (hsorted : ∀ b, b ∈ sorted ↔ b ∈ ActiveW10.schedRows sched) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hpole : HonestCopyHelper.OffPole (r.pre 0) (r.pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ T))
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOK r x w)
    (hmatch : MatchW9.MatchW9 data q q0) :
    AspisR33.arithmeticSR33 p q tr = true :=
  arithmetic_w9 x w H p q tr data q0 (HonestWallet.rspend_of hw.1)
    (honestW9_of x w H p q tr data q0 c h r hchQ h14 hcoef h25 T reg sched hsched sorted hsorted
      padQ hrun hpadE hp hreg hM hpole hmask hc t htrace hmatch)
    h.queries_eq

def HonestW9Total : CompleteV2.Arith.HonestRun :=
  fun x w H p q tr data q0 => ∃ c : Choices, Holds c x H p q tr data ∧
    (∃ r : RustSem, Writes r (semAt (c.S H data q) H c.pub (c.st data q) c.semRule)
        (fun i => chalVal (chalAt (c.S H data q) H c.pub (c.st data q) i.val)) data ∧
      Refines r x ∧ TraceOKTotal r x w) ∧
    MatchW9.MatchW9 data q q0

theorem to_w5_total : ∀ x w H p q tr data q0, HonestW9Total x w H p q tr data q0 →
    HonestW5 x w H p q tr data q0 := by
  rintro x w H p q tr data q0 ⟨c, h, -, -⟩
  exact ⟨c, h⟩

theorem A_semantic_w9_total : ∀ x w H p q tr data q0, HonestW9Total x w H p q tr data q0 →
    SpendRelation.Rspend x w → EquationEndpoint x ((typedRows p q tr).take 33) data := by
  rintro x w H p q tr data q0 ⟨c, h, ⟨r, hw, hr, ht⟩, -⟩ -
  obtain ⟨z0, z1, hlen, hread, -, -⟩ := opening_read c.D c.E (c.S H data q) H c.pub (c.st data q)
    c.semRule c.root c.c1 c.c2 h.sem_rows p q 40 (by omega) _ _ h.open_rows.r25 h.open_rows.r26
  rw [h.transcript]
  exact endpoint_of_rust_total r x w _ data _ _ _ _ hlen z0 z1 hread hw hr ht

theorem six_w9_total : ∀ x w H p q tr data q0, HonestW9Total x w H p q tr data q0 →
    CompleteV2.Arith.Q0Facts data q0 ∧ (∀ i, MatchingSupport.match0 data (q i)) ∧
      (∀ i, MatchingSupport.match1 data (q i)) := by
  rintro x w H p q tr data q0 ⟨-, -, -, hm⟩
  exact MatchW9.six_of_matchW9 data q q0 hm

theorem arithmetic_w9_total :
    ∀ (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) (H : Bytes → AspisV8R19.SourceDuplexStep.State)
      (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW),
      SpendRelation.Rspend x w → HonestW9Total x w H p q tr data q0 →
      queries (AspisOneTx.take33 tr) = some q →
      AspisR33.arithmeticSR33 p q tr = true :=
  CompleteV2.Arith.arithmetic_complete HonestW9Total
    (fun x w H p q tr data q0 h => pub_w5 x w H p q tr data q0 (to_w5_total x w H p q tr data q0 h))
    (fun x w H p q tr data q0 h => A_fields_w5 x w H p q tr data q0 (to_w5_total x w H p q tr data q0 h))
    (fun x w H p q tr data q0 h => A_read_w5 x w H p q tr data q0 (to_w5_total x w H p q tr data q0 h))
    A_semantic_w9_total
    (fun x w H p q tr data q0 h _ => (six_w9_total x w H p q tr data q0 h).1.1)
    (fun x w H p q tr data q0 h _ => (six_w9_total x w H p q tr data q0 h).1.2.1)
    (fun x w H p q tr data q0 h _ => (six_w9_total x w H p q tr data q0 h).1.2.2.1)
    (fun x w H p q tr data q0 h _ => (six_w9_total x w H p q tr data q0 h).1.2.2.2)
    (fun x w H p q tr data q0 h _ => (six_w9_total x w H p q tr data q0 h).2.1)
    (fun x w H p q tr data q0 h _ => (six_w9_total x w H p q tr data q0 h).2.2)
    (fun x w H p q tr data q0 h => A_final_w5 x w H p q tr data q0 (to_w5_total x w H p q tr data q0 h))

theorem complete_w9_total (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : Wallet64W7.WalletHonest64 x w) (H : Bytes → State)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (data : MatchingSupport.Data AspisAcceptance.EW) (q0 : Fin 1024 → AspisAcceptance.EW)
    (c : Choices) (h : Holds c x H p q tr data) (r : RustSem)
    (hchQ : r.chQ = chQOf (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows)
    (h14 : SemanticPayloadView.claimAt14 (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) = IdentifyW6.lift r.maskSum)
    (hcoef : ∀ j k, (SemanticPayloadView.coeffAt (semAt (c.S H data q) H c.pub (c.st data q) c.semRule) j k).val =
      IdentifyW6.lift ((r.round j).coeff k.val))
    (h25 : c.o.row25 = beforeZ0 (r.claimsFn r.alpha)
      (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)))
    (T : R0P.Trace HonestSpend.M31) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sched : List (Fin 2 → Fin 1024)) (hsched : reg.map HelperColumnW8.RLink.row = sched)
    (sorted : List (Fin 1024)) (hsorted : ∀ b, b ∈ sorted ↔ b ∈ ActiveW10.schedRows sched) (padQ : Fin 1024 → QM31Exact)
    (hrun : (HelperColumnW8.helperRust (r.pre 0) (r.pre 1) reg).bind
      (HelperColumnW8.applyPad (fun b => ActiveW10.activeRows sorted b = true) padQ) = some r.h1)
    (hpadE : r.pad = fun b => IdentifyW6.lift (padQ b))
    (hp : HonestHelperW2.ProverPad padQ)
    (hreg : HelperColumnW8.RegReads IdentifyW6.lift (AspisRefine.WideW1X.pubE x)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embed T) reg)
    (hM : HonestMaskReads.Agree r.C T)
    (hmask : MaskRefinesW8.MaskDef r) (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (t : TerminalW7.TermRun r x) (htrace : TraceOKTotal r x w)
    (hmatch : MatchW9.MatchW9 data q q0) :
    AspisR33.arithmeticSR33 p q tr = true := by
  have hact := ActiveW10.hact_rust IdentifyW6.lift (WideW1X.pubE x)
    (WideW1X.mapTrace WideW1X.embed T) reg hreg sched hsched sorted hsorted
  have h26 := HelperColumnW8.refines_i_total r x T reg (fun b => ActiveW10.activeRows sorted b = true) padQ hrun hpadE hp hact hreg hM
  have hR : Refines r x := TerminalW7.refines_of r x h26
    (MaskRefinesW8.refines_ii r hmask) hc t
  have hY := Y_row25 c.o (r.claimsFn r.alpha)
    (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) h25
  have eY := congrArg MatchingSupport.Data.Y h.data_eq
  have hW : Writes r (semAt (c.S H data q) H c.pub (c.st data q) c.semRule)
      (fun i => chalVal (chalAt (c.S H data q) H c.pub (c.st data q) i.val)) data := by
    refine ⟨fun i => ?_, h14, hcoef, fun j l => ?_, fun l => ?_⟩
    · rw [hchQ]
      exact ch_clause (c.S H data q) H c.pub (c.st data q) c.semRule c.root c.c1 c.c2 h.sem_rows i
    · rw [eY]
      exact hY.1 j l
    · rw [eY]
      exact hY.2 l
  exact arithmetic_w9_total x w H p q tr data q0 (HonestWallet.rspend_of hw.1)
    ⟨c, h, ⟨r, hW, hR, htrace⟩, hmatch⟩ h.queries_eq

#print axioms to_w5
#print axioms A_semantic_w9
#print axioms six_w9
#print axioms arithmetic_w9
#print axioms honestW9_of
#print axioms complete_w9
#print axioms complete_w9_total
end AspisRefine.ComposeW9
