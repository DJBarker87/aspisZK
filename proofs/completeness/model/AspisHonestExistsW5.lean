import AspisHonestRunW5

/-! W5b, part 1 (1 December 2026): the fixed point of `HonestW5.Holds` is cut in stages.

`Holds c x H p q tr data` contains two clauses whose right sides depend on what they define:
`data = dataOf S .. st ..` and `chalVal (chalAt S .. st 32) = rhoV`, where the stored bytes
`S = storedOf c.pre H c.pub F U c.base` and the rule `st = finalStep F U c.base` have
`F = natVec data.f`, `U = uvecg eK data q (rhoOf rhoV)`. This module shows that the loop is not
real: everything those clauses read is fixed by rows 0..32, which depend neither on the
certificate nor on the final-sumcheck rule.

- `prefix_free`: rows 0..33 of the running transcript do not depend on the stored bytes at all
  (`rowMsg` reads the stored bytes only at row 33).
- `prefix_base`, `msg_base`, `chal_base`, `take33_base`: a rule that agrees with `base` below
  row 34 has, at any stored bytes, the same prefix up to 33, the same messages and replies below
  33, and the same first 33 erased rows, as `base` at any other stored bytes.
- `dataOf_base`: the matching data read off the run therefore equals the data read off the run
  of `base` at the zero-certificate bytes, given only `PrefixEq` of the two parses.
- `wire_of`, `sem_rows_of`, `open_rows_of`: `WireRows`, `SemRows`, `OpenRows` transport the
  same way.
- `holds_mk`: the stages. From facts about `base` at `pre ++ certificate c0` alone
  (stage 1: rows 0..33), take `q` and `rhoV` from that run and `data := dataOf ..` of it
  (stage 2), then `Holds` holds for the choices with those values and the honest stored bytes
  and rule built from them (stage 3: rows 34..39 and the certificate).
- `honestW5_of_base`: hence `HonestW5 x w H p q tr data q0` is inhabited at `H` whenever the
  base-level facts hold at `H`.

Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestExistsW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortStoredDecisionDraftC4
open AspisAcceptance (EW KQ natVec uvecg)
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5

/-! ### Stage 1: rows 0..33 do not see the stored bytes or the final rule -/

theorem prefix_free (s s' : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (n : Nat) (hn : n ≤ 33) :
    prefixOf s H pub step n = prefixOf s' H pub step n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (by omega)
    have hr : rowMsg s step n (prefixOf s' H pub step n) =
        rowMsg s' step n (prefixOf s' H pub step n) := by
      unfold rowMsg
      rw [if_neg (by omega), if_neg (by omega)]
    simp only [prefixOf, e, hr]

/-- The honest final rule agrees with its base below row 34. -/
theorem finalStep_low (F : ℕ → EW) (U : KQ → ℕ → EW) (base : Step) :
    ∀ i, i < 34 → ∀ P, finalStep F U base i P = base i P := by
  intro i hi P
  unfold finalStep
  rw [if_neg (by omega)]

theorem take33_erased (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (s : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (st : Step) :
    AspisOneTx.take33 (erased D E s H pub st 40) =
      LiteralTranscript.erasePrefix (prefixOf s H pub st 33) := by
  rw [← transcript_eq D E s H pub st 33]
  exact HonestStoredAlignment.erased_take (AspisR33.protocolR33 D E) s H pub (proofOf s H pub st) 33 7

theorem viewAt_congr (w w' : CanonicalCutEnrichedTranscript.Words)
    (sem sem' : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (h1 : sem.length = 25) (h2 : sem'.length = 25) (z0 z0' z1 z1' : AspisWideTower.WideExact)
    (hw : w = w') (hs : sem = sem') (hz0 : z0 = z0') (hz1 : z1 = z1') :
    viewAt w sem h1 z0 z1 = viewAt w' sem' h2 z0' z1' := by
  subst hw hs hz0 hz1
  rfl

section Transport
variable (s s0 : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (st base : Step)
    (hag : ∀ i, i < 34 → ∀ P, st i P = base i P)
include hag

theorem prefix_base (n : Nat) (hn : n ≤ 33) :
    prefixOf s H pub st n = prefixOf s0 H pub base n := by
  rw [prefix_free s s0 H pub st n hn]
  exact prefixOf_agree s0 H pub st base 34 hag n (by omega)

theorem msg_base (i : Nat) (hi : i < 33) : msgAt s H pub st i = msgAt s0 H pub base i := by
  rw [msgAt_off33 s H pub st i (by omega), msgAt_off33 s0 H pub base i (by omega),
    prefix_base s s0 H pub st base hag i (by omega)]
  exact hag i (by omega) _

theorem chal_base (i : Nat) (hi : i < 33) : chalAt s H pub st i = chalAt s0 H pub base i := by
  show (eval H (LiteralByteSampler.samp i (prefixOf s H pub st i)
    (msgAt s H pub st i)).toProgram).2 = _
  rw [msg_base s s0 H pub st base hag i hi, prefix_base s s0 H pub st base hag i (by omega)]

theorem take33_base (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    AspisOneTx.take33 (erased D E s H pub st 40) = AspisOneTx.take33 (erased D E s0 H pub base 40) := by
  rw [take33_erased D E s H pub st, take33_erased D E s0 H pub base,
    prefix_base s s0 H pub st base hag 33 (by omega)]

theorem queries_of (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (q : Fin 22 → Fin 262144)
    (hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E s0 H pub base 40)) = some q) :
    OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E s H pub st 40)) = some q := by
  rw [take33_base s s0 H pub st base hag D E]
  exact hq

theorem not_refused_of (hok : ¬ CompleteV2Row8.Row31Refused (chalAt s0 H pub base 31).1) :
    ¬ CompleteV2Row8.Row31Refused (chalAt s H pub st 31).1 := by
  rw [chal_base s s0 H pub st base hag 31 (by omega)]
  exact hok

theorem rho_of (rhoV : EW) (hrho : chalVal (chalAt s0 H pub base 32) = rhoV) :
    chalVal (chalAt s H pub st 32) = rhoV := by
  rw [chal_base s s0 H pub st base hag 32 (by omega)]
  exact hrho

theorem sem_rows_of (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (hs : SemRows s0 H pub base semRule root c1 c2) : SemRows s H pub st semRule root c1 c2 := by
  unfold SemRows at hs ⊢
  intro i
  rw [prefix_base s s0 H pub st base hag i.val (by have := i.isLt; omega),
    hag i.val (by have := i.isLt; omega)]
  exact hs i

theorem open_rows_of (o : SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (ho : OpenRows s0 H pub base o vRule) : OpenRows s H pub st o vRule := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefix_base s s0 H pub st base hag 25 (by omega), hag 25 (by omega)]; exact ho.r25
  · rw [prefix_base s s0 H pub st base hag 26 (by omega), hag 26 (by omega)]; exact ho.r26
  · rw [prefix_base s s0 H pub st base hag 27 (by omega), hag 27 (by omega)]; exact ho.r27
  · rw [prefix_base s s0 H pub st base hag 28 (by omega), hag 28 (by omega)]; exact ho.r28
  · rw [prefix_base s s0 H pub st base hag 29 (by omega), hag 29 (by omega)]; exact ho.r29
  · rw [prefix_base s s0 H pub st base hag 30 (by omega), hag 30 (by omega)]; exact ho.r30
  · rw [prefix_base s s0 H pub st base hag 31 (by omega), hag 31 (by omega)]; exact ho.r31

theorem row32_of (b32 : SelectedTranscriptParams.Message)
    (h32 : base 32 (prefixOf s0 H pub base 32) = .payload b32) :
    st 32 (prefixOf s H pub st 32) = .payload b32 := by
  rw [prefix_base s s0 H pub st base hag 32 (by omega), hag 32 (by omega)]
  exact h32

/-- `WireRows` reads the stored bytes only below byte 55431 and the messages below row 33. -/
theorem wire_of (p p0 : Parsed) (hp : PrefixEq p p0) (hw : WireRows H pub s0 base p0) :
    WireRows H pub s st p := by
  have h0 : root0 p = root0 p0 := slice_eq hp 16 32 (by norm_num)
  refine ⟨?_, hw.pub_parse, ?_, ?_⟩
  · rw [wire8_eq hp]; exact hw.tag
  · obtain ⟨root, word, hm, hb⟩ := hw.row0
    exact ⟨root, word, (msg_base s s0 H pub st base hag 0 (by omega)).trans hm, hb.trans h0.symm⟩
  · intro row lo hi
    obtain ⟨b, hb, hv⟩ := hw.rows row lo hi
    exact ⟨b, by rw [msg_base s s0 H pub st base hag row hi]; exact hb,
      hv.trans (rowBytes_eq hp row).symm⟩

/-- The matching data read off the honest run equals the data read off the base run. -/
theorem dataOf_base (o : SelectedOpeningData.Payloads)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (p p0 : Parsed) (hp : PrefixEq p p0) (q : Fin 22 → Fin 262144) :
    dataOf s H pub st o semRule p q = dataOf s0 H pub base o semRule p0 q := by
  have hg : ∀ k, k < 33 → g s H pub st k = g s0 H pub base k := fun k hk =>
    congrArg chalVal (chal_base s s0 H pub st base hag k hk)
  have hsemAt : semAt s H pub st semRule = semAt s0 H pub base semRule := by
    funext i
    show semRule (prefixOf s H pub st i.val) i = semRule (prefixOf s0 H pub base i.val) i
    rw [prefix_base s s0 H pub st base hag i.val (by have := i.isLt; omega)]
  have hch : (fun i : Fin 25 => chalVal (chalAt s H pub st i.val)) =
      (fun i : Fin 25 => chalVal (chalAt s0 H pub base i.val)) := by
    funext i
    rw [chal_base s s0 H pub st base hag i.val (by have := i.isLt; omega)]
  have hw := words_eq hp q
  have hpairs : semPairs s H pub st semRule p q = semPairs s0 H pub base semRule p0 q := by
    show SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK (OraclePortStoredDecisionDraftC4.words p q).c2)
        (semAt s H pub st semRule) (fun i => chalVal (chalAt s H pub st i.val)) =
      SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK (OraclePortStoredDecisionDraftC4.words p0 q).c2)
        (semAt s0 H pub base semRule) (fun i => chalVal (chalAt s0 H pub base i.val))
    rw [hw, hsemAt, hch]
  have hv : viewOf s H pub st semRule p q = viewOf s0 H pub base semRule p0 q :=
    viewAt_congr _ _ _ _ _ _ _ _ _ _ hw hpairs (hg 25 (by omega)) (hg 26 (by omega))
  unfold dataOf
  rw [hv, hw, hg 27 (by omega), hg 28 (by omega), hg 29 (by omega), hg 30 (by omega)]

end Transport

/-! ### Stages 2 and 3 -/

/-- The zero-certificate stored bytes of a front. -/
abbrev S0 (pre : Bytes) : Bytes := pre ++ HonestCertificate.certificate c0

/-- The choices of one run, as a constructor. -/
def mkChoices (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pre : Bytes) (sem : List Bytes) (pub : LiteralTranscript.Public) (base : Step)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (o : SelectedOpeningData.Payloads) (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (b32 : SelectedTranscriptParams.Message) (rhoV : EW) : Choices :=
  ⟨D, E, pre, sem, pub, base, semRule, root, c1, c2, o, vRule, b32, rhoV⟩

section Stages
variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pre : Bytes) (sem : List Bytes) (pub : LiteralTranscript.Public) (base : Step)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (o : SelectedOpeningData.Payloads) (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (b32 : SelectedTranscriptParams.Message) (H : Bytes → State)
    (x : R0P.Public SemanticPublicWire.M31)

/-- The base-level facts: everything about rows 0..33 of the run of `base` at the
zero-certificate bytes, plus the front's parse. No clause mentions `data`, `rhoV`, the final
rule or the certificate. -/
structure BaseFacts : Prop where
  pre_len : pre.length = 55431
  parse : HonestParse pre sem
  pub_parse : SemanticPublicWire.parsePublic pub.pubBytes = some x
  sem_rows : SemRows (S0 pre) H pub base semRule root c1 c2
  open_rows : OpenRows (S0 pre) H pub base o vRule
  row32 : base 32 (prefixOf (S0 pre) H pub base 32) = .payload b32
  not_refused : ¬ CompleteV2Row8.Row31Refused (chalAt (S0 pre) H pub base 31).1
  wire : WireRows H pub (S0 pre) base ⟨S0 pre, sem⟩

/-- Stage 3, for given stage-2 values `q`, `rhoV`, `data` read off the base run. -/
theorem holds_mk (hb : BaseFacts pre sem pub base semRule root c1 c2 o vRule b32 H x)
    (q : Fin 22 → Fin 262144) (rhoV : EW) (data : MatchingSupport.Data EW)
    (hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E (S0 pre) H pub base 40)) = some q)
    (hrho : chalVal (chalAt (S0 pre) H pub base 32) = rhoV)
    (hdata : data = dataOf (S0 pre) H pub base o semRule ⟨S0 pre, sem⟩ q) :
    Holds (mkChoices D E pre sem pub base semRule root c1 c2 o vRule b32 rhoV) x H
      ⟨storedOf pre H pub (natVec data.f)
        (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)) base, sem⟩ q
      (erased D E (storedOf pre H pub (natVec data.f)
          (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)) base) H pub
        (finalStep (natVec data.f) (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)) base) 40)
      data := by
  have hag := finalStep_low (natVec data.f)
    (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)) base
  have hp : PrefixEq
      ⟨storedOf pre H pub (natVec data.f)
        (uvecg LiteralOpeningView.eK data q (SelectedChallengeMap.rhoOf rhoV)) base, sem⟩
      ⟨S0 pre, sem⟩ := prefixEq_cert pre sem hb.pre_len _ _
  exact ⟨hb.pre_len, hb.parse, hb.pub_parse,
    sem_rows_of _ _ H pub _ base hag semRule root c1 c2 hb.sem_rows,
    open_rows_of _ _ H pub _ base hag o vRule hb.open_rows,
    row32_of _ _ H pub _ base hag b32 hb.row32,
    not_refused_of _ (S0 pre) H pub _ base hag hb.not_refused,
    rho_of _ (S0 pre) H pub _ base hag rhoV hrho,
    hdata.trans (dataOf_base _ (S0 pre) H pub _ base hag o semRule _ _ hp q).symm,
    queries_of _ (S0 pre) H pub _ base hag D E q hq,
    rfl, rfl,
    wire_of _ (S0 pre) H pub _ base hag _ _ hp hb.wire⟩

include D E in
/-- Stages 1 to 3: the base-level facts at `H` give a run satisfying `Holds`. -/
theorem exists_holds (hb : BaseFacts pre sem pub base semRule root c1 c2 o vRule b32 H x) :
    ∃ (c : Choices) (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
      (data : MatchingSupport.Data EW), Holds c x H p q tr data := by
  obtain ⟨q, hq⟩ := queries_ok D E (S0 pre) H pub base 40 (by omega) _ hb.open_rows.r31 hb.not_refused
  exact ⟨_, _, q, _, _, holds_mk D E pre sem pub base semRule root c1 c2 o vRule b32 H x hb q
    (chalVal (chalAt (S0 pre) H pub base 32)) (dataOf (S0 pre) H pub base o semRule ⟨S0 pre, sem⟩ q)
    hq rfl rfl⟩

include D E in
/-- NON-VACUITY of `HonestW5` at `H`, from the base-level facts at `H`. -/
theorem honestW5_of_base (hb : BaseFacts pre sem pub base semRule root c1 c2 o vRule b32 H x)
    (w : SpendRelation.Wspend) (q0 : Fin 1024 → EW) :
    ∃ p q tr data, HonestW5 x w H p q tr data q0 := by
  obtain ⟨c, p, q, tr, data, h⟩ := exists_holds D E pre sem pub base semRule root c1 c2 o vRule b32 H x hb
  exact ⟨p, q, tr, data, ⟨c, h⟩⟩

end Stages

#print axioms prefix_free
#print axioms finalStep_low
#print axioms prefix_base
#print axioms msg_base
#print axioms chal_base
#print axioms take33_erased
#print axioms take33_base
#print axioms queries_of
#print axioms not_refused_of
#print axioms rho_of
#print axioms sem_rows_of
#print axioms open_rows_of
#print axioms row32_of
#print axioms wire_of
#print axioms viewAt_congr
#print axioms dataOf_base
#print axioms holds_mk
#print axioms exists_holds
#print axioms honestW5_of_base
end AspisRefine.HonestExistsW5
