import AspisHonestFieldsW5
import AspisCompleteV2ArithCompose

/-! W5, part 3 (1 December 2026): the row layer of A_final at an ARBITRARY oracle.

The Rust prover's final sumcheck (`prove_from_semantics`, after the row-33 claims message) sends,
in row 34 + b, the constant and quadratic coefficient of the round polynomial of the combined
vectors folded at the replies of rows 34..33+b, the combined vector taken at lam = the reply of
row 33. `finalStep F U base` is that rule as a function of the prefix the prover has seen: it reads
lam and the earlier round challenges from the prefix (`readChal`) and writes the pair with the
same 64-byte frame as the claims message (`AspisR33.claimsMessage`, decoded by
`AspisOneTx.decodePairS`). Rows other than 34..39 follow `base`.

`roundsFrom cs f u` is the list of honest rounds for a challenge list `cs`; `roundsFrom_honest`
proves `CompleteV2.Arith.HonestRounds` for EVERY list, and `roundsFrom_pair_take` that round b
depends only on the first b challenges (so the rule is causal).

`final_rows`: for every oracle, stored bytes, public, base rule, matching data, query vector and
rho, if the row-33 reader returns the claims of `data` (`hread33`, the premise that
`AspisR33.read33Bytes_of_input` supplies on a parsed run with a successful input read), then the
typed rows of the published honest proof satisfy `CompleteV2.Arith.FinalRows` with
F = natVec data.f, U = uvecg eK data q rho. Model statements; no Rust refinement asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFinalRowsW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open AspisAcceptance (EW KQ natVec uvecg)
open AspisFuture.StageD
open HonestTranscriptW5 HonestFieldsW5
attribute [local instance] Classical.propDecidable

/-! ### Honest rounds for any challenge list -/

def roundsFrom : List KQ → (ℕ → EW) → (ℕ → EW) → List (KQ × EW × EW)
  | [], _, _ => []
  | c :: cs, f, u =>
      (c, (roundPoly (2 ^ cs.length) f u).eval 0, (roundPoly (2 ^ cs.length) f u).coeff 2) ::
        roundsFrom cs (fold (LiteralOpeningView.eK c) f) (fold (LiteralOpeningView.eK c) u)

theorem roundsFrom_length (cs : List KQ) (f u : ℕ → EW) :
    (roundsFrom cs f u).length = cs.length := by
  induction cs generalizing f u with
  | nil => rfl
  | cons c cs ih => simp only [roundsFrom, List.length_cons, ih]

theorem roundsFrom_honest (cs : List KQ) (f u : ℕ → EW) :
    CompleteV2.Arith.HonestRounds LiteralOpeningView.eK (roundsFrom cs f u) f u := by
  induction cs generalizing f u with
  | nil => trivial
  | cons c cs ih =>
    simp only [roundsFrom, CompleteV2.Arith.HonestRounds, roundsFrom_length]
    refine ⟨?_, ?_, ?_⟩
    all_goals first | trivial | exact ih _ _

theorem roundsFrom_fst (cs : List KQ) (f u : ℕ → EW) (b : Nat) (hb : b < cs.length) :
    ((roundsFrom cs f u)[b]?).map Prod.fst = cs[b]? := by
  induction cs generalizing f u b with
  | nil => simp at hb
  | cons c cs ih =>
    cases b with
    | zero => rfl
    | succ b =>
      simp only [roundsFrom, List.getElem?_cons_succ]
      exact ih _ _ b (by simp at hb; omega)

/-- Round b's pair depends only on the first b challenges and the list length. -/
theorem roundsFrom_pair_take (cs cs' : List KQ) (hl : cs.length = cs'.length) (b : Nat)
    (ht : cs.take b = cs'.take b) (f u : ℕ → EW) :
    ((roundsFrom cs f u)[b]?).map Prod.snd = ((roundsFrom cs' f u)[b]?).map Prod.snd := by
  induction b generalizing cs cs' f u with
  | zero =>
    cases cs with
    | nil => cases cs' with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons c r => cases cs' with
      | nil => simp at hl
      | cons c' r' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [roundsFrom, List.getElem?_cons_zero, Option.map_some, hl]
  | succ b ih =>
    cases cs with
    | nil => cases cs' with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons c r => cases cs' with
      | nil => simp at hl
      | cons c' r' =>
        simp only [List.take_succ_cons, List.cons.injEq] at ht
        obtain ⟨hc, ht⟩ := ht
        subst hc
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [roundsFrom, List.getElem?_cons_succ]
        exact ih r r' hl ht _ _

/-! ### The prover's final-sumcheck rule, read from its prefix -/

/-- The ordinary value of a reply (0 for a query reply, which rows 33..39 never get). -/
def chalVal (c : LiteralTranscript.Challenge) : EW :=
  match c.1 with
  | .ordinary v => v
  | .queries _ => 0

def readChal (P : LiteralTranscript.Prefix) (k : Nat) : EW :=
  match P.rounds[k]? with
  | some mc => chalVal mc.2
  | none => 0

/-- Challenges of rounds 0..b-1 read from the prefix, padded with zeros to six. -/
def chalsUpTo (P : LiteralTranscript.Prefix) (b : Nat) : List KQ :=
  List.ofFn (fun j : Fin 6 => if j.val < b then SelectedChallengeMap.rhoOf (readChal P (34 + j.val)) else 0)

def finalPair (F : ℕ → EW) (U : KQ → ℕ → EW) (P : LiteralTranscript.Prefix) (b : Nat) : EW × EW :=
  (((roundsFrom (chalsUpTo P b) F (U (SelectedChallengeMap.rhoOf (readChal P 33))))[b]?).map
    Prod.snd).getD (0, 0)

/-- The honest rule: rows 34..39 carry the final-sumcheck pairs, other rows follow `base`. -/
def finalStep (F : ℕ → EW) (U : KQ → ℕ → EW) (base : Step) : Step := fun i P =>
  if 34 ≤ i ∧ i < 40 then AspisR33.claimsMessage (finalPair F U P (i - 34)).1 (finalPair F U P (i - 34)).2
  else base i P

/-! ### Readback on the honest transcript -/

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)

theorem readChal_prefix (n k : Nat) (hk : k < n) :
    readChal (prefixOf stored H pub step n) k = chalVal (chalAt stored H pub step k) := by
  unfold readChal
  rw [prefix_entry stored H pub step n k hk]

theorem typed_full_entry (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (k : Nat)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : tr.rounds[k]? = some (m, c)) :
    (OraclePortStoredDecisionDraftC4.typedRows p q tr)[k]? =
      some (OraclePortStoredDecisionDraftC4.restore (OraclePortStoredDecisionDraftC4.words p q)
        k m, c) := by
  unfold OraclePortStoredDecisionDraftC4.typedRows
  rw [List.getElem?_mapIdx, h]
  rfl

/-- A claims-framed message at a row other than 2 and 30 is restored to itself. -/
theorem typed_claims (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) (n k : Nat)
    (hk : k < n) (h2 : k ≠ 2) (h30 : k ≠ 30) (a b : EW)
    (hm : msgAt stored H pub step k = AspisR33.claimsMessage a b) :
    (OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n))[k]? =
      some (AspisR33.claimsMessage a b, chalAt stored H pub step k) := by
  rw [typed_full_entry p q _ k _ _ (erased_entry D E stored H pub step n k hk), hm]
  obtain ⟨pl, hpl, he⟩ := AspisR33.claimsMessage_payload a b
  rw [he]
  simp only [LiteralTranscript.erase, OraclePortStoredDecisionDraftC4.restore, if_neg h2,
    if_neg h30]

/-- A claims-framed row other than 0, 26, 31 gets an ordinary reply. -/
theorem claims_ordinary (k : Nat) (h0 : k ≠ 0) (h26 : k ≠ 26) (h31 : k ≠ 31) (a b : EW)
    (hm : msgAt stored H pub step k = AspisR33.claimsMessage a b) :
    chalAt stored H pub step k =
      (TranscriptView.Value.ordinary (chalVal (chalAt stored H pub step k)),
        (chalAt stored H pub step k).2) := by
  obtain ⟨pl, hpl, he⟩ := AspisR33.claimsMessage_payload a b
  obtain ⟨v, s, hv⟩ := ordinary_row H k h0 h26 h31 (prefixOf stored H pub step k)
    (msgAt stored H pub step k) _ (by rw [hm, he]; rfl)
  have hv' : chalAt stored H pub step k = (TranscriptView.Value.ordinary v, s) := hv
  rw [hv']
  rfl

/-- A_FINAL, ROW LAYER, at every oracle. -/
theorem final_rows (base : Step) (p : OraclePortCompactDraft.Parsed)
    (data : MatchingSupport.Data EW) (q : Fin 22 → Fin 262144) (rho : KQ)
    (hread33 : AspisR33.read33 stored
      (prefixOf stored H pub (finalStep (natVec data.f) (uvecg LiteralOpeningView.eK data q rho) base) 33) =
      some (data.p1.eval data.alpha1,
        rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q))) :
    CompleteV2.Arith.FinalRows
      (OraclePortStoredDecisionDraftC4.typedRows p q
        (erased D E stored H pub (finalStep (natVec data.f) (uvecg LiteralOpeningView.eK data q rho) base) 40))
      data q rho := by
  set F := natVec data.f
  set U := uvecg LiteralOpeningView.eK data q rho
  set st := finalStep F U base
  -- row 33
  have hm33 : msgAt stored H pub st 33 = AspisR33.claimsMessage (data.p1.eval data.alpha1)
      (rhs2Of LiteralOpeningView.eK rho (QueryResidualBridge.values data q)) := by
    rw [msgAt_33]
    exact AspisR33.derived33_success _ _ _ _ hread33
  set lamV := chalVal (chalAt stored H pub st 33)
  have hc33 := claims_ordinary stored H pub st 33 (by omega) (by omega) (by omega) _ _ hm33
  -- rows 34 + b
  have hmb : ∀ b, b < 6 → msgAt stored H pub st (34 + b) =
      AspisR33.claimsMessage (finalPair F U (prefixOf stored H pub st (34 + b)) b).1
        (finalPair F U (prefixOf stored H pub st (34 + b)) b).2 := by
    intro b hb
    rw [msgAt_off33 stored H pub st (34 + b) (by omega)]
    show (if 34 ≤ 34 + b ∧ 34 + b < 40 then _ else _) = _
    rw [if_pos ⟨by omega, by omega⟩, show 34 + b - 34 = b by omega]
  let cs : List KQ := List.ofFn (fun j : Fin 6 =>
    SelectedChallengeMap.rhoOf (chalVal (chalAt stored H pub st (34 + j.val))))
  let rounds := roundsFrom cs F (U (SelectedChallengeMap.rhoOf lamV))
  have hlen : rounds.length = 6 := by
    simp only [rounds, roundsFrom_length, cs, List.length_ofFn]
  have hchals : ∀ b, b < 6 → chalsUpTo (prefixOf stored H pub st (34 + b)) b =
      List.ofFn (fun j : Fin 6 => if j.val < b then
        SelectedChallengeMap.rhoOf (chalVal (chalAt stored H pub st (34 + j.val))) else 0) := by
    intro b hb
    unfold chalsUpTo
    congr 1
    funext j
    split_ifs with hj
    · rw [readChal_prefix stored H pub st (34 + b) (34 + j.val) (by omega)]
    · rfl
  refine ⟨lamV, (chalAt stored H pub st 33).2, rounds, hlen, ?_, ?_, roundsFrom_honest _ _ _⟩
  · rw [typed_claims D E stored H pub st p q 40 33 (by omega) (by omega) (by omega) _ _ hm33, hc33]
  · intro b hb
    have hk := hmb b hb
    refine ⟨AspisR33.claimsMessage (finalPair F U (prefixOf stored H pub st (34 + b)) b).1
        (finalPair F U (prefixOf stored H pub st (34 + b)) b).2,
      chalVal (chalAt stored H pub st (34 + b)), (chalAt stored H pub st (34 + b)).2, ?_, ?_, ?_⟩
    · rw [typed_claims D E stored H pub st p q 40 (34 + b) (by omega) (by omega) (by omega) _ _ hk]
      rw [← claims_ordinary stored H pub st (34 + b) (by omega) (by omega) (by omega) _ _ hk]
    · rw [AspisR33.decodePairS_claimsMessage]
      have hb'' : b < (roundsFrom cs F (U (SelectedChallengeMap.rhoOf lamV))).length := by
        rw [roundsFrom_length]; simp [cs]; omega
      have htake : (List.ofFn (fun j : Fin 6 => if j.val < b then
          SelectedChallengeMap.rhoOf (chalVal (chalAt stored H pub st (34 + j.val))) else 0)).take b =
          cs.take b := by
        apply List.ext_getElem (by simp [cs])
        intro j h1 h2
        simp only [List.getElem_take, List.getElem_ofFn, cs]
        have hj : j < b := by simp at h1; omega
        rw [if_pos hj]
      have hpair : finalPair F U (prefixOf stored H pub st (34 + b)) b =
          ((roundsFrom cs F (U (SelectedChallengeMap.rhoOf lamV)))[b]'hb'').2 := by
        unfold finalPair
        rw [readChal_prefix stored H pub st (34 + b) 33 (by omega), hchals b hb,
          roundsFrom_pair_take _ cs (by simp [cs]) b htake F (U (SelectedChallengeMap.rhoOf lamV)),
          List.getElem?_eq_getElem hb'']
        rfl
      rw [hpair]
    · have hf := roundsFrom_fst cs F (U (SelectedChallengeMap.rhoOf lamV)) b
        (by simp [cs]; omega)
      rw [List.getElem?_eq_getElem (by rw [roundsFrom_length]; simp [cs]; omega)] at hf
      simp only [Option.map_some, cs, List.getElem?_ofFn] at hf
      simp only [show b < 6 from hb, dite_true, Option.some.injEq] at hf
      exact hf

#print axioms roundsFrom_length
#print axioms roundsFrom_honest
#print axioms roundsFrom_fst
#print axioms roundsFrom_pair_take
#print axioms readChal_prefix
#print axioms typed_full_entry
#print axioms typed_claims
#print axioms claims_ordinary
#print axioms final_rows
end AspisRefine.HonestFinalRowsW5
