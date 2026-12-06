import AspisPrivacyCertificate39P
import CausalGamePublication10
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate48.lean (sha256 2215aba30209a5a5): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 4 (suffix 48): the whole-call decoder and the exact fresh Hit constant.

What this file closes, and what it does not.

CLOSED (kernel-checked, no new premise):
 (a) wholeReads48: the replay log of the extended observation (GamePublication with its
     115 transcript answers, plus the recorded path-replay log).  It adds the causal
     lane's transcriptReads10 and leafReads10 to the pass-3 path replay.  The decoder
     det48 is the canonical decoder over that log, so it is a function of the
     observation only (det48_pub_only), and transcript_length48 / scanner_length48
     give the exact counts (115 transcript reads, none of which is an oracle ask of
     the simulator: their answers are observation fields).
 (b) hit_bound_guarded48: the Round151 fresh Hit bound for the cache-mode translation
     with det48, with the inventory, budget and range premises of fresh_hit_bound
     replaced by FIVE numerical parameters (Nn, Q, F, M and the class count
     156044361): the exact constant is
       156044361 * (Nn * ((Q*F)/(M - Q*F))).
     hit_const48 bounds it by Q*Nn*(2*156044361*F)/M when 2*(Q*F) <= M.
 NOT CLOSED: WholeCallCover (the single named attachment) is still a premise of
 hit_bound_guarded48 (att), now stated for det48.  The stable extensions, SameRest,
 AddressOnly, the class map g and the inventory selection `actual` are premises of
 the Round151 theorem and are not instantiated for the real call here.  Nothing here
 proves that any read of the real call lies in a window. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate48P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23 PVSim.Round23.Provenance AspisRR.Repaired
open PTOP.AspisPrivacyCertificate39P
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false

/-! ### (a) the decoder of the real call -/

/-- Extended observation: the game publication (with transcript answers) and the recorded
log of the verifier-style path replay. -/
abbrev Obs48 : Type := GamePublication × List (Bytes × State)

/-- Transcript reads (observation fields), opened-leaf reads (observation fields) and the
path-replay log. -/
def wholeReads48 (x : AspisRR.Public) (o : Obs48) : List (Bytes × State) :=
  transcriptReads10 x o.1 ++ leafReads10 x o.1 ++ o.2

def det48 (x : AspisRR.Public) (S : Bytes → Prop) : Option Obs48 → Bytes → Option State :=
  canonicalDetO39 S (wholeReads48 x)

theorem det48_pub_only (x : AspisRR.Public) (S : Bytes → Prop) {o o' : Obs48}
    (h : o = o') : canonicalDet39 S (wholeReads48 x) o = canonicalDet39 S (wholeReads48 x) o' := by
  rw [h]

theorem flatMap_const_length48 {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, h]; ring

theorem flatMap_le_length48 {α β : Type} (l : List α) (f : α → List β) (F : Nat)
    (h : ∀ a, (f a).length ≤ F) : (l.flatMap f).length ≤ l.length * F := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a
    nlinarith

theorem row_reads_length48 (x : AspisRR.Public) (z : Row4) : (z.reads x).length = 3 := rfl

theorem block_reads_length48 (b : Block5) : b.reads.length = 3 := rfl

theorem pair_reads_length48 (p : Pair5) : p.reads.length = 2 := rfl

theorem scanner_length48 (g : GamePublication) : (scanner10 g).reads.length = 17 := by
  have h : (((List.range 8).map (scannerPair10 g)).flatMap Pair5.reads).length = 16 := by
    rw [flatMap_const_length48 _ _ 2 pair_reads_length48]; simp
  simp only [QueryReceipt5.reads, scanner10, List.length_cons, h]

/-- Exact count of the transcript part of the replay log: 1 start, 27 semantic rows of 3,
the opening start, four opening rows of 3, the scanner (absorb + 8 pairs) and the rho row.
None is an oracle ask of the simulator. -/
theorem transcript_length48 (x : AspisRR.Public) (g : GamePublication) :
    (transcriptReads10 x g).length = 115 := by
  have h1 : ((List.range 27).flatMap (fun r => (semanticRow10 g r).reads x)).length = 81 := by
    rw [flatMap_const_length48 _ _ 3 (fun r => row_reads_length48 x _)]; simp
  have h2 : ((List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads)).length = 12 := by
    rw [flatMap_const_length48 _ _ 3 (fun r => block_reads_length48 _)]; simp
  simp only [transcriptReads10, List.length_append, List.length_singleton, h1, h2,
    scanner_length48, block_reads_length48]

/-- Hidden addresses of the real call are exactly the non-shared cached addresses that the
observation does not determine. -/
theorem hidden48_iff (x : AspisRR.Public) (S : Bytes → Prop) (o : Option Obs48)
    (c : Bytes → Option State) (i : Bytes) :
    AspisRR.Round139.Hidden S (det48 x S) o c i ↔
      ¬S i ∧ c i ≠ none ∧ (match o with | none => True | some pi => ∀ e ∈ wholeReads48 x pi, e.1 ≠ i) := by
  unfold det48
  rw [hidden_canonical_iff39]
  cases o <;> exact Iff.rfl

/-- Readback on honest runs, with the three parts of the log as explicit premises:
`tl` (transcript and opened-leaf entries are honest reads) is the whole-call readback of the
causal lane (not supplied here); `rp` is canonical_replay_readback39 for the path part. -/
theorem det48_readback (x : AspisRR.Public) (S : Bytes → Prop) (o : Obs48)
    (log : List (Bytes × State)) (cache : Bytes → Option State)
    (tl : ∀ e ∈ transcriptReads10 x o.1 ++ leafReads10 x o.1, e ∈ log)
    (rp : ∀ e ∈ o.2, e ∈ log)
    (cached : ∀ e ∈ log, ¬S e.1 → cache e.1 = some e.2) :
    ∀ a b, canonicalDet39 S (wholeReads48 x) o a = some b → cache a = some b := by
  refine canonical_readback39 (log := log) ?_ cached
  intro e he
  simp only [wholeReads48, List.mem_append] at he
  rcases he with (h | h) | h
  · exact tl e (List.mem_append_left _ h)
  · exact tl e (List.mem_append_right _ h)
  · exact rp e h

/-! ### (b) the exact constant -/

theorem term_le48 (W M c : Nat) (hM : M ≤ c) (hW : W < M) :
    (W : ℚ) / ((c : ℚ) - W) ≤ (W : ℚ) / ((M : ℚ) - W) := by
  have h1 : (0 : ℚ) < (M : ℚ) - W := by
    have : (W : ℚ) < M := by exact_mod_cast hW
    linarith
  have h2 : (M : ℚ) ≤ c := by exact_mod_cast hM
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg W) h1
  linarith

theorem inventory_uniform48 {J : Type} {Alph : J → Type} [∀ j, Fintype (Alph j)]
    (act : Finset J) (Nn W M : Nat) (hN : act.card ≤ Nn) (hM : ∀ j, M ≤ Fintype.card (Alph j))
    (hW : W < M) :
    (∑ j ∈ act, ((W : Nat) : ℚ) / ((Fintype.card (Alph j) : ℚ) - ((W : Nat) : ℚ))) ≤
      (Nn : ℚ) * ((W : ℚ) / ((M : ℚ) - W)) := by
  have hterm : ∀ j ∈ act, ((W : Nat) : ℚ) / ((Fintype.card (Alph j) : ℚ) - ((W : Nat) : ℚ)) ≤
      (W : ℚ) / ((M : ℚ) - W) := fun j _ => term_le48 W M _ (hM j) hW
  have hs := Finset.sum_le_card_nsmul act _ _ hterm
  rw [nsmul_eq_mul] at hs
  refine hs.trans ?_
  have hpos : (0 : ℚ) ≤ (W : ℚ) / ((M : ℚ) - W) := by
    have : (W : ℚ) < M := by exact_mod_cast hW
    exact div_nonneg (Nat.cast_nonneg W) (by linarith)
  have : (act.card : ℚ) ≤ Nn := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_right this hpos

theorem hit_const48 (P Nn Q F M : Nat) (hM : 0 < M) (h : 2 * (Q * F) ≤ M) :
    (P : ℚ) * ((Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ)))) ≤
      (Q : ℚ) * Nn * (2 * P * F) / M := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hh : (2 : ℚ) * ((Q * F : Nat) : ℚ) ≤ M := by exact_mod_cast h
  have hpos : (0 : ℚ) < (M : ℚ) - ((Q * F : Nat) : ℚ) := by
    have : (0 : ℚ) ≤ ((Q * F : Nat) : ℚ) := Nat.cast_nonneg _
    linarith
  have key : ((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ)) ≤
      2 * ((Q * F : Nat) : ℚ) / M := by
    have h0 : (0 : ℚ) ≤ ((Q * F : Nat) : ℚ) := Nat.cast_nonneg _
    have hm2 : (0 : ℚ) < (M : ℚ) / 2 := by linarith
    have step : ((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ)) ≤
        ((Q * F : Nat) : ℚ) / ((M : ℚ) / 2) :=
      div_le_div_of_nonneg_left h0 hm2 (by linarith)
    refine step.trans (le_of_eq ?_)
    field_simp
  have hc : (0 : ℚ) ≤ (P : ℚ) * Nn := by positivity
  calc (P : ℚ) * ((Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ))))
      = ((P : ℚ) * Nn) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ))) := by ring
    _ ≤ ((P : ℚ) * Nn) * (2 * ((Q * F : Nat) : ℚ) / M) := mul_le_mul_of_nonneg_left key hc
    _ = (Q : ℚ) * Nn * (2 * P * F) / M := by push_cast; ring

/-- The fresh Hit bound for the cache-mode translation with the whole-call decoder det48.
The class count is the discharged 156044361; the inventory, window budget and range premises of
Round151.fresh_hit_bound are replaced by:
  Nn  - a bound on the number of unshown coordinates the run selects (`actual`),
  Q   - a bound on the observer's suffix log length,
  F   - a bound on the number of operand windows of one address,
  M   - a lower bound on every coordinate alphabet,
with Q*F < M.  Constant: 156044361 * (Nn * ((Q*F)/(M - Q*F))).  `att` is the single
named WholeCallCover attachment (for det48); it is NOT discharged here. -/
theorem hit_bound_guarded48 {R : Type} {C0 D0 : Type}
    {X C K J : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    {Alph : J → Type} [∀ j, Fintype (Alph j)] [∀ j, Nonempty (Alph j)]
    [∀ j, DecidableEq (Alph j)] (s : CallInputs21 C0 D0)
    (x0 : AspisRR.Public)
    (g : X → ((j : J) → Alph j) → GuardedClass21 s)
    (actual : X → ((j : J) → Alph j) → Finset J)
    (ext : X → GuardedClass21 s → ((j : J) → Alph j) → Finset J)
    (stable : ∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l))
    (agree : ∀ x u, ext x (g x u) u = actual x u)
    (coins : X → ((j : J) → Alph j) → Set C) (slots : X → ((j : J) → Alph j) → Set Nat)
    (ci : X → ((j : J) → Alph j) → C → K) (ti : X → ((j : J) → Alph j) → Nat → State)
    (split : ∀ x u v, (∀ j, j ∉ actual x u → v j = u j) →
      AspisRR.Round141.SameRest (coins x u) (slots x u) (ci x u) (ci x v) (ti x u) (ti x v))
    (S : Bytes → Prop) (H : X → Bytes → State)
    (p : (C → K) → AspisRR.Round146.Code Bytes State Obs48)
    (ao : AspisRR.Round151.AddressOnly coins slots ci ti g S H p)
    (post : X → Option Obs48 → Program Bytes State R)
    (windows : (j : J) → Bytes → List (Alph j))
    (att : WholeCallCover39 S (wholeReads48 x0)
      (fun x u => AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))) actual windows)
    (Nn Q F M : Nat)
    (cardActual : ∀ x u, (actual x u).card ≤ Nn)
    (winLen : ∀ j i, (windows j i).length ≤ F)
    (suffixLen : ∀ x u, (eval
      (AspisRR.Round139.programmed (canonicalDetO39 S (wholeReads48 x0))
        (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2 (H x))
      (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)).1.length ≤ Q)
    (alphabet : ∀ j, M ≤ Fintype.card (Alph j))
    (small : Q * F < M) :
    AspisV8R19.OracleResampling.mean (fun x => AspisV8R19.OracleResampling.mean (fun u =>
      if ¬AspisRR.Round146.Alias S (H x) (ti x u) (p (ci x u)) ∧
        AspisRR.Round147.Hit S (canonicalDetO39 S (wholeReads48 x0)) (H x)
          (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u)))
          (post x (AspisRR.Round147.run S (H x) (ti x u) (p (ci x u))).2)
      then (1:ℚ) else 0)) ≤
      ((156044361 : Nat) : ℚ) * ((Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ)))) := by
  have hM : (Q * F : Nat) < M := small
  have hnn : (0 : ℚ) ≤ (Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ))) := by
    have : ((Q * F : Nat) : ℚ) < M := by exact_mod_cast hM
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by linarith))
  exact hit_bound_guarded39 s g actual ext stable agree coins slots ci ti split S H p ao
    (wholeReads48 x0) post windows (fun _ => Q * F) att
    (fun x u j => (flatMap_le_length48 _ _ F (fun r => winLen j r.1)).trans
      (Nat.mul_le_mul_right F (suffixLen x u)))
    (fun j => lt_of_lt_of_le small (alphabet j))
    ((Nn : ℚ) * (((Q * F : Nat) : ℚ) / ((M : ℚ) - ((Q * F : Nat) : ℚ)))) hnn
    (fun x u => (inventory_uniform48 (actual x u) Nn (Q * F) M (cardActual x u) alphabet hM))


/-! ### PreAny: the exact constant of the Round149 Addressing certificate

The Addressing certificate (answer graphs aa, ap and coin graphs ka, kp, each checked by Erased on all inputs)
is NOT instantiated for the real call here.  This theorem only turns its four index cardinalities and the two
alphabet sizes into the explicit constant. -/

theorem preany_const48 {I A C K O R : Type} [DecidableEq I] [DecidableEq C]
    [Fintype I] [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype C] [Fintype K] [Nonempty K] [DecidableEq K] {n : Nat} {PA QA PK QK : Type}
    [Fintype PA] [Fintype QA] [Fintype PK] [Fintype QK]
    (S : I → Prop) (default : A) (pre : Program I A R)
    (p : (C → K) → AspisRR.Round146.Code I A O)
    (aa : PA → AspisRR.Round149.AnswerGraph I A C K n) (ap : QA → AspisRR.Round149.AnswerGraph I A C K n)
    (ka : PK → AspisRR.Round149.CoinGraph I A C K n) (kp : QK → AspisRR.Round149.CoinGraph I A C K n)
    (h : AspisRR.Round149.Addressing S default pre p aa ap ka kp)
    (a1 a2 k1 k2 MA MK : Nat)
    (hPA : Fintype.card PA ≤ a1) (hQA : Fintype.card QA ≤ a2)
    (hPK : Fintype.card PK ≤ k1) (hQK : Fintype.card QK ≤ k2)
    (hMA : MA ≤ Fintype.card A) (hMK : MK ≤ Fintype.card K) (hMA0 : 0 < MA) (hMK0 : 0 < MK) :
    AspisRR.Round149.mass (fun x : AspisRR.Round149.Space I A C K n =>
      AspisRR.Round146.Bad S x.2.1 (AspisRR.Round141.extend default x.2.2) pre (p x.1)) ≤
      ((a1 + a2 : Nat) : ℚ) / MA + ((k1 + k2 : Nat) : ℚ) / MK := by
  have b := AspisRR.Round149.bad_bound S default pre p aa ap ka kp h
  have hAq : (0 : ℚ) < MA := by exact_mod_cast hMA0
  have hKq : (0 : ℚ) < MK := by exact_mod_cast hMK0
  have hAc : (MA : ℚ) ≤ Fintype.card A := by exact_mod_cast hMA
  have hKc : (MK : ℚ) ≤ Fintype.card K := by exact_mod_cast hMK
  have ea : ((Fintype.card PA : ℚ) + Fintype.card QA) / Fintype.card A ≤ ((a1 + a2 : Nat) : ℚ) / MA := by
    have hn : ((Fintype.card PA : ℚ) + Fintype.card QA) ≤ ((a1 + a2 : Nat) : ℚ) := by
      push_cast
      have h1 : (Fintype.card PA : ℚ) ≤ a1 := by exact_mod_cast hPA
      have h2 : (Fintype.card QA : ℚ) ≤ a2 := by exact_mod_cast hQA
      linarith
    have h0 : (0 : ℚ) ≤ (Fintype.card PA : ℚ) + Fintype.card QA := by positivity
    calc ((Fintype.card PA : ℚ) + Fintype.card QA) / Fintype.card A
        ≤ ((Fintype.card PA : ℚ) + Fintype.card QA) / MA :=
          div_le_div_of_nonneg_left h0 hAq hAc
      _ ≤ ((a1 + a2 : Nat) : ℚ) / MA := div_le_div_of_nonneg_right hn hAq.le
  have ek : ((Fintype.card PK : ℚ) + Fintype.card QK) / Fintype.card K ≤ ((k1 + k2 : Nat) : ℚ) / MK := by
    have hn : ((Fintype.card PK : ℚ) + Fintype.card QK) ≤ ((k1 + k2 : Nat) : ℚ) := by
      push_cast
      have h1 : (Fintype.card PK : ℚ) ≤ k1 := by exact_mod_cast hPK
      have h2 : (Fintype.card QK : ℚ) ≤ k2 := by exact_mod_cast hQK
      linarith
    have h0 : (0 : ℚ) ≤ (Fintype.card PK : ℚ) + Fintype.card QK := by positivity
    calc ((Fintype.card PK : ℚ) + Fintype.card QK) / Fintype.card K
        ≤ ((Fintype.card PK : ℚ) + Fintype.card QK) / MK :=
          div_le_div_of_nonneg_left h0 hKq hKc
      _ ≤ ((k1 + k2 : Nat) : ℚ) / MK := div_le_div_of_nonneg_right hn hKq.le
  have e1 : (Fintype.card PA : ℚ) / Fintype.card A + (Fintype.card QA : ℚ) / Fintype.card A =
      ((Fintype.card PA : ℚ) + Fintype.card QA) / Fintype.card A := by ring
  have e2 : (Fintype.card PK : ℚ) / Fintype.card K + (Fintype.card QK : ℚ) / Fintype.card K =
      ((Fintype.card PK : ℚ) + Fintype.card QK) / Fintype.card K := by ring
  linarith

end PTOP.AspisPrivacyCertificate48P

#print axioms PTOP.AspisPrivacyCertificate48P.det48_pub_only
#print axioms PTOP.AspisPrivacyCertificate48P.transcript_length48
#print axioms PTOP.AspisPrivacyCertificate48P.hidden48_iff
#print axioms PTOP.AspisPrivacyCertificate48P.det48_readback
#print axioms PTOP.AspisPrivacyCertificate48P.inventory_uniform48
#print axioms PTOP.AspisPrivacyCertificate48P.hit_const48
#print axioms PTOP.AspisPrivacyCertificate48P.hit_bound_guarded48
#print axioms PTOP.AspisPrivacyCertificate48P.preany_const48
#print axioms PTOP.AspisPrivacyCertificate48P.transcript_length48
