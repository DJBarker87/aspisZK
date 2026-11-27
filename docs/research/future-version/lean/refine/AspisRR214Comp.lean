import AspisRR212Composed
import AspisRR187Windows

/-! Round 214: `RefBudget` from a compression-call budget of the adversary.

The reference run `refProg ρ D n z` (round 211) is a program in the oracle monad: the adversary's own
reads answered by the oracle `J`, the public reads of each honest call after its reply (a function of
the root `ρ j`), and the verifier on the submitted input.  Its log is therefore a function of the
campaign `C`, of `J`, and of the replies, and a budget on the compression calls of the adversary's
reads against every oracle and every reply bounds the reference log without an oracle and a tape
realising the roots.

* `CampComp J C u c`: the adversary's reads along the run of `C` against `J`, with `u` compression
  calls already charged, number at most `c` compression calls; an honest call is entered with every
  reply (as rounds 187 and 190 quantify over every pair of replies).
* `postRef_comp`: the public reads of one honest call (72 reads of the duplex chain and the challenge
  read, each at most 4096 bytes) cost at most `Ppost = 73 * compressionCalls 4096`.
* `ref_comp`: the compression calls of the whole reference log are at most
  `c + n * (Ppost + 1) + Ppost + C_V`; `refBudget_of_comp`: `RefBudget C D (QRef n c) (64 * QRef n c)`.
* `RR_end_N_comp`: round 212's `RR_end_N_composed` at those figures, premises `viewBudget`,
  `AdvBudgetN C Q_H` and `∀ J, CampComp J C 0 c`.
The realisation of an arbitrary root vector by an oracle and a tape (round 213) is not proved and is not
used.  No restriction on what the adversary submits or queries; `c` bounds its hashing work. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round214
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
open AspisRR.Round211
attribute [local instance] Classical.propDecidable
theorem shape_le (row : Nat) (tag : Fin 256) (n : Nat) (h : Round84.semanticShape row = some (tag, n)) :
    n ≤ 3712 := by
  unfold Round84.semanticShape at h
  split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> omega

theorem width_le (row n : Nat) (h : Round84.openingWidth row = some n) : n ≤ 2048 := by
  unfold Round84.openingWidth at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

theorem lengthBytes_length (n : Nat) : (RawTranscriptFrameBytes.lengthBytes n).length = 4 := by
  simp [RawTranscriptFrameBytes.lengthBytes]

theorem payload_len (row : Nat) : (Round87.payload row).length ≤ 3717 := by
  unfold Round87.payload
  split
  · rename_i tag n h
    have := shape_le row tag n h
    simp only [List.length_append, List.length_singleton, lengthBytes_length, List.length_replicate]
    omega
  · rename_i h
    simp only [List.length_append, lengthBytes_length, List.length_replicate]
    cases hw : Round84.openingWidth row with
    | none => simp
    | some m => have := width_le row m hw; simp; omega

theorem startAddr_len (root : State) :
    (Fixed.semanticStartAddress Round155.fixedPublic root).length ≤ 4096 := by
  simp [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit, Round155.fixedPublic,
    RawTranscriptFrameBytes.semanticDomain, lengthBytes_length, bytes_length]

theorem cc_mono {a b : Nat} (h : a ≤ b) : Round132.compressionCalls a ≤ Round132.compressionCalls b := by
  unfold Round132.compressionCalls
  exact Nat.div_le_div_right (by omega)

/-- The compression calls of one read of at most 4096 bytes. -/
def Bread : Nat := Round132.compressionCalls 4096

theorem producing_len (root s : State) (n : Nat) (hn : n ≤ 71) :
    (Round77.producingInput Round155.fixedPublic root Round87.payload n s).length ≤ 4096 := by
  have h1 := payload_len ((n - 1) / 2)
  have h2 := payload_len ((n - 56) / 2 + 27)
  have h3 := payload_len ((n - 73) / 2 + 32)
  unfold Round77.producingInput
  split_ifs
  · exact startAddr_len root
  all_goals
    simp only [RawTranscriptFrameBytes.absorb, RawTranscriptFrameBytes.rowZero,
      RawTranscriptFrameBytes.reseed, Fixed.advanceInput, List.length_append, bytes_length,
      List.length_cons, List.length_nil, List.length_singleton,
      RawTranscriptFrameBytes.openingDomain]
    omega

theorem buildLog_comp (H : Bytes → State) (root : State) :
    ∀ n : Nat, n ≤ 71 →
      Round187.compSum (Round77.buildLog H Round155.fixedPublic root Round87.payload n) ≤
        (n + 1) * Bread
  | 0, _ => by
      simp only [Round77.buildLog, Round187.compSum_cons]
      have := cc_mono (a := (Fixed.semanticStartAddress Round155.fixedPublic root).length)
        (b := 4096) (startAddr_len root)
      simp only [Round187.compSum, List.map_nil, List.sum_nil, Bread] at this ⊢
      omega
  | n + 1, hn => by
      have ih := buildLog_comp H root n (by omega)
      have hl := producing_len root
        (Round77.buildState H Round155.fixedPublic root Round87.payload n) (n + 1) hn
      have hc := cc_mono hl
      rw [Nat.succ_mul (n + 1) Bread]
      simp only [Round77.buildLog, Round187.compSum_append, Round187.compSum_cons]
      have e0 : Round187.compSum [] = 0 := rfl
      simp only [e0, Bread] at ih hc ⊢
      omega

/-- The public reads of one honest call in the reference run: 72 reads of the duplex chain and the
challenge read, each of at most 4096 bytes. -/
def Ppost : Nat := 73 * Bread

theorem postRef_comp (root : State) (J : Bytes → State) :
    Round187.compSum (eval J (postRef root)).1 ≤ Ppost := by
  have e : (eval J (postRef root)).1 =
      Round77.buildLog J Round155.fixedPublic root Round87.payload 71 ++
        [(Fixed.challengeInput (Round77.buildState J Round155.fixedPublic root Round87.payload 71),
          J (Fixed.challengeInput
            (Round77.buildState J Round155.fixedPublic root Round87.payload 71)))] := by
    simp only [postRef, eval_bind, Round87.capture_eval, Round77.build_eval, eval,
      List.append_nil]
  rw [e, Round187.compSum_append]
  have b := buildLog_comp J root 71 le_rfl
  have hc := cc_mono (a := (Fixed.challengeInput
    (Round77.buildState J Round155.fixedPublic root Round87.payload 71)).length) (b := 4096)
    (by simp [Fixed.challengeInput, bytes_length])
  simp only [Round187.compSum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
    Ppost, Bread] at b hc ⊢
  omega

#print axioms postRef_comp

/-! ### The compression budget of an adversary campaign

`CampComp J C u c`: along the run of the campaign `C` against the oracle `J`, with `u` compression calls
already charged, the compression calls of the adversary's own reads (the reads of its asks and of the
program it finally submits) stay within `c`.  An honest call is entered with every possible reply (the
quantifier in the `call` case), as rounds 187 and 190 quantify over every pair of replies. -/
def CampComp (J : Bytes → State) : {n : Nat} → CampN n → Nat → Nat → Prop
  | _, .submit P, u, c => u + Round187.compSum (eval J P).1 ≤ c
  | _, .ask a f, u, c => CampComp J (f (J a)) (u + Round132.compressionCalls a.length) c
  | _, .call f, u, c => ∀ r, CampComp J (f r) u c

/-- The same for the state of the reference run. -/
def OkSt (J : Bytes → State) : StR → Nat → Nat → Prop
  | .fresh C _ _ _ _, u, c => CampComp J C u c
  | .ready f _ _ _ _, u, c => ∀ r, CampComp J (f r) u c
  | .after f _ _ _ _ _, u, c => ∀ r, CampComp J (f r) u c

theorem subRef_log (J : Bytes → State) (P : Program Bytes State Input) :
    ∀ (j : Nat) (xs hs : List Public) (q : Nat),
      (eval J (subRef P j xs hs q)).1 = (eval J P).1 := by
  induction P with
  | done i => intro j xs hs q; simp only [subRef, eval]
  | ask a k ih =>
    intro j xs hs q
    simp only [subRef, eval]
    rw [ih (J a) j xs hs (q + 1)]

theorem adv0_comp (J : Bytes → State) (c : Nat) :
    ∀ {m : Nat} (C : CampN m) (j : Nat) (xs hs : List Public) (q u : Nat),
      CampComp J C u c →
      ∃ u', u ≤ u' ∧
        Round187.compSum (eval J (adv0Ref C j xs hs q)).1 + u ≤ u' + 1 ∧
        OkSt J (eval J (adv0Ref C j xs hs q)).2 u' c := by
  intro m C
  induction C with
  | submit P =>
    intro j xs hs q u h
    refine ⟨u, le_rfl, ?_, ?_⟩
    · simp only [adv0Ref, eval]
      have e0 : Round187.compSum [] = 0 := rfl
      omega
    · simpa only [adv0Ref, eval, OkSt] using h
  | ask a f ih =>
    intro j xs hs q u h
    obtain ⟨u', hu, hs', hok⟩ := ih (J a) j xs hs (q + 1)
      (u + Round132.compressionCalls a.length) h
    refine ⟨u', by omega, ?_, ?_⟩
    · simp only [adv0Ref, eval, Round187.compSum_cons]
      omega
    · simpa only [adv0Ref, eval] using hok
  | call f ih =>
    intro j xs hs q u h
    refine ⟨u, le_rfl, ?_, ?_⟩
    · simp only [adv0Ref, eval, Round187.compSum_cons]
      have e0 : Round187.compSum [] = 0 := rfl
      have e1 : Round132.compressionCalls ([] : Bytes).length = 1 := by
        simp [Round132.compressionCalls]
      omega
    · simpa only [adv0Ref, eval, OkSt, CampComp] using h

/-- Public compression calls of one stage of the reference run: the call's read at `[]` and the
public reads after the call. -/
def Pst : Nat := Ppost + 1

theorem mid_comp (J : Bytes → State) (c : Nat) (z : StR) (u : Nat) (h : OkSt J z u c) :
    ∃ u', u ≤ u' ∧
      Round187.compSum (eval J (midRef z)).1 + u ≤ u' + Pst ∧
      OkSt J (eval J (midRef z)).2 u' c := by
  cases z with
  | fresh C j xs hs q =>
    obtain ⟨u', hu, h1, h2⟩ := adv0_comp J c C j xs hs q u h
    refine ⟨u', hu, ?_, ?_⟩
    · simp only [midRef]; unfold Pst; omega
    · simpa only [midRef] using h2
  | ready f j xs hs q =>
    refine ⟨u, le_rfl, ?_, ?_⟩
    · simp only [midRef, eval]
      have e0 : Round187.compSum [] = 0 := rfl
      omega
    · simpa only [midRef, eval] using h
  | after f j xs hs q root =>
    have hp := postRef_comp root J
    obtain ⟨u', hu, h1, h2⟩ := adv0_comp J c (f (eval J (postRef root)).2) (j + 1)
      (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q u (h _)
    refine ⟨u', hu, ?_, ?_⟩
    · simp only [midRef, eval_bind, Round187.compSum_append]
      unfold Pst; omega
    · simpa only [midRef, eval_bind] using h2

theorem run_comp (J : Bytes → State) (c : Nat) (D : LiteralByteProtocol.Decoder) :
    ∀ {m : Nat} (C : CampN m) (j : Nat) (xs hs : List Public) (q u : Nat),
      CampComp J C u c →
      Round187.compSum (eval J (runRefG D C j xs hs q)).1 + u ≤ c + Round133.C_V := by
  intro m C
  induction C with
  | submit P =>
    intro j xs hs q u h
    simp only [runRefG, eval_bind, Round187.compSum_append, subRef_log]
    have hv := Round187.verifier_compSum D J
      (eval J (subRef P j xs hs q)).2.forgery
    simp only [CampComp] at h
    simp only [Vt, eval_bind, eval, List.append_nil] at hv ⊢
    have e0 : Round187.compSum (eval J P).1 + u ≤ c := by omega
    omega
  | ask a f ih =>
    intro j xs hs q u h
    have := ih (J a) j xs hs (q + 1) (u + Round132.compressionCalls a.length) h
    simp only [runRefG, eval, Round187.compSum_cons]
    omega
  | call f ih =>
    intro j xs hs q u h
    have := ih none (j + 1) xs hs q u (h none)
    simpa only [runRefG] using this

theorem ref_comp (J : Bytes → State) (ρ : Nat → State) (c : Nat)
    (D : LiteralByteProtocol.Decoder) :
    ∀ (k : Nat) (z : StR) (u : Nat), OkSt J z u c →
      Round187.compSum (eval J (refProg ρ D k z)).1 + u ≤ c + k * Pst + Ppost + Round133.C_V := by
  intro k
  induction k with
  | zero =>
    intro z u h
    cases z with
    | fresh C j xs hs q =>
      have := run_comp J c D C j xs hs q u h
      simp only [refProg, finG]
      omega
    | ready f j xs hs q =>
      have := run_comp J c D (.call f) j xs hs q u h
      simp only [refProg, finG]
      omega
    | after f j xs hs q root =>
      have hp := postRef_comp root J
      have := run_comp J c D (f (eval J (postRef root)).2) (j + 1)
        (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q u (h _)
      simp only [refProg, finG, eval_bind, Round187.compSum_append]
      omega
  | succ k ih =>
    intro z u h
    obtain ⟨u', hu, h1, h2⟩ := mid_comp J c z u h
    have hok : OkSt J (updRoot ρ (eval J (midRef z)).2) u' c := by
      generalize (eval J (midRef z)).2 = w at h2 ⊢
      cases w <;> simpa only [updRoot, OkSt] using h2
    have := ih _ u' hok
    simp only [refProg, eval_bind, Round187.compSum_append]
    rw [Nat.succ_mul k Pst]
    omega

#print axioms ref_comp

theorem length_le_compSum : ∀ L : List (Bytes × State), L.length ≤ Round187.compSum L
  | [] => by simp [Round187.compSum]
  | e :: L => by
      have := length_le_compSum L
      have h1 := Round132.read_le_compressions e.1.length
      simp only [Round187.compSum_cons, List.length_cons]
      omega

/-- The figure of the compression budget: the adversary's `c`, the public compression calls of the `n`
honest calls (each at most `Pst`, with the final stage's public reads `Ppost`) and the verifier's `C_V`. -/
def QRef (n c : Nat) : Nat := c + n * Pst + Ppost + Round133.C_V

/-- `RefBudget` from the adversary's compression budget `c`: first reads at most `QRef n c`, distinct
windows at most `64 * QRef n c`. -/
theorem refBudget_of_comp {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (c : Nat)
    (hc : ∀ J : Bytes → State, CampComp J C 0 c) :
    RefBudget C D (QRef n c) (64 * QRef n c) := by
  intro ρ J
  have h := ref_comp J ρ c D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)) 0
    (by simpa only [toR, OkSt] using hc J)
  have hl := length_le_compSum
    (eval J (refProg ρ D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))).1
  refine ⟨(VerifierCallBudget.firstReads_le_length _ _).trans ?_,
    (Round187.distinctW_le_compressions _).trans ?_⟩
  · unfold QRef; omega
  · exact Nat.mul_le_mul_left _ (by unfold QRef; omega)

/-- The N-call END bound with `RefBudget` discharged by the compression budget.  Premises: the
adversary's read budget `AdvBudgetN C Q_H` (round 203), the views' read budgets `viewBudget`, and the
compression budget `hcomp`.  The conclusion is `RR_end_N_composed` (round 212) at `Q = QRef n c`,
`W = 64 * QRef n c`. -/
theorem RR_end_N_comp {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (c : Nat) (hcomp : ∀ J : Bytes → State, CampComp J C 0 c) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      AspisRR.Round190.ksEps (traceLenN n + Q_H) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n (64 * QRef n c) (QRef n c) + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  AspisRR.Round212.RR_end_N_composed C D iv Q_H coins Qv viewBudget advBudget
    (64 * QRef n c) (QRef n c) (refBudget_of_comp C D c hcomp)

/-- Satisfiability of the premise: a campaign that makes one honest call and submits the empty program
meets the compression budget `0`. -/
theorem campComp_example (i : Input) (J : Bytes → State) :
    CampComp J (CampN.call (fun _ => CampN.submit (Program.done i))) 0 0 := by
  intro r
  simp only [CampComp, eval, Round187.compSum]
  simp

#print axioms refBudget_of_comp
#print axioms RR_end_N_comp
#print axioms campComp_example
end AspisRR.Round214
end
