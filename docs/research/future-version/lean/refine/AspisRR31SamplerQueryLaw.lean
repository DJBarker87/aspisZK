import AspisRR30SamplerAttachment
import AspisRR28SemanticPaid

/-! Honest wallet sampling query laws. These are HW-SPEC conformance items,
not implementations of the absent production note generator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O R X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- Per-sample issued digest queries, including repeated/cached reads. -/
def SamplerQueryCap (sample : Nat → Seed → Program Bytes State O) (c : Nat) : Prop :=
  ∀ i s H, (eval H (sample i s)).1.length ≤ c

/-- G-HONEST-SAMPLE uses OS entropy, field and Poseidon2 computations;
none of its derivations calls the digest oracle. Client conformance OPEN. -/
def SamplerOracleFree (sample : Nat → Seed → Program Bytes State O) : Prop :=
  ∀ i s H, (eval H (sample i s)).1 = []

theorem sampler_free_iff_cap_zero (sample : Nat → Seed → Program Bytes State O) :
    SamplerOracleFree sample ↔ SamplerQueryCap sample 0 := by
  simp only [SamplerOracleFree, SamplerQueryCap, Nat.le_zero, List.length_eq_zero_iff]

theorem sampler_free_toy (o : Nat → Seed → O) :
    SamplerOracleFree (fun i s => .done (o i s)) := by
  intro i s H; rfl

theorem sampler_query_violates (a : Bytes) (o : O) :
    ¬ SamplerOracleFree (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done o)) := by
  intro free
  have h := free 0 () (fun _ => default)
  simp only [eval, List.cons_ne_self] at h

theorem sampler_one_query_cap (a : Bytes) (o : O) :
    SamplerQueryCap (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done o)) 1 := by
  intro i s H; exact Nat.le_refl 1

theorem sampler_public_log (P : Program Bytes State (Public × Witness)) (H : Bytes → State) :
    (eval H (publicOnly P)).1 = (eval H P).1 := by
  induction P with
  | done o => rfl
  | ask a k ih => simp only [publicOnly, eval, ih]

theorem sampler_public_free (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (free : SamplerOracleFree sample) :
    SamplerOracleFree (fun i s => publicOnly (sample i s)) := by
  intro i s H; rw [sampler_public_log]; exact free i s H

theorem sampler_public_cap (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (c : Nat) (cap : SamplerQueryCap sample c) :
    SamplerQueryCap (fun i s => publicOnly (sample i s)) c := by
  intro i s H
  rw [sampler_public_log]
  exact cap i s H

theorem sampler_zero_cap_violates (a : Bytes) (o : O) :
    ¬ SamplerQueryCap (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done o)) 0 := by
  intro cap
  exact sampler_query_violates a o ((sampler_free_iff_cap_zero _).mpr cap)

#print axioms sampler_public_cap
#print axioms sampler_zero_cap_violates

def originWork (origin : Origin) (H : Bytes → State) (P : Trace Tape O) : Nat :=
  AspisRR.MarkedMass.work H (mark (choose origin) P)

theorem originWork_done (origin : Origin) (H : Bytes → State) (o : O) :
    originWork origin H (.done (Tape := Tape) o) = 0 := rfl

theorem originWork_seq (origin : Origin) (H : Bytes → State)
    (P : Trace Tape O) (k : O → Trace Tape R) :
    originWork origin H (seq P k) = originWork origin H P +
      originWork origin H (k (eval H (erase P)).2) := by
  simp only [originWork, mark_seq, AspisRR.OperationalOrigins.work_seq, erase_mark]

theorem originWork_lift (origin actual : Origin) (H : Bytes → State)
    (P : Program Bytes State O) :
    originWork origin H (lift (Tape := Tape) actual P) =
      if actual = origin then (eval H P).1.length else 0 := by
  induction P with
  | done o => simp [originWork, mark, lift, AspisRR.MarkedMass.work, eval]
  | ask a k ih =>
      simp only [originWork, lift, mark, AspisRR.MarkedMass.work, eval, List.length_cons] at *
      by_cases eq : actual = origin <;> simp only [eq, ite_true, ite_false] at ih ⊢ <;>
        simp [choose, eq, ih, Nat.add_comm]

theorem originWork_visit (origin : Origin) (H : Bytes → State)
    (x : Public) (h : History) (r : JointCall Tape) (P : Trace Tape O) :
    originWork origin H (.visit x h r P) = originWork origin H P := rfl

/-- This charges sampler queries against prover-call count, NOT Q_H.
The original complete query log is unchanged. -/
theorem sampler_work_game
    (sample : Nat → Seed → Program Bytes State Public) (c : Nat)
    (cap : SamplerQueryCap sample c)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    originWork .sampler H (game sample code nc pc adv j xs hs q h) + c*j ≤
      c * (eval H (erase (game sample code nc pc adv j xs hs q h))).2.proverCalls := by
  induction adv generalizing j xs hs q h with
  | output f => simp [game, originWork, mark, AspisRR.MarkedMass.work, erase, eval]
  | hash a k ih =>
      simpa only [game, originWork, mark, choose, reduceCtorEq, decide_false,
        AspisRR.MarkedMass.work, Bool.false_eq_true, ite_false, Nat.zero_add, erase, eval]
        using ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · let rh := (eval H (track (code (pc j) x h) h)).2
        have b := ih rh.1.reply (j+1) (x::xs) hs q
          ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩
        simp only [game, if_pos rel, invoke, originWork_seq, originWork_lift,
          reduceCtorEq, ite_false, Nat.zero_add, originWork_visit, erase_seq,
          erase_lift, eval_bind, erase] 
        dsimp only [rh] at b
        have inc : c*j ≤ c*(j+1) := Nat.mul_le_mul_left c (Nat.le_succ j)
        exact (Nat.add_le_add_left inc _).trans b
      · simp only [game, if_neg rel]
        have b := ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩
        have inc : c*j ≤ c*(j+1) := Nat.mul_le_mul_left c (Nat.le_succ j)
        exact (Nat.add_le_add_left inc _).trans b
  | prove_h i k ih =>
      let xh := (eval H (track (sample i (nc j)) h)).2
      let rh := (eval H (track (code (pc j) xh.1 xh.2) xh.2)).2
      have b := ih rh.1.reply (j+1) (xh.1::xs) (xh.1::hs) q
        ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩
      simp only [game, invoke, originWork_seq, originWork_lift, reduceCtorEq,
        ite_true, ite_false, Nat.zero_add, originWork_visit, erase_seq,
        erase_lift, eval_bind, erase]
      dsimp only [xh, rh] at b
      have small : (eval H (track (sample i (nc j)) h)).1.length ≤ c := by
        simpa only [track_eval] using cap i (nc j) H
      simp only [Nat.mul_add, Nat.mul_one] at b
      omega

/-- Sampler starts are bounded with ALL later completion reads retained.
No small sampler-event probability is assumed. -/
theorem sampler_cap_mass
    (sample : Nat → Seed → Program Bytes State Public) (c Q_P : Nat)
    (cap : SamplerQueryCap sample c)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, (eval H (erase P)).2.1.proverCalls ≤ Q_P) →
    lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) ≤
      ((c*Q_P : Nat) : ℚ) * AspisPerStep.RowStarts.capMax := by
  intro P calls
  have eq : lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) ≤
      lazyMean (AspisRR.MarkedMass.erase (mark (choose .sampler) P)) emptyTable
        (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS)
          (mark (choose .sampler) P) emptyTable r.1)) := by
    have transport : lazyMean (observe P) emptyTable (fun r => indicator
        (LoggedHit .sampler AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) r.2.origins emptyTable r.2.log)) =
        lazyMean (AspisRR.MarkedMass.erase (mark (choose .sampler) P)) emptyTable
          (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
            (AspisCharge40.classifier40 AspisOneTx.decodePairS)
            (mark (choose .sampler) P) emptyTable r.1)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [eval_observe]
      apply indicator_iff
      simp only [snapshot]
      rw [loggedHit_eq]
      simp only [OriginHit, List.append_nil, erase_mark]
    rw [← transport]
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [eval_observe]
    apply indicator_mono
    intro hit
    exact loggedHit_mono .sampler AspisRows40.FinalStarts.decFinal
      (FinalClassifier whole (snapshot H P).output)
      (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      (fun _ _ _ _ h => h.1) (snapshot H P).origins emptyTable (snapshot H P).log hit
  apply eq.trans
  apply AspisRR.MarkedMass.paid_hit_mass_of_work _ _ _ AspisPerStep.RowStarts.capMax_nonneg
  · intro a T own pend g decoded
    exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g decoded).trans
      (AspisRowStarts40.charge40_le_capMax a T)
  · intro H
    have b := sampler_work_game sample c cap code nc pc adv H 0 [] [] 0 ⟨emptyTable,[],[]⟩
    have count := calls H
    have ce : complete emptyTable H = H := by funext a; rfl
    rw [ce]
    change originWork .sampler H P ≤ c*Q_P
    simp only [P, experiment, originWork_seq, originWork_lift, reduceCtorEq,
      ite_false, originWork_done, Nat.add_zero]
    simp only [P, experiment, erase_seq, eval_bind, erase_lift, erase, eval] at count
    simpa only [Nat.mul_zero, Nat.add_zero] using b.trans (Nat.mul_le_mul_left c count)

/-- The sampler reads stay in kappa's complete log, including cached reads.
This identity forbids charging only adversary/S/verifier reads as its budget. -/
theorem originWork_total (H : Bytes → State) (P : Trace Tape O) :
    (eval H (erase P)).1.length =
      originWork .adversary H P + originWork .sampler H P +
        originWork .simulator H P + originWork .verifier H P := by
  induction P with
  | done o => rfl
  | ask origin a k ih =>
      have step := ih (H a)
      simp only [erase, eval, List.length_cons, originWork, mark, AspisRR.MarkedMass.work] at *
      cases origin <;> simp only [choose, reduceCtorEq, decide_true, decide_false,
        ite_true, ite_false, Nat.zero_add] <;> omega
  | visit x h r next ih => exact ih

#print axioms originWork_total
/-- Oracle-free samplers have no starts even when all later verifier reads
are allowed to complete a start. -/
theorem sampler_free_no_start
    (sample : Nat → Seed → Program Bytes State Public)
    (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    ¬ OriginHit .sampler dec bad H (game sample code nc pc adv j xs hs q h) t after := by
  induction adv generalizing j xs hs q h t after with
  | output f => exact not_false
  | hash a k ih =>
      simp only [game, OriginHit, mark, erase, eval, List.cons_append,
        AspisRR.MarkedMass.Hit, choose, reduceCtorEq, decide_false, Bool.false_eq_true,
        false_and, false_or]
      exact ih (H a) _ _ _ _ _ _ _
  | prove x w k ih =>
      by_cases rel : LiteralProtocol.relation x w
      · simp only [game, if_pos rel, invoke]
        rw [originHit_other_lift_seq .sampler .simulator (by decide)]
        exact ih _ _ _ _ _ _ _ _
      · simp only [game, if_neg rel]
        exact ih _ _ _ _ _ _ _ _
  | prove_h i k ih =>
      simp only [game]
      rw [originHit_seq, originHit_lift]
      simp only [true_and, erase_lift, track_eval, free i (nc j) H,
        PrefixHit, advance, List.foldl_nil, false_or, invoke]
      rw [originHit_other_lift_seq .sampler .simulator (by decide)]
      exact ih _ _ _ _ _ _ _ _

theorem sampler_free_final_absent
    (sample : Nat → Seed → Program Bytes State Public) (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ¬ FinalOriginHit .sampler whole (snapshot H P) := by
  dsimp only
  have attached := final_sampler_game sample code nc pc adv D d whole H
  dsimp only at attached
  rw [attached]
  exact sampler_free_no_start sample free code nc pc adv H _ _ _ _ _ _ _ _ _

theorem sampler_free_mass
    (sample : Nat → Seed → Program Bytes State Public) (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) = 0 := by
  intro P
  have eq : lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) =
      lazyMean (observe P) emptyTable (fun _ => 0) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    rw [eval_observe]
    have absent : ¬ FinalOriginHit .sampler whole (snapshot H P) :=
      sampler_free_final_absent sample free code nc pc adv D d whole H
    simp only [indicator, if_neg absent]
  simpa only [lazyMean_const] using eq

#check @sampler_free_final_absent
#print axioms sampler_free_no_start
#print axioms sampler_free_final_absent
#check @sampler_free_mass
#print axioms sampler_free_mass
#print axioms originWork_done
#print axioms originWork_visit
#check @SamplerOracleFree
#check @SamplerQueryCap
#print axioms sampler_free_iff_cap_zero
#print axioms sampler_free_toy
#print axioms sampler_query_violates
#print axioms sampler_one_query_cap
#print axioms sampler_public_log
#print axioms sampler_public_free
#print axioms originWork_seq
#print axioms originWork_lift
#check @sampler_work_game
#print axioms sampler_work_game
#check @sampler_cap_mass
#print axioms sampler_cap_mass
end AspisRR.VisitTrace
end
