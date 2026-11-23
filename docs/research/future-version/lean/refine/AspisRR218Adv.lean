import AspisRR218Paid
import AspisRR217Ks

/-! Round 218, item 1: the restricted prefix-hit event and its weighted first-read bound.

`prefixHit` (round 33) is the union, over every decoded first read of the prover trace followed by
the verifier trace, of the event that the chain started there reaches the classifier.  Here the
same trace is read as a MARKED tree: a read of the prover is marked PAID iff its origin is the
adversary (`isAdv`), every read of the verifier rows is marked PAID, and the reads whose origin is
an honest call (its sampler segment or its simulator segment) are marked UNPAID.  The restricted
event `prefixHitAdv` is the library's first-hit event `Hit` gated by the paid marks; its partner
`prefixHitHon` is the same event for the complementary marks.

* `chargedM D Pm`: the marked tree of the charged run (prover `Pm`, then the verifier rows),
  with `erase (chargedM D Pm)` having exactly the trace of `ChargePrefix.charged D (erase Pm)`
  (`chargedM_trace`).
* `prefixHit_partition`: the round-33 event is exactly `prefixHitAdv` or `prefixHitHon`, pathwise.
* `prodNM tape C`: the `N`-call prover of round KS-1 with its origin marks; `erase_prodNM`.
* `pwL_blocks`, `prodNM_pathW`: the paid weight of the `N`-call prover trace is at most
  `advCount * capMax <= Q_H * capMax`; no honest call is charged, and no decoder-start count of an
  honest call enters.
* `prefixHitAdv_mass_prodN`: the mass of `prefixHitAdv` is at most `Q_H * capMax + verifierCharge40`.

Nothing here constrains what the adversary submits or queries; `AdvReads` is the read-count
premise of round 203. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round218
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.Round190 AspisRR.Round196 AspisRR.Round203
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open DecodedFirstReadUnionBound
open AspisRR.Round216 AspisRR.Round217
attribute [local instance] Classical.propDecidable

/-- The paid origins: the adversary's own reads. -/
def isAdv (o : VisitTrace.Origin) : Bool := decide (o = VisitTrace.Origin.adversary)

/-! ### Marks along a trace tree -/

theorem pathW_mark {X M C Y Tape O : Type} (dec : Dec X M C Bytes State Y)
    (wt : Bytes → Table Bytes State → ℚ) (H : Bytes → State) (choose : VisitTrace.Origin → Bool) :
    ∀ (P : VisitTrace.Trace Tape O) (t : Table Bytes State),
      pathW dec wt H (VisitTrace.mark choose P) t =
        pwL dec wt t (VisitTrace.run H P).1 ((VisitTrace.run H P).2.2.1.map choose) := by
  intro P
  induction P with
  | done o => intro t; simp [VisitTrace.mark, pathW, VisitTrace.run, pwL]
  | ask origin a next ih =>
    intro t
    simp only [VisitTrace.mark, pathW, VisitTrace.run, List.map_cons, pwL]
    rw [ih (H a) (put t a (H a))]
  | visit x h r next ih =>
    intro t
    simp only [VisitTrace.mark, VisitTrace.run]
    exact ih t


/-! ### The paid weight of the blocks of an `N`-call run -/

theorem pwL_blocks (bs : List Blk) : ∀ t : Table Bytes State,
    pwL AspisRows40.FinalStarts.decFinal charge40 t (bs.flatMap Blk.log)
      ((bs.flatMap Blk.orig).map isAdv) ≤ (advCount bs : ℚ) * capMax := by
  induction bs with
  | nil => intro t; simp [pwL, advCount]
  | cons b bs ih =>
    intro t
    have hlen : b.log.length = (b.orig.map isAdv).length := by
      rw [List.length_map, orig_length_blk]
    simp only [List.flatMap_cons, List.map_append]
    rw [pwL_append _ _ t _ _ _ _ hlen]
    cases b with
    | adv L =>
      have hm : (Blk.adv L).orig.map isAdv = List.replicate L.length true := by
        simp [Blk.orig, List.map_replicate, isAdv]
      rw [hm]
      have hL : (Blk.adv L).log.length = L.length := rfl
      have e : pwL AspisRows40.FinalStarts.decFinal charge40 t (Blk.adv L).log
          (List.replicate L.length true) =
          decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t L := by
        have := pwL_true AspisRows40.FinalStarts.decFinal charge40 t L
        simpa [Blk.log] using this
      rw [e]
      have hq := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal t L
      have hw : decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 t L ≤
          (L.length : ℚ) * capMax :=
        (weight_le_count t L).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) capMax_nonneg)
      have ih' := ih (applyTrace t (Blk.adv L).log)
      rw [advCount_adv]
      push_cast
      linarith
    | call S CL v =>
      have hz : pwL AspisRows40.FinalStarts.decFinal charge40 t (Blk.call S CL v).log
          ((Blk.call S CL v).orig.map isAdv) = 0 := by
        apply pwL_false
        intro p hp
        simp only [Blk.orig, List.map_append, List.map_replicate, List.mem_append,
          List.mem_replicate, isAdv] at hp
        rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simpa using hp
      rw [hz, zero_add, advCount_call]
      exact ih _

/-! ### The marked `N`-call prover -/

/-- The prover of the knowledge-soundness endpoint for an `N`-call campaign, with the origin marks
of the game: only the adversary's own reads are paid. -/
def prodNM {n : Nat} (tape : Nat → State) (C : CampN n) : MarkedMass.Marked Bytes State Input :=
  mbind (VisitTrace.mark isAdv (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)) fun o => .done o.forgery

theorem erase_prodNM {n : Nat} (tape : Nat → State) (C : CampN n) :
    MarkedMass.erase (prodNM tape C) = RoundKS1.prodN tape C := by
  unfold prodNM RoundKS1.prodN
  rw [erase_mbind, VisitTrace.erase_mark]
  rfl

/-- The paid weight of the marked `N`-call prover is at most `Q_H * capMax`. -/
theorem prodNM_pathW {n : Nat} (tape : Nat → State) (C : CampN n) (H : Bytes → State)
    (Q_H : Nat) (adv : AdvReads tape C H Q_H) :
    pathW AspisRows40.FinalStarts.decFinal charge40 H (prodNM tape C) emptyTable ≤
      (Q_H : ℚ) * capMax := by
  obtain ⟨l, o, _, cnt, g⟩ := canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  unfold AdvReads at adv
  unfold GR at l o
  rw [o] at adv
  unfold prodNM
  rw [pathW_mbind, pathW_mark]
  have z : pathW AspisRows40.FinalStarts.decFinal charge40 H
      ((fun o : Outcome => (MarkedMass.Marked.done o.forgery : MarkedMass.Marked Bytes State Input))
        (eval H (MarkedMass.erase (VisitTrace.mark isAdv (VisitTrace.game (sampleN tape)
          (callCodeN tape) Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0
          Round168.Fixed.initial)))).2)
      (applyTrace emptyTable (eval H (MarkedMass.erase (VisitTrace.mark isAdv (VisitTrace.game
        (sampleN tape) (callCodeN tape) Round155.tape Round155.tape (C.toAdv 0) 0 [] [] 0
        Round168.Fixed.initial)))).1) = 0 := rfl
  rw [z, add_zero, l, o]
  generalize canonBlocks tape H 0 C Round168.Fixed.initial = bs at adv cnt g
  have h1 := pwL_blocks bs emptyTable
  have e2 : advCount bs ≤ Q_H := adv
  have e3 : (advCount bs : ℚ) * capMax ≤ (Q_H : ℚ) * capMax :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast e2) capMax_nonneg
  linarith


/-! ### The charged run as a marked tree -/

/-- The charged run: the prover `Pm`, then the verifier rows read from the canonical form of the
prover's output.  Every read of the verifier rows is paid. -/
def chargedM (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input) :
    MarkedMass.Marked Bytes State Bool :=
  mbind Pm fun i => liftM true (AspisR33.Starts.verifier D (canonInput i).stored
    (fun _ _ => true) (canonInput i).statement (canonInput i).proof)

theorem chargedM_trace (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (H : Bytes → State) :
    (eval H (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm))).1 =
      (eval H (MarkedMass.erase (chargedM D Pm))).1 := by
  simp only [AspisR33.ChargePrefix.charged_eval, AspisR33.ChargePrefix.base_trace, canon_eval,
    chargedM, eval_erase_mbind, erase_liftM]

/-- The restricted event: the first-hit event of the classifier, gated by the paid marks. -/
def prefixHitAdv (decodePair : AspisAcceptance.Codec) (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (tr : List (Bytes × State)) : Prop :=
  MarkedMass.Hit AspisRows40.FinalStarts.decFinal (classifier40 decodePair)
    (chargedM D Pm) emptyTable tr

/-- The complementary event: starts whose mark is unpaid, that is whose origin is an honest call. -/
def prefixHitHon (decodePair : AspisAcceptance.Codec) (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (tr : List (Bytes × State)) : Prop :=
  MarkedMass.Hit AspisRows40.FinalStarts.decFinal (classifier40 decodePair)
    (MarkedMass.flip (chargedM D Pm)) emptyTable tr

/-- The round-33 charged-prefix event is exactly the restricted event or its honest-origin partner. -/
theorem prefixHit_partition (decodePair : AspisAcceptance.Codec) (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (H : Bytes → State) :
    hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 decodePair) emptyTable
        (eval H (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm))).1 ↔
      prefixHitAdv decodePair D Pm (eval H (AspisR33.ChargePrefix.charged D
        (MarkedMass.erase Pm))).1 ∨
      prefixHitHon decodePair D Pm (eval H (AspisR33.ChargePrefix.charged D
        (MarkedMass.erase Pm))).1 := by
  rw [chargedM_trace]
  exact MarkedMass.hit_partition AspisRows40.FinalStarts.decFinal (classifier40 decodePair)
    (chargedM D Pm) emptyTable H

/-- The weighted bound of the restricted event, from the structural budget. -/
theorem prefixHitAdv_mass (decodePair : AspisAcceptance.Codec) (D : LiteralByteProtocol.Decoder)
    (Pm : MarkedMass.Marked Bytes State Input) (W : ℚ)
    (budget : WBudget AspisRows40.FinalStarts.decFinal charge40 (chargedM D Pm) emptyTable W) :
    lazyMean (AspisR33.ChargePrefix.charged D (MarkedMass.erase Pm)) emptyTable
      (fun run => indicator (prefixHitAdv decodePair D Pm run.1)) ≤ W := by
  have h := weighted_paid_hit_mass AspisRows40.FinalStarts.decFinal (classifier40 decodePair)
    charge40 (decFinal_le_charge40 decodePair) (chargedM D Pm) emptyTable W budget
  refine le_trans (le_of_eq ?_) h
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [prefixHitAdv]
  rw [chargedM_trace]

/-- The pathwise weight of the charged run: the prover's paid weight plus the verifier rows. -/
theorem chargedM_pathW (D : LiteralByteProtocol.Decoder) (Pm : MarkedMass.Marked Bytes State Input)
    (A : ℚ) (H : Bytes → State)
    (h : pathW AspisRows40.FinalStarts.decFinal charge40 H Pm emptyTable ≤ A) :
    pathW AspisRows40.FinalStarts.decFinal charge40 H (chargedM D Pm) emptyTable ≤
      A + verifierCharge40 := by
  unfold chargedM
  rw [pathW_mbind, pathW_liftM_true]
  have hv := AspisR33.RowStarts40.verifier_weight40 D
    (canonInput (eval H (MarkedMass.erase Pm)).2).stored (fun _ _ => true) H
    (canonInput (eval H (MarkedMass.erase Pm)).2).statement
    (canonInput (eval H (MarkedMass.erase Pm)).2).proof
    (applyTrace emptyTable (eval H (MarkedMass.erase Pm)).1)
  linarith

/-- The restricted event for the `N`-call prover: its mass is at most `Q_H * capMax` plus the
verifier rows' charge.  No honest call is charged, and the shift-coincidence event does not
enter. -/
theorem prefixHitAdv_mass_prodN {n : Nat} (tape : Nat → State) (C : CampN n)
    (decodePair : AspisAcceptance.Codec) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (AspisR33.ChargePrefix.charged D (RoundKS1.prodN tape C)) emptyTable
      (fun run => indicator (prefixHitAdv decodePair D (prodNM tape C) run.1)) ≤
      (Q_H : ℚ) * capMax + verifierCharge40 := by
  rw [← erase_prodNM]
  refine prefixHitAdv_mass decodePair D _ _ ?_
  refine wbudget_of_pathW _ _ _ _ _ ?_
  intro H
  have hc : complete emptyTable H = H := rfl
  rw [hc]
  exact chargedM_pathW D _ _ H (prodNM_pathW tape C H Q_H (adv H))

#print axioms pathW_mark
#print axioms pwL_blocks
#print axioms erase_prodNM
#print axioms prodNM_pathW
#print axioms chargedM_trace
#print axioms prefixHit_partition
#print axioms prefixHitAdv_mass
#print axioms chargedM_pathW
#print axioms prefixHitAdv_mass_prodN
end AspisRR.Round218
end
