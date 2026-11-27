import AspisRRBoundShapes
import AspisRRWitnessFree

/-! Public honest-win transport and extraction ONLY at the ideal endpoint.
No simulator construction, Rust KS instantiation or WH estimate is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.HonestIdeal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.LazyContext
open AspisR1 OraclePortStoredExperimentC4

/-- The public fields needed by Win_h. No digest log, witness, extractor coins,
private call metadata or attempt count occurs here. -/
abbrev PublicRecord := Input × List Public × List Public × Bool

def publicRecord (r : Run) : PublicRecord :=
  (r.2.1.forgery,r.2.1.queried,r.2.1.honest,r.2.2)

def publicWin (p : PublicRecord) : Prop :=
  p.2.2.2 = true ∧ p.1.statement ∉ p.2.1 ∧
    ∃ x ∈ p.2.2.1, SharesNullifier p.1.statement x

theorem win_is_public (r : Run) : Win_h r ↔ publicWin (publicRecord r) := Iff.rfl

/-- Erasure may change every internal entry. Public event invariance does not
claim extractor-view equality, including at predictable public-prefix inputs. -/
theorem win_public_transport (r s : Run) (h : publicRecord r = publicRecord s) :
    Win_h r ↔ Win_h s := by
  rw [win_is_public, win_is_public, h]

abbrev Coins := GSConcreteByteDecoderBank.RawCoins

def KSFailure (r : Run) (c : Coins) : Prop :=
  r.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract (extractorView r) c = none

/-- Producing a nullifier key means producing a preimage pair (sk,salt) for
an honest public nullifier. It does NOT assert equality to the sampled secret:
that would need a separate binding/uniqueness argument. -/
def NullifierKey (x : Public) (w : Witness) : Prop :=
  ∃ p, SemanticPublicWire.parsePublic x.pubBytes = some p ∧
    p.nullifier = R0P.nullifierHash w.sk w.salt

/-- The reduction runs the existing extractor on this algorithm's OWN complete
log and returns its (sk,salt). A alone and S have no honest witness input in the
WH experiment; `allSim_witness_free` supplies exact Program equality under ValidSample. -/
def WHSuccess (r : Run) (c : Coins) : Prop :=
  Win_h r ∧ ∃ w, RawRecordedPublicSpendExtractorBin.extract (extractorView r) c = some w ∧
    ∃ x ∈ r.2.1.honest, NullifierKey x w

theorem shared_nullifier_key (x y : Public) (w : Witness)
    (valid : LiteralProtocol.relation x w) (shared : SharesNullifier x y) :
    NullifierKey y w := by
  rcases valid with ⟨p,hp,hw⟩
  rcases shared with ⟨px,py,hpx,hpy,he⟩
  have same : p = px := Option.some.inj (hp.symm.trans hpx)
  subst px
  exact ⟨py,hpy,he.symm.trans hw.2.1.nullifier⟩

/-- A public win either charges accepted extraction failure or the WH game.
Extraction appears in these IDEAL reduction events, never inside Win_h. -/
theorem ideal_win_split (r : Run) (c : Coins) (win : Win_h r) :
    KSFailure r c ∨ WHSuccess r c := by
  cases hx : RawRecordedPublicSpendExtractorBin.extract (extractorView r) c with
  | none => exact Or.inl ⟨win.1,hx⟩
  | some w =>
    rcases win.2.2 with ⟨x,hxmem,shared⟩
    exact Or.inr ⟨win,w,hx,x,hxmem,shared_nullifier_key _ _ w
      (RawRecordedPublicSpendExtractorBin.returned_relation _ _ _ hx) shared⟩

def indicator {A : Type} (E : A → Prop) (a : A) : ℚ := by
  classical
  exact if E a then 1 else 0

def coinScore (E : Run → Coins → Prop) (r : Run) : ℚ :=
  mean (fun c => indicator (E r) c)

/-- Elementary finite expectation linearity, without any large evaluation. -/
theorem mean_add {A : Type} [Fintype A] (f g : A → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem split_score (r : Run) :
    Operational.honestTest r ≤ coinScore KSFailure r + coinScore WHSuccess r := by
  classical
  have h : ∀ c : Coins, Operational.honestTest r ≤
      indicator (KSFailure r) c + indicator (WHSuccess r) c := by
    intro c
    by_cases hw : Win_h r
    · have hs := ideal_win_split r c hw
      by_cases hk : KSFailure r c <;> by_cases hh : WHSuccess r c <;>
        simp_all [Operational.honestTest,indicator]
    · unfold Operational.honestTest indicator
      rw [if_neg hw]
      split <;> split <;> norm_num
  have hm := mean_mono h
  simpa only [mean_const,mean_add,coinScore] using hm

/-- Monotonicity plus addition for one shared lazy table. Duplicate, rejected,
S, A, and verifier queries are all retained by the interpreter. -/
theorem lazy_le_add {O : Type} (P : Program Bytes State O) (t : Table Bytes State)
    (f g h : View Bytes State O → ℚ) (bound : ∀ r, f r ≤ g r + h r) :
    lazyMean P t f ≤ lazyMean P t g + lazyMean P t h := by
  induction P generalizing t f g h with
  | done o => exact bound ([],o)
  | ask a next ih =>
    simp only [lazyMean]
    cases ht : t a with
    | some v =>
      simp only [ht]
      exact ih v _ _ _ _ (fun r => bound ((a,v)::r.1,r.2))
    | none =>
      simp only [ht]
      rw [← mean_add]
      exact mean_mono (fun v => ih v _ _ _ _ (fun r => bound ((a,v)::r.1,r.2)))

/-- εKS is the named rust_failure_bound_oca_six endpoint (with its transport,
query budget and contracts still to be instantiated). εWH is the named costed
hardness of computing an honest nullifier preimage from public data, simulated
proofs and adversary-known owner keys. These two estimates remain premises;
there is no premise directly bounding honestMass. -/
theorem ideal_honest_bound {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (P : Tape → Program Bytes State (Outcome × Bool)) (εKS εWH : ℚ)
    (ks : mean (fun t => lazyMean (P t) (fun _ => none) (coinScore KSFailure)) ≤ εKS)
    (wh : mean (fun t => lazyMean (P t) (fun _ => none) (coinScore WHSuccess)) ≤ εWH) :
    mean (fun t => honestMass (P t)) ≤ εKS + εWH := by
  have h := mean_mono (fun t => lazy_le_add (P t) (fun _ => none)
    Operational.honestTest (coinScore KSFailure) (coinScore WHSuccess) split_score)
  rw [mean_add] at h
  exact h.trans (add_le_add ks wh)

#check @win_is_public
#print axioms win_is_public
#check @win_public_transport
#print axioms win_public_transport
#check @shared_nullifier_key
#print axioms shared_nullifier_key
#check @ideal_win_split
#print axioms ideal_win_split
#check @mean_add
#print axioms mean_add
#check @split_score
#print axioms split_score
#check @lazy_le_add
#print axioms lazy_le_add
#check @ideal_honest_bound
#print axioms ideal_honest_bound
end AspisRR.HonestIdeal
end
