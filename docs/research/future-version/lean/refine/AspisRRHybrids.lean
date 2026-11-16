import AspisRRGame

/-! Simulator interface and hybrid obligations, not a simulator construction.
In particular S1 is unproved for bottom and rejected-attempt table histories. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment
open AspisR1

/-- Finite rational subdistribution; normalization is checked by S1. -/
abbrev Law (O : Type) := List (O × ℚ)

def probability {O : Type} (μ : Law O) (E : O → Prop) : ℚ := by
  classical
  exact (μ.map (fun ow => if E ow.1 then ow.2 else 0)).sum

def IsLaw {O : Type} (μ : Law O) : Prop :=
  (∀ ow ∈ μ, 0 ≤ ow.2) ∧ (μ.map Prod.snd).sum = 1

/-- Internal record, never returned to the adversary. Includes rejected work. -/
structure CallRecord where
  reply : Reply
  table : Table Bytes State
  log : List (Bytes × State)
  programmed : List (Bytes × State)
  conflict : Bool

/-- Complete prior adaptive history. The reachable predicate is an explicit
parameter: its characterization must include earlier real AND simulated calls. -/
structure History where
  table : Table Bytes State
  log : List (Bytes × State)
  replies : List Reply

abbrev Simulator := Public → History → Law CallRecord
abbrev RealCall := Public → Witness → History → Law CallRecord

/-- S1: whole-output event domination on arbitrary reachable prior histories.
This includes bottom, table state, conflicts and every rejected-attempt entry.
No conditioning on success or on absence of conflicts. εSim charges all
non-pole discrepancies, including conflict/alias/salt-hit probabilities. -/
def S1 (S : Simulator) (real : RealCall) (reachable : History → Prop)
    (δ : ℚ) (εSim : Nat → ℚ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧ ∀ h, reachable h → ∀ x w,
    LiteralProtocol.relation x w →
      IsLaw (real x w h) ∧ IsLaw (S x h) ∧
      ∀ E : CallRecord → Prop,
        probability (real x w h) E ≤ poleFactor δ *
          (probability (S x h) E + εSim h.replies.length)

/-- S2: exact programmed-address list AND joint answer law are to be supplied
by the simulator lane, through spec x h. Not merely a bound on their number.
Cached answers cannot change; every programmed pair is in the extractor log.
A conflict is recorded and charged by S1 rather than assumed absent. -/
def S2 (S : Simulator) (spec : Public → History → Law (List (Bytes × State))) : Prop :=
  ∀ x h,
    (S x h).map (fun ow => (ow.1.programmed,ow.2)) = spec x h ∧
    ∀ ow ∈ S x h, 0 < ow.2 →
      (∀ a v, h.table a = some v → ow.1.table a = some v) ∧
      (∀ av ∈ ow.1.programmed, av ∈ ow.1.log ∧
        (h.table av.1 = none ∨ ow.1.conflict = true))

/-- S3: no challenge programming. A private finite tape and a causal digest
Program realize the full call law on the prior table. Thus fresh challenge
answers come from lazyMean's uniform sample and cached answers are reused.
The challenge entries retained in the internal log are exactly those reads;
no challenge answer may be overwritten in the returned table. The operational
realization is a named hypothesis, not a constructed simulator. -/
def S3 (S : Simulator) (isChallenge : Bytes → Prop) : Prop := by
  classical
  exact ∃ n : Nat, 0 < n ∧
    ∃ code : Fin n → Public → History → Program Bytes State CallRecord,
      (∀ x h E, probability (S x h) E =
        AspisV8R19.OracleResampling.mean (fun t : Fin n =>
          lazyMean (code t x h) h.table (fun r => if E r.2 then 1 else 0))) ∧
      (∀ t x h H,
        let r := eval (complete h.table H) (code t x h)
        (∀ av ∈ r.2.programmed, ¬ isChallenge av.1) ∧
        r.2.log.filter (fun av => decide (isChallenge av.1)) =
          r.1.filter (fun av => decide (isChallenge av.1)) ∧
        ∀ a, isChallenge a → r.2.table a =
          (r.1.foldl (fun tab av => put tab av.1 av.2) h.table) a)

/-- S4: per-call digest budget and exact observable projection, including
bottom. The projection deliberately contains neither private metadata nor
attempt count. Its equality to client publication is G-BROADCAST. -/
def S4 (S : Simulator) (c_S : Nat) (publication : CallRecord → Reply) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ow.1.log.length ≤ c_S ∧ publication ow.1 = ow.1.reply

/-- S5: valid-input scope, for every witness; the simulator receives only x.
Together with S1 this requires the SAME law S x h to work for every valid w.
The successful response has the requested statement; bottom remains allowed. -/
def S5 (S : Simulator) : Prop :=
  ∀ x w, LiteralProtocol.relation x w → ∀ h ow,
    ow ∈ S x h → 0 < ow.2 → ∀ out, ow.1.reply = some out → out.statement = x

/-- H_j replaces the first j prover calls with S; unused positions up to Q_P
are padded identically. Laws include full histories, not only public marginals.
H itself is a PARAMETER until the table-programming interpreter is built. -/
abbrev Hybrids (Q_P : Nat) := Fin (Q_P+1) → Law Run

def HybridStep (Q_P : Nat) (H : Hybrids Q_P) (E : Run → Prop)
    (δ : ℚ) (εSim : Nat → ℚ) : Prop :=
  ∀ j : Fin Q_P,
    probability (H ⟨j.val,by omega⟩) E ≤ poleFactor δ *
      (probability (H ⟨j.val+1,by omega⟩) E + εSim j.val)

/-- Exact remaining obligation: construct H_j by adaptive replacement of call
j using S on the SAME table, prove endpoints H_0=real and H_Q_P=all-simulated,
and lift conditional S1 through the adversary continuation. S2/S3's programmed
records must preserve that interpreter and the combined extractor log.
This is a named Prop, not an assumed theorem or an acceptance hypothesis. -/
def HybridRealization (Q_P : Nat) (H : Hybrids Q_P)
    (realGame simulatedGame : Law Run) (δ : ℚ) (εSim : Nat → ℚ) : Prop :=
  H ⟨0,by omega⟩ = realGame ∧ H ⟨Q_P,by omega⟩ = simulatedGame ∧
    ∀ E : Run → Prop, HybridStep Q_P H E δ εSim

/-- Open operational implication with S1-S5 as explicit named hypotheses.
H_j and its endpoints must first be constructed from the supplied S; no
connection between an arbitrary vector of laws and S is silently asserted. -/
def HybridObligation (S : Simulator) (real : RealCall)
    (reachable : History → Prop)
    (spec : Public → History → Law (List (Bytes × State)))
    (isChallenge : Bytes → Prop) (publication : CallRecord → Reply)
    (c_S Q_P : Nat) (H : Hybrids Q_P)
    (realGame simulatedGame : Law Run) (εSim : Nat → ℚ) (δ : ℚ) : Prop :=
  S1 S real reachable δ εSim → S2 S spec → S3 S isChallenge →
    S4 S c_S publication → S5 S →
      HybridRealization Q_P H realGame simulatedGame δ εSim

/-- Generic arithmetic composition of H_0 through H_Q_P, once the conditional
hybrid steps have been established. Does not prove HybridObligation. -/
theorem hybrid_composition (Q_P : Nat) (H : Hybrids Q_P) (E : Run → Prop)
    (δ : ℚ) (εSim : Nat → ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j)
    (steps : HybridStep Q_P H E δ εSim) :
    probability (H ⟨0,by omega⟩) E ≤ poleFactor δ ^ Q_P *
      (probability (H ⟨Q_P,by omega⟩) E + ∑ j ∈ Finset.range Q_P, εSim j) := by
  let p : Nat → ℚ := fun j => if hj : j ≤ Q_P then
    probability (H ⟨j,by omega⟩) E else 0
  have step : ∀ j < Q_P, p j ≤ poleFactor δ * (p (j+1) + εSim j) := by
    intro j hj
    simpa only [p, dif_pos (by omega : j ≤ Q_P),
      dif_pos (by omega : j+1 ≤ Q_P)] using steps ⟨j,hj⟩
  simpa only [p, dif_pos (Nat.zero_le Q_P), dif_pos (le_refl Q_P)] using
    pole_compose p εSim δ Q_P hδ0 hδ1 he step

#print axioms hybrid_composition
end AspisRR
end
