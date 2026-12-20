import F2MorningProspectiveSalt

/-! Sampling a prospective tape in advance preserves the first-stop
law, including the entropy-error stop and exhaustion. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open scoped BigOperators
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.T1AssemblyPivot (indicator)
open AspisE2E.WitnessHardnessN1 (Key p8 KeyUniformIndep)
open AspisE2E.F2Keyed
open AspisE2E.F2WitnessIdeal (mass_true)
open AspisRR.RealHidden (mass_zero)

def terminalPrefixLaw {R : Type} (L : Law (Option R)) (empty : R) : Nat → Law R
  | 0 => point empty
  | n + 1 => bind L (fun
      | none => terminalPrefixLaw L empty n
      | some r => point r)

def readTerminal {R : Type} (empty : R) : List (Option R) → R
  | [] => empty
  | none :: tail => readTerminal empty tail
  | some r :: _ => r

theorem terminalPrefix_prospective_expectation {S R : Type}
    (candidates : Law S) (proposal : S → Option R) (empty : R) (n : Nat) (test : R → ℚ) :
    expectation (tapeLaw candidates n)
        (fun tape => test (readTerminal empty (List.ofFn fun i => proposal (tape i)))) =
      expectation (terminalPrefixLaw (push candidates proposal) empty n) test := by
  induction n with
  | zero => simp [tapeLaw, terminalPrefixLaw, expectation_point, readTerminal]
  | succ n ih =>
    simp only [tapeLaw, terminalPrefixLaw, expectation_bind, expectation_push]
    apply congrArg (expectation candidates)
    funext h
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    cases hp : proposal h
    · simpa only [hp, readTerminal] using ih
    · simp only [readTerminal, expectation_const, expectation_point]

def terminalEvent {R : Type} (E : R → Prop) : Option R → Prop
  | none => False
  | some r => E r

private theorem terminalPrefix_mass_step {R : Type} (L : Law (Option R))
    (empty : R) (n : Nat) (E : R → Prop) :
    (terminalPrefixLaw L empty (n + 1)).mass E =
      L.mass (terminalEvent E) +
        L.mass (fun t => t = none) * (terminalPrefixLaw L empty n).mass E := by
  let t := fun r => indicator (E r)
  let suffix := expectation (terminalPrefixLaw L empty n) t
  simp only [mass_expectation, terminalPrefixLaw, expectation_bind]
  have h (p : Option R) :
      expectation (match p with
        | none => terminalPrefixLaw L empty n
        | some r => point r) t =
      indicator (terminalEvent E p) + suffix * indicator (p = none) := by
    cases p with
    | none => simp [terminalEvent, indicator, suffix]
    | some r => by_cases hr : E r <;> simp [terminalEvent, indicator, t, expectation_point, hr]
  change expectation L (fun p => expectation (match p with
    | none => terminalPrefixLaw L empty n
    | some r => point r) t) = _
  rw [show (fun p => expectation (match p with
      | none => terminalPrefixLaw L empty n
      | some r => point r) t) =
      (fun p => indicator (terminalEvent E p) + suffix * indicator (p = none)) from funext h,
      expectation_add, expectation_smul]
  exact congrArg (_ + ·) (mul_comm _ _)

/-- Deliberately includes a final term for exhausting the observation
prefix. The underlying source does not truncate its retry loop. -/
theorem terminalPrefix_mass {R : Type} (L : Law (Option R))
    (empty : R) (n : Nat) (E : R → Prop) :
    let reject := L.mass (fun t => t = none)
    (terminalPrefixLaw L empty n).mass E =
      L.mass (terminalEvent E) * (∑ j ∈ Finset.range n, reject ^ j) +
        reject ^ n * indicator (E empty) := by
  intro reject
  induction n with
  | zero => simp [terminalPrefixLaw, mass_expectation, expectation_point]
  | succ n ih =>
    rw [terminalPrefix_mass_step, ih, Finset.sum_range_succ']
    change _ + reject * _ = _
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    ring

def saltTerminalProposal (commit : Key → Key) : Option Key → Option SaltSelection
  | none => some .entropyError
  | some s => if (commit s) 7 = 0 then none else some (.selected s (commit s))

theorem firstSaltCandidate_terminal (commit : Key → Key) (proposals : List (Option Key)) :
    (firstSaltCandidate commit proposals).1 =
      readTerminal .exhausted (proposals.map (saltTerminalProposal commit)) := by
  induction proposals with
  | nil => rfl
  | cons p tail ih =>
    cases p with
    | none => rfl
    | some s =>
      simp only [firstSaltCandidate, List.map_cons, saltTerminalProposal]
      split <;> simp_all [readTerminal]

/-- The exact observed salt-selection law on a prospective tape, with
entropy failure and exhausted prefixes still part of the outcome. -/
theorem prospectiveSalt_output_mass (candidates : Law (Option Key))
    (commit : Key → Key) (n : Nat) (E : SaltSelection → Prop) :
    let L := push candidates (saltTerminalProposal commit)
    let reject := L.mass (fun r => r = none)
    (tapeLaw candidates n).mass
        (fun tape => E ((firstSaltCandidate commit (List.ofFn tape)).1)) =
      L.mass (terminalEvent E) * (∑ j ∈ Finset.range n, reject ^ j) +
        reject ^ n * indicator (E .exhausted) := by
  intro L reject
  simp_rw [firstSaltCandidate_terminal, List.map_ofFn, Function.comp_def]
  rw [← terminalPrefix_mass L .exhausted n E, mass_expectation, mass_expectation]
  exact terminalPrefix_prospective_expectation candidates (saltTerminalProposal commit)
    .exhausted n (fun r => indicator (E r))

/-- Independent proposals can be included before selection in each
finite tape. The input here is the entire raw proposal prefix. -/
theorem prospective_rawSaltTape_keyUniform (keys : Law Key) (candidates : Law (Option Key))
    (n : Nat) (hKey : ∀ k, keys.mass (fun j => j = k) = 1 / p8) :
    let tape := tapeLaw candidates n
    KeyUniformIndep (Law.sigmaD keys (fun _ : Key => tape)) Sigma.fst Sigma.snd := by
  intro tape
  have hUnit : KeyUniformIndep keys id (fun _ => ()) := by
    intro k E
    by_cases he : E ()
    · simpa only [id_eq, he, and_true, mass_true] using hKey k
    · have hl := mass_zero keys (fun j => id j = k ∧ E ()) (fun _ h => he h.2)
      have hr := mass_zero keys (fun _ => E ()) (fun _ h => he h)
      rw [hl, hr, zero_div]
  have hJoint := (sigmaD_commonProjection_unif_iff keys (fun _ : Key => tape) tape
    (fun _ => id) (fun _ _ => rfl) id (fun _ => ())).mpr hUnit
  intro k E
  exact hJoint k (fun p => E p.2)

#print axioms terminalPrefix_prospective_expectation
#print axioms terminalPrefix_mass
#print axioms prospectiveSalt_output_mass
#print axioms prospective_rawSaltTape_keyUniform
end AspisE2E.F2Morning
