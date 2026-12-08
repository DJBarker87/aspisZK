import AspisRRIdxGameModel

/-! Step (4): Quick check equivalence and counterexample between moving a check `dec`
into `publicCheck` vs conjoining it into `guard4`.

In `ManySpend.input` (= `PTOP.ComposeFinal52P.I52` = `instance23`), the table provider's
`publicCheck` is `pass23 pivot g base (canonicalRep22 base words tower) ext queryPoint foldPoint`
(proved in `input_publicCheck`).

In `postQuery21`, checks run in the order `traceGuard`, then `guard4`, then `publicCheck`,
and all three failures produce `.refused _`, which trigger identical retries in `callCode21`.
Consequently:
- `honestCallGuarded21_guard_publicCheck_eq`: replacing `(guard4, publicCheck)` by any
  `(g2, p2)` with `traceGuard c = true → (g1 c && p1 c) = (g2 c && p2 c)` yields the
  exact same chronological reads, `CallOutcome21` (including attempt index), and `Store`.
- `honestCallGuarded21_quick_eq`: `{ s with publicCheck := dec }` matches
  `{ s with guard4 := fun c => s.guard4 c && dec c }` (keeping `s.publicCheck`) whenever
  `∀ c, s.traceGuard c = true → s.guard4 c = true → dec c = true → s.publicCheck c = true`.
- `honestCallGuarded21_quick_and_eq`: `{ s with publicCheck := fun c => s.publicCheck c && dec c }`
  unconditionally matches `{ s with guard4 := fun c => s.guard4 c && dec c }`.
- `postQuery21_quick_counterexample`: without the implication `dec → s.publicCheck`,
  the statement is FALSE: when `traceGuard c = true`, `guard4 c = true`, `dec c = true`,
  and `s.publicCheck c = false`, `{ s with publicCheck := dec }` returns `.published p`
  whereas `{ s with guard4 := fun c => s.guard4 c && dec c }` returns `.refused .publicCheck`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRIdxGame

open Classical
open V1Close ManySpend
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
  AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- The `publicCheck` used by `ManySpend.input` (and hence `MultiTable.provider`) is
`pass23 pivot g base (canonicalRep22 base words tower) ext queryPoint foldPoint`. -/
theorem input_publicCheck
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : PTOP.LinkModel.TowerBasis base)
    (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (w : Witness F) (x : AspisRR.Public) (hist : AspisRR.History) :
    (ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x hist).publicCheck =
      pass23 pivot g base (canonicalRep22 base words tower) ext queryPoint foldPoint :=
  rfl

/-- Refusal-reason-agnostic equivalence of `AttemptOutcome21`: `callCode21` treats all
`.refused _` reasons identically (retry). -/
def SameAttemptOutcome : AttemptOutcome21 → AttemptOutcome21 → Prop
  | .refused _, .refused _ => True
  | .terminal w1, .terminal w2 => w1 = w2
  | .published p1, .published p2 => p1 = p2
  | _, _ => False

theorem sameAttemptOutcome_refl (o : AttemptOutcome21) : SameAttemptOutcome o o := by
  cases o <;> simp [SameAttemptOutcome]

theorem postQuery21_guard_publicCheck_eq {C D : Type} (s : CallInputs21 C D)
    (g1 p1 g2 p2 : PublicChallenges7 → Bool)
    (heq : ∀ c, s.traceGuard c = true → (g1 c && p1 c) = (g2 c && p2 c))
    (c : PublicChallenges7) (pub : PVSim.Causal.Publication) :
    SameAttemptOutcome
      (postQuery21 { s with guard4 := g1, publicCheck := p1 } c pub)
      (postQuery21 { s with guard4 := g2, publicCheck := p2 } c pub) := by
  unfold postQuery21
  dsimp only
  by_cases htg : s.traceGuard c = true
  · have h := heq c htg
    by_cases hg1 : g1 c = true <;> by_cases hp1 : p1 c = true <;>
      by_cases hg2 : g2 c = true <;> by_cases hp2 : p2 c = true <;>
      simp_all [SameAttemptOutcome]
  · simp [htg, SameAttemptOutcome]

theorem finishAttempt21_guard_publicCheck_eq {C D : Type} (s : CallInputs21 C D)
    (g1 p1 g2 p2 : PublicChallenges7 → Bool)
    (heq : ∀ c, s.traceGuard c = true → (g1 c && p1 c) = (g2 c && p2 c))
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) :
    let r1 := finishAttempt21 { s with guard4 := g1, publicCheck := p1 } d pad rs o
    let r2 := finishAttempt21 { s with guard4 := g2, publicCheck := p2 } d pad rs o
    r1.store = r2.store ∧ SameAttemptOutcome r1.outcome r2.outcome := by
  unfold finishAttempt21
  dsimp only [backbone21]
  refine ⟨rfl, ?_⟩
  generalize prefixRun7 d s.publicInput rs s.helper pad
    (fun r => s.encodeC2 (restrictReady21 r)) (fun r => s.maskSum (restrictReady21 r)) = p
  cases hp1 : p.1.outcome <;> try simp only [hp1]
  · exact sameAttemptOutcome_refl _
  · cases hp2 : p.2 <;> try simp only [hp2]
    · exact sameAttemptOutcome_refl _
    · rename_i run
      cases hrun : run.outcome <;> try simp only [hrun]
      · exact sameAttemptOutcome_refl _
      · rename_i sem
        cases hcut : o.priorResult.cut <;> try simp only [hcut]
        · exact sameAttemptOutcome_refl _
        · rename_i scCut
          cases scCut <;> exact sameAttemptOutcome_refl _
        · exact sameAttemptOutcome_refl _
        · cases hop : o.opening <;> try simp only [hop]
          · exact sameAttemptOutcome_refl _
          · rename_i op
            cases hopc : op.cut <;> try simp only [hopc]
            · exact sameAttemptOutcome_refl _
            · exact sameAttemptOutcome_refl _
            · exact sameAttemptOutcome_refl _
            · exact sameAttemptOutcome_refl _
            · cases hsc : o.priorResult.sumcheck <;> try simp only [hsc]
              · exact sameAttemptOutcome_refl _
              · rename_i sc
                cases hci : o.priorResult.circle <;> try simp only [hci]
                · exact sameAttemptOutcome_refl _
                · rename_i circ
                  cases hch : challenges7 sem sc circ op <;> try simp only [hch]
                  · exact sameAttemptOutcome_refl _
                  · rename_i c
                    exact postQuery21_guard_publicCheck_eq s g1 p1 g2 p2 heq c _

theorem attemptCode21_guard_publicCheck_eq {C D : Type} (s : CallInputs21 C D)
    (g1 p1 g2 p2 : PublicChallenges7 → Bool)
    (heq : ∀ c, s.traceGuard c = true → (g1 c && p1 c) = (g2 c && p2 c))
    (H : Bytes → State) (k : Nat) (store : NonceStore) :
    let r1 := eval H (attemptCode21 { s with guard4 := g1, publicCheck := p1 } k store)
    let r2 := eval H (attemptCode21 { s with guard4 := g2, publicCheck := p2 } k store)
    r1.1 = r2.1 ∧ r1.2.store = r2.2.store ∧ SameAttemptOutcome r1.2.outcome r2.2.outcome := by
  dsimp only [attemptCode21, backbone21, padding21]
  simp only [eval_bind, record_eval, eval, List.append_nil]
  refine ⟨rfl, ?_⟩
  exact finishAttempt21_guard_publicCheck_eq s g1 p1 g2 p2 heq _ _ _ _

theorem callCode21_guard_publicCheck_eq {C D : Type} (s : CallInputs21 C D)
    (g1 p1 g2 p2 : PublicChallenges7 → Bool)
    (heq : ∀ c, s.traceGuard c = true → (g1 c && p1 c) = (g2 c && p2 c))
    (H : Bytes → State) :
    ∀ (n k : Nat) (store : NonceStore),
      let z1 := eval H (callCode21 { s with guard4 := g1, publicCheck := p1 } n k store)
      let z2 := eval H (callCode21 { s with guard4 := g2, publicCheck := p2 } n k store)
      z1.1 = z2.1 ∧ z1.2.outcome = z2.2.outcome ∧ z1.2.store = z2.2.store
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, k, store => by
      dsimp only [callCode21]
      simp only [eval_bind, record_eval]
      have hatt := attemptCode21_guard_publicCheck_eq s g1 p1 g2 p2 heq H k store
      set r1 := eval H (attemptCode21 { s with guard4 := g1, publicCheck := p1 } k store)
      set r2 := eval H (attemptCode21 { s with guard4 := g2, publicCheck := p2 } k store)
      rcases hatt with ⟨hreads, hstore, hout⟩
      cases ho1 : r1.2.outcome <;> cases ho2 : r2.2.outcome <;>
        rw [ho1, ho2] at hout <;> simp only [SameAttemptOutcome] at hout
      · -- both refused: retry with identical store
        rw [hstore]
        have htail := callCode21_guard_publicCheck_eq s g1 p1 g2 p2 heq H n (k + 1) r2.2.store
        simp only [eval_bind, eval, prependAttempt21, List.append_nil]
        exact ⟨by rw [hreads, htail.1], htail.2.1, htail.2.2⟩
      · -- both terminal with equal reason
        subst hout
        simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, List.append_nil]
        exact ⟨hreads, trivial, hstore⟩
      · -- both published with equal publication
        subst hout
        simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, List.append_nil]
        exact ⟨hreads, trivial, hstore⟩

private theorem honestCallGuarded21_of_precheck_true {C D : Type} (s : CallInputs21 C D)
    (store : NonceStore) (h : publicPrecheck21 s = true) :
    honestCallGuarded21 s store = callCode21 s 8 0 store := by
  unfold honestCallGuarded21 honestCall21
  simp [h]

private theorem honestCallGuarded21_of_precheck_false {C D : Type} (s : CallInputs21 C D)
    (store : NonceStore) (h : publicPrecheck21 s = false) :
    honestCallGuarded21 s store = .done ⟨store, precheckFailure21 s, []⟩ := by
  unfold honestCallGuarded21
  simp [h]

/-- General equivalence: changing `(guard4, publicCheck)` while preserving
`guard4 c && publicCheck c` whenever `traceGuard c = true` preserves chronological reads,
`CallOutcome21` (including the attempt index), and final `Store`. -/
theorem honestCallGuarded21_guard_publicCheck_eq {C D : Type} (s : CallInputs21 C D)
    (g1 p1 g2 p2 : PublicChallenges7 → Bool)
    (heq : ∀ c, s.traceGuard c = true → (g1 c && p1 c) = (g2 c && p2 c))
    (H : Bytes → State) (store : NonceStore) :
    let z1 := eval H (honestCallGuarded21 { s with guard4 := g1, publicCheck := p1 } store)
    let z2 := eval H (honestCallGuarded21 { s with guard4 := g2, publicCheck := p2 } store)
    z1.1 = z2.1 ∧ z1.2.outcome = z2.2.outcome ∧ z1.2.store = z2.2.store := by
  dsimp only
  cases hpre : publicPrecheck21 s with
  | false =>
      have hp1 : publicPrecheck21 { s with guard4 := g1, publicCheck := p1 } = false := hpre
      have hp2 : publicPrecheck21 { s with guard4 := g2, publicCheck := p2 } = false := hpre
      rw [honestCallGuarded21_of_precheck_false _ store hp1,
          honestCallGuarded21_of_precheck_false _ store hp2]
      exact ⟨rfl, rfl, rfl⟩
  | true =>
      have hp1 : publicPrecheck21 { s with guard4 := g1, publicCheck := p1 } = true := hpre
      have hp2 : publicPrecheck21 { s with guard4 := g2, publicCheck := p2 } = true := hpre
      rw [honestCallGuarded21_of_precheck_true _ store hp1,
          honestCallGuarded21_of_precheck_true _ store hp2]
      exact callCode21_guard_publicCheck_eq s g1 p1 g2 p2 heq H 8 0 store

/-- Quick-check theorem (exact sufficient condition): replacing `publicCheck := dec`
produces the same reads, outcome (including attempt index), and store as conjoining `dec`
into `guard4` (keeping `s.publicCheck`), whenever `dec` implies `s.publicCheck` on
challenges passing `traceGuard` and `guard4`. -/
theorem honestCallGuarded21_quick_eq {C D : Type} (s : CallInputs21 C D)
    (dec : PublicChallenges7 → Bool)
    (himp : ∀ c, s.traceGuard c = true → s.guard4 c = true → dec c = true → s.publicCheck c = true)
    (H : Bytes → State) (pc : PC50) (store : NonceStore) :
    let z1 := eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)
    let z2 := eval H (honestCallGuarded21
      (withCoins50 { s with guard4 := fun c => s.guard4 c && dec c } pc) store)
    z1.1 = z2.1 ∧ z1.2.outcome = z2.2.outcome ∧ z1.2.store = z2.2.store := by
  have heq : ∀ c, (withCoins50 s pc).traceGuard c = true →
      ((withCoins50 s pc).guard4 c && dec c) =
        (((withCoins50 s pc).guard4 c && dec c) && (withCoins50 s pc).publicCheck c) := by
    intro c htg
    change s.traceGuard c = true at htg
    change (s.guard4 c && dec c) = ((s.guard4 c && dec c) && s.publicCheck c)
    cases hg : s.guard4 c <;> cases hd : dec c
    · rfl
    · rfl
    · rfl
    · simp [himp c htg hg hd]
  exact honestCallGuarded21_guard_publicCheck_eq (withCoins50 s pc)
    (withCoins50 s pc).guard4 dec
    (fun c => (withCoins50 s pc).guard4 c && dec c) (withCoins50 s pc).publicCheck
    heq H store

/-- Native-reply corollary of `honestCallGuarded21_quick_eq`. -/
theorem honestCallGuarded21_quick_nativeReply {C D : Type} (s : CallInputs21 C D)
    (dec : PublicChallenges7 → Bool)
    (himp : ∀ c, s.traceGuard c = true → s.guard4 c = true → dec c = true → s.publicCheck c = true)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public)
    (H : Bytes → State) (pc : PC50) (store : NonceStore) :
    let z1 := eval H (honestCallGuarded21 (withCoins50 { s with publicCheck := dec } pc) store)
    let z2 := eval H (honestCallGuarded21
      (withCoins50 { s with guard4 := fun c => s.guard4 c && dec c } pc) store)
    (ManySpend.AttProvider.nativeReply serialize x pc z1.2, z1.2.store) =
      (ManySpend.AttProvider.nativeReply serialize x pc z2.2, z2.2.store) := by
  have h := honestCallGuarded21_quick_eq s dec himp H pc store
  dsimp only [ManySpend.AttProvider.nativeReply]
  rw [h.2.1, h.2.2]

/-- Unconditional quick-check theorem when `publicCheck` conjoins `dec` with `s.publicCheck`:
`{ s with publicCheck := fun c => s.publicCheck c && dec c }` matches
`{ s with guard4 := fun c => s.guard4 c && dec c }` for every `s`, `dec`, `H`, `pc`, `store`. -/
theorem honestCallGuarded21_quick_and_eq {C D : Type} (s : CallInputs21 C D)
    (dec : PublicChallenges7 → Bool)
    (H : Bytes → State) (pc : PC50) (store : NonceStore) :
    let z1 := eval H (honestCallGuarded21
      (withCoins50 { s with publicCheck := fun c => s.publicCheck c && dec c } pc) store)
    let z2 := eval H (honestCallGuarded21
      (withCoins50 { s with guard4 := fun c => s.guard4 c && dec c } pc) store)
    z1.1 = z2.1 ∧ z1.2.outcome = z2.2.outcome ∧ z1.2.store = z2.2.store := by
  have heq : ∀ c, (withCoins50 s pc).traceGuard c = true →
      ((withCoins50 s pc).guard4 c && ((withCoins50 s pc).publicCheck c && dec c)) =
        (((withCoins50 s pc).guard4 c && dec c) && (withCoins50 s pc).publicCheck c) := by
    intro c _
    change (s.guard4 c && (s.publicCheck c && dec c)) = ((s.guard4 c && dec c) && s.publicCheck c)
    cases s.guard4 c <;> cases s.publicCheck c <;> cases dec c <;> rfl
  exact honestCallGuarded21_guard_publicCheck_eq (withCoins50 s pc)
    (withCoins50 s pc).guard4 (fun c => (withCoins50 s pc).publicCheck c && dec c)
    (fun c => (withCoins50 s pc).guard4 c && dec c) (withCoins50 s pc).publicCheck
    heq H store

/-- Counterexample showing that without `dec c = true → s.publicCheck c = true`, replacing
`publicCheck := dec` does NOT match conjoining `dec` into `guard4`: on any challenge `c`
where `traceGuard c = true`, `guard4 c = true`, `dec c = true`, and `s.publicCheck c = false`,
the first call publishes `.published pub` whereas the second returns `.refused .publicCheck`. -/
theorem postQuery21_quick_counterexample {C D : Type} (s : CallInputs21 C D)
    (dec : PublicChallenges7 → Bool) (c : PublicChallenges7) (pub : PVSim.Causal.Publication)
    (htg : s.traceGuard c = true) (hg4 : s.guard4 c = true)
    (hdec : dec c = true) (hpub : s.publicCheck c = false) :
    postQuery21 { s with publicCheck := dec } c pub = .published pub ∧
    postQuery21 { s with guard4 := fun c => s.guard4 c && dec c } c pub = .refused .publicCheck ∧
    postQuery21 { s with publicCheck := dec } c pub ≠
      postQuery21 { s with guard4 := fun c => s.guard4 c && dec c } c pub := by
  simp [postQuery21, htg, hg4, hdec, hpub]

#check @input_publicCheck
#check @honestCallGuarded21_guard_publicCheck_eq
#check @honestCallGuarded21_quick_eq
#check @honestCallGuarded21_quick_nativeReply
#check @honestCallGuarded21_quick_and_eq
#check @postQuery21_quick_counterexample
#print axioms input_publicCheck
#print axioms honestCallGuarded21_quick_eq
#print axioms honestCallGuarded21_quick_nativeReply
#print axioms honestCallGuarded21_quick_and_eq
#print axioms postQuery21_quick_counterexample

end AspisRRIdxGame
