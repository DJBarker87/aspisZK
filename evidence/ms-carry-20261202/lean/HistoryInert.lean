import AspisPrivacyCertificate62n1

/-! MANY-PAYMENT PLAN ITEM 6: HistoryInert.

The statement's `history` field reaches the selected call program only through
`afterPrelude314m`, where it is stored in the returned record's `table` field
(`call3`/`toCall`). Every later stage passes that record through unread except
for its `privateRun` field, which does not depend on `history`.

The proof is a congruence on ABSTRACT programs: `SameAsks R p q` says the two
programs ask the same question at every node and end in R-related values. It
is preserved by `bind`, `record`, `record33`, `mark33`, `recordRoles62` and
`erase33`, and `SameAsks Eq` is program equality. No concrete program is
evaluated; `treeCode`, `semanticCode`, the sumcheck, circle and opening codes
and `prefixRun7` stay opaque throughout.

Results (for every call inputs `s`, history `h'` and store):
* `guarded33_inert`: the labelled guarded call program is literally unchanged;
* `honest_inert`: the unlabelled guarded call program is unchanged;
* `emit62_inert`, `extended62_inert`: the observation map and the extended
  call program used by `gameTree62` are unchanged;
* `ad57_inert`: the address carrier `AD57` is unchanged.
Model level only; no Rust source is concerned. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend2.HistoryInert
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.ComposeFactor33P

section Generic
variable {I A : Type}

/-- Same question at every node; R-related final values. -/
inductive SameAsks {α β : Type} (R : α → β → Prop) : Program I A α → Program I A β → Prop
  | done {a : α} {b : β} : R a b → SameAsks R (.done a) (.done b)
  | ask (i : I) {k : A → Program I A α} {k' : A → Program I A β} :
      (∀ v, SameAsks R (k v) (k' v)) → SameAsks R (.ask i k) (.ask i k')

theorem sameAsks_refl {α : Type} : ∀ p : Program I A α, SameAsks (fun a b => a = b) p p
  | .done _ => .done rfl
  | .ask i k => .ask i (fun v => sameAsks_refl (k v))

theorem sameAsks_eq {α : Type} {p q : Program I A α} (h : SameAsks (fun a b => a = b) p q) : p = q := by
  induction h with
  | done hr => exact congrArg Program.done hr
  | ask i _ ih => exact congrArg (Program.ask i) (funext ih)

theorem sameAsks_eval {α β : Type} {R : α → β → Prop} {p : Program I A α} {q : Program I A β}
    (h : SameAsks R p q) (H : I → A) :
    (eval H p).1 = (eval H q).1 ∧ R (eval H p).2 (eval H q).2 := by
  induction h with
  | done hr => exact ⟨rfl, hr⟩
  | ask i _ ih =>
    obtain ⟨h1, h2⟩ := ih (H i)
    exact ⟨by simp only [eval, h1], by simpa only [eval] using h2⟩

theorem sameAsks_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {p : Program I A α} {q : Program I A β} {k : α → Program I A γ} {k' : β → Program I A δ}
    (h : SameAsks R p q) (hk : ∀ a b, R a b → SameAsks S (k a) (k' b)) :
    SameAsks S (bind p k) (bind q k') := by
  induction h with
  | done hr => exact hk _ _ hr
  | ask i _ ih => exact .ask i (fun v => ih v)

end Generic

theorem sameAsks_record {α β : Type} {R : α → β → Prop} {p : Program Bytes State α}
    {q : Program Bytes State β} (h : SameAsks R p q) :
    SameAsks (fun x y => x.1 = y.1 ∧ R x.2 y.2) (PVSim.Causal.record p) (PVSim.Causal.record q) := by
  induction h with
  | done hr => exact .done ⟨rfl, hr⟩
  | ask i _ ih =>
    exact .ask i (fun v => sameAsks_bind (ih v) (fun x y hxy => .done ⟨by rw [hxy.1], hxy.2⟩))

theorem sameAsks_record33 {α β : Type} {R : α → β → Prop} {p : Code33 α} {q : Code33 β}
    (h : SameAsks R p q) :
    SameAsks (fun x y => x.1 = y.1 ∧ R x.2 y.2) (record33 p) (record33 q) := by
  induction h with
  | done hr => exact .done ⟨rfl, hr⟩
  | ask i _ ih =>
    exact .ask i (fun v => sameAsks_bind (ih v) (fun x y hxy => .done ⟨by rw [hxy.1], hxy.2⟩))

theorem sameAsks_roles62 {α β : Type} {R : α → β → Prop} {p : Code33 α} {q : Code33 β}
    (h : SameAsks R p q) :
    SameAsks (fun x y => x.1 = y.1 ∧ R x.2 y.2) (PTOP.AspisPrivacyCertificate62.recordRoles62 p)
      (PTOP.AspisPrivacyCertificate62.recordRoles62 q) := by
  induction h with
  | done hr => exact .done ⟨rfl, hr⟩
  | ask i _ ih =>
    exact .ask i (fun v => sameAsks_bind (ih v) (fun x y hxy => .done ⟨by rw [hxy.1], hxy.2⟩))

theorem sameAsks_mark33 {α β : Type} {R : α → β → Prop} {p : Program Bytes State α}
    {q : Program Bytes State β} (h : SameAsks R p q) (a : Nat) (b : Block33) :
    ∀ j, SameAsks R (mark33 a b p j) (mark33 a b q j) := by
  induction h with
  | done hr => intro j; exact .done hr
  | ask i _ ih => intro j; exact .ask _ (fun v => ih v (j+1))

/-! ### The call program passes the history-carrying record through unread -/

/-- Only the private run of the record is ever read downstream. -/
def PrivEq {T : Type} (c c' : JointCall T) : Prop := c.privateRun = c'.privateRun

def R4 (o o' : Result4) : Prop :=
  PrivEq o.priorCall o'.priorCall ∧ o.sumcheck = o'.sumcheck ∧ o.circle = o'.circle ∧ o.cut = o'.cut

def R6 (r r' : Result6) : Prop := R4 r.priorResult r'.priorResult ∧ r.opening = r'.opening

theorem after314 : ∀ d x (h h' : History) helper padding enc mask r,
    SameAsks PrivEq (afterPrelude314m d x h helper padding enc mask r)
      (afterPrelude314m d x h' helper padding enc mask r) := by
  intro d x h h' helper padding enc mask r
  unfold afterPrelude314m
  try dsimp only
  cases ho : r.2.outcome with
  | Rejected why => exact .done rfl
  | Accepted ready =>
    try dsimp only
    refine sameAsks_bind (sameAsks_refl _) ?_
    rintro t _ rfl
    refine sameAsks_bind (sameAsks_refl _) ?_
    rintro v _ rfl
    exact .done rfl

theorem suffix4 : ∀ {C : Type} (a : Arith4 C) columns s x p p', PrivEq p p' →
    SameAsks R4 (suffixCode4 a columns s x p) (suffixCode4 a columns s x p') := by
  intro C a columns s x p p' hp
  unfold suffixCode4
  refine sameAsks_bind (sameAsks_refl _) ?_
  rintro o _ rfl
  try dsimp only
  cases hc : o.cut with
  | some why => exact .done ⟨hp, rfl, rfl, rfl⟩
  | none =>
    try dsimp only
    refine sameAsks_bind (sameAsks_refl _) ?_
    rintro z _ rfl
    exact .done ⟨hp, rfl, rfl, rfl⟩

theorem after4 : ∀ {C : Type} (a : Arith4 C) d x helper padding enc mask rs c c', PrivEq c c' →
    SameAsks R4 (afterPrefix4 a d x helper padding enc mask (rs, c))
      (afterPrefix4 a d x helper padding enc mask (rs, c')) := by
  intro C a d x helper padding enc mask rs c c' hc
  unfold afterPrefix4
  try dsimp only
  cases hm : prefixMaterial4 d x rs helper padding enc mask with
  | none => exact .done ⟨hc, rfl, rfl, rfl⟩
  | some m => exact suffix4 a _ _ x c c' hc

theorem opening_eq : ∀ d x rs helper padding enc mask (o o' : Result4), R4 o o' →
    openingMaterial6 d x rs helper padding enc mask o = openingMaterial6 d x rs helper padding enc mask o' := by
  intro d x rs helper padding enc mask o o' h
  obtain ⟨-, hs, hc, hcut⟩ := h
  unfold openingMaterial6
  rw [hs, hc, hcut]

theorem after6 : ∀ {C : Type} (a : Arith5 C) d x helper padding enc mask rs (o o' : Result4), R4 o o' →
    SameAsks R6 (afterPrefix6 a d x helper padding enc mask (rs, o))
      (afterPrefix6 a d x helper padding enc mask (rs, o')) := by
  intro C a d x helper padding enc mask rs o o' h
  unfold afterPrefix6
  try dsimp only
  rw [opening_eq d x rs helper padding enc mask o o' h]
  cases hm : openingMaterial6 d x rs helper padding enc mask o' with
  | none => exact .done ⟨h, rfl⟩
  | some v =>
    obtain ⟨m, ctx, seed, st⟩ := v
    try dsimp only
    refine sameAsks_bind (sameAsks_refl _) ?_
    rintro z _ rfl
    exact .done ⟨h, rfl⟩

theorem after33 : ∀ {C D : Type} (k : Nat) d x (h h' : History) helper padding enc mask
    (a4 : Arith4 C) (a5 : Arith5 D) r,
    SameAsks R6 (afterPrelude33 k d x h helper padding enc mask a4 a5 r)
      (afterPrelude33 k d x h' helper padding enc mask a4 a5 r) := by
  intro C D k d x h h' helper padding enc mask a4 a5 r
  unfold afterPrelude33
  refine sameAsks_bind (sameAsks_record33
    (sameAsks_mark33 (after314 d x h h' helper padding enc mask r) k .prefixTranscript 0)) ?_
  rintro q3 q3' ⟨h1, hj⟩
  try dsimp only
  rw [h1]
  refine sameAsks_bind (sameAsks_record33
    (sameAsks_mark33 (after4 a4 d x helper padding enc mask _ _ _ hj) k .arithmetic 0)) ?_
  rintro q4 q4' ⟨h2, h4⟩
  try dsimp only
  rw [h2]
  exact sameAsks_mark33 (after6 a5 d x helper padding enc mask _ _ _ h4) k .opening 0

theorem assemble_eq (o o' : Result6) (h : R4 o.priorResult o'.priorResult) :
    ∀ op qs, assemble8 o op qs = assemble8 o' op qs := by
  intro op qs
  obtain ⟨hj, hs, hc, -⟩ := h
  unfold PrivEq at hj
  simp only [assemble8, Result4.rows, hj, hs, hc]

theorem finish_eq {C D : Type} (s : CallInputs21 C D) (h' : History) :
    ∀ d pad rs (o' o : Result6), R6 o' o →
    finishAttempt21 { s with history := h' } d pad rs o' = finishAttempt21 s d pad rs o := by
  intro d pad rs o' o h
  have ha := assemble_eq o' o h.1
  obtain ⟨⟨-, hs, hc, hcut⟩, hop⟩ := h
  simp only [finishAttempt21, postQuery21, backbone21, hs, hc, hcut, hop, ha]

theorem attempt_same {C D : Type} (s : CallInputs21 C D) (h' : History) (k : Nat) (store : Store) :
    SameAsks (fun a b => a = b) (attempt33 { s with history := h' } k store) (attempt33 s k store) := by
  simp only [attempt33, backbone21, padding21]
  refine sameAsks_bind (sameAsks_refl _) ?_
  rintro r _ rfl
  refine sameAsks_bind (sameAsks_record33 (after33 k _ _ h' s.history _ _ _ _ _ _ r)) ?_
  rintro q q' ⟨h1, h6⟩
  rw [h1]
  exact .done (finish_eq s h' _ _ _ _ _ h6)

theorem call_same {C D : Type} (s : CallInputs21 C D) (h' : History) :
    ∀ (n k : Nat) (store : Store),
      SameAsks (fun a b => a = b) (call33 { s with history := h' } n k store) (call33 s n k store) := by
  intro n
  induction n with
  | zero => intro k store; exact .done rfl
  | succ n ih =>
    intro k store
    simp only [call33]
    refine sameAsks_bind (sameAsks_record33 (attempt_same s h' k store)) ?_
    rintro r r' ⟨h1, h2⟩
    have hr : r = r' := Prod.ext h1 h2
    subst hr
    cases ho : r.2.outcome with
    | refused why =>
      try dsimp only
      refine sameAsks_bind (ih (k+1) r.2.store) ?_
      rintro t _ rfl
      exact .done rfl
    | terminal why => exact .done rfl
    | published p => exact .done rfl

/-- HistoryInert, labelled call program: literally the same program. -/
theorem guarded33_inert {C D : Type} (s : CallInputs21 C D) (h' : History) (store : Store) :
    guarded33 { s with history := h' } store = guarded33 s store := by
  have hp : publicPrecheck21 { s with history := h' } = publicPrecheck21 s := rfl
  have hf : precheckFailure21 { s with history := h' } = precheckFailure21 s := rfl
  unfold guarded33
  rw [hp, hf, sameAsks_eq (call_same s h' 8 0 store)]

/-- HistoryInert, unlabelled call program. -/
theorem honest_inert {C D : Type} (s : CallInputs21 C D) (h' : History) (store : Store) :
    honestCallGuarded21 { s with history := h' } store = honestCallGuarded21 s store := by
  have hp : publicPrecheck21 { s with history := h' } = publicPrecheck21 s := rfl
  have hf : precheckFailure21 { s with history := h' } = precheckFailure21 s := rfl
  unfold honestCallGuarded21 honestCall21
  rw [hp, hf, ← erase_call33, ← erase_call33, sameAsks_eq (call_same s h' 8 0 store)]

/-- The observation map does not read `history`. -/
theorem emit62_inert {C D Pi : Type} (s : CallInputs21 C D) (h' : History)
    (publish0 : Publication → Pi) :
    PTOP.AspisPrivacyCertificate62.emit62 { s with history := h' } publish0 =
      PTOP.AspisPrivacyCertificate62.emit62 s publish0 := rfl

/-- The extended call program whose erasure `gameTree62` runs. -/
theorem extended62_inert {C D Pi : Type} (s : CallInputs21 C D) (h' : History) (store : Store)
    (publish0 : Publication → Pi) :
    PTOP.AspisPrivacyCertificate62.extendedCode62 { s with history := h' } store publish0 =
      PTOP.AspisPrivacyCertificate62.extendedCode62 s store publish0 := by
  unfold PTOP.AspisPrivacyCertificate62.extendedCode62
  rw [guarded33_inert s h' store, emit62_inert s h' publish0]

theorem withCoins_history {C D : Type} (s : CallInputs21 C D) (h' : History)
    (pc : PTOP.AspisPrivacyCertificate50P.PC50) :
    PTOP.AspisPrivacyCertificate50P.withCoins50 { s with history := h' } pc =
      { PTOP.AspisPrivacyCertificate50P.withCoins50 s pc with history := h' } := rfl

/-- The statement-indexed address carrier does not depend on `history`. -/
theorem ad57_inert {C D : Type} (s : CallInputs21 C D) (h' : History) (store : Store) :
    PTOP.AspisPrivacyCertificate57cP.AD57 { s with history := h' } store =
      PTOP.AspisPrivacyCertificate57cP.AD57 s store := by
  unfold PTOP.AspisPrivacyCertificate57cP.AD57 PTOP.AspisPrivacyCertificate57cP.ADrest57
  simp only [withCoins_history, honest_inert]

end ManySpend2.HistoryInert

#print axioms ManySpend2.HistoryInert.sameAsks_eq
#print axioms ManySpend2.HistoryInert.sameAsks_eval
#print axioms ManySpend2.HistoryInert.after33
#print axioms ManySpend2.HistoryInert.finish_eq
#print axioms ManySpend2.HistoryInert.call_same
#print axioms ManySpend2.HistoryInert.guarded33_inert
#print axioms ManySpend2.HistoryInert.honest_inert
#print axioms ManySpend2.HistoryInert.emit62_inert
#print axioms ManySpend2.HistoryInert.extended62_inert
#print axioms ManySpend2.HistoryInert.ad57_inert
