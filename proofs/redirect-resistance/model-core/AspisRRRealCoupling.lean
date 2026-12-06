import AspisRRRealSimSplit

/-! The coupling lemma (RR-REAL-COUPLING-RECORD.md), generic over an arbitrary
`ProgProvider`.

Option (b) of the brief. The coupled object is a `CProg`: an oracle program
with no honest-call node whose own reads carry a segment mark (`caller`,
`sim`, `iv` = internal verification) and whose `submit` node is verified by
the environment's verifier on the PLAIN oracle (`CProg.run`). A `CProg` maps
to a call-free `Campaign` by forgetting the marks (`CProg.toCampaign`,
`toCampaign_callFree`); the marks only make the counts separable.

Construction (`coupleT`, `coupledOf`). The programmed simulated trace of the
campaign is interpreted with the interface's own oracle state (patches and
read history, `install` applied exactly as `PTrace.runFrom` does). A read at
an address that carries an installed patch is answered from the state and is
NOT sent to the oracle; any other read is sent to the oracle as an `ask` with
the segment of its origin. Every submission's verifier is therefore run
internally (reads marked `iv`); at the `submitted` mark the submission is
passed to the real verifier only if no verifier read of that ordinal was
answered from a patch.

Results: `coupled_log` (the coupled log is an explicit function of the
programmed simulated journal), `coupled_submission` (every submission whose
verifier met no patch appears with the same verdict and the same first-answer
table), `coupled_reads` (the read bound, term by term; no patch count),
`coupledOf_congr` (depends on the draw only through family, simulator coins
and own-prover coins), `patchFreeFailure_le` (TARGET 2).
No existing file is edited. -/
set_option autoImplicit false
namespace AspisRR.RealCoupling
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-! ## 1. The coupled object -/
section CProg

/-- Segment marks the coupled program may put on its OWN reads. -/
inductive CASeg where
  | caller | sim | iv
  deriving DecidableEq

/-- Segment marks in the coupled log; `verifier` only for reads of the real
verifier of a `submit` node (the program cannot produce them by `ask`). -/
inductive CSeg where
  | caller | sim | iv | verifier
  deriving DecidableEq

def CASeg.toSeg : CASeg → CSeg
  | .caller => .caller
  | .sim => .sim
  | .iv => .iv

theorem toSeg_ne_ver (g : CASeg) : g.toSeg ≠ CSeg.verifier := by
  cases g <;> simp [CASeg.toSeg]

inductive CEntry (Publication Q A : Type) where
  | read (seg : CSeg) (q : Q) (a : A)
  | submitted (pub : Publication) (verdict : Bool)

/-- A call-free oracle program with origin-marked segments. -/
inductive CProg (Publication Q A : Type) where
  | stop : CProg Publication Q A
  | ask : CASeg → Q → (A → CProg Publication Q A) → CProg Publication Q A
  | submit : Publication → (Bool → CProg Publication Q A) → CProg Publication Q A

/-- A plain run of a program: result and the (address, answer) reads. -/
def progRun {R : Type} (H : Q → A) : Program Q A R → R × List (Q × A)
  | .done r => (r, [])
  | .ask q next => ((progRun H (next (H q))).1, (q, H q) :: (progRun H (next (H q))).2)

/-- The plain-oracle run; a `submit` is verified by `verify` on the same oracle. -/
def CProg.run (verify : Publication → Program Q A Bool) (H : Q → A) :
    CProg Publication Q A → List (CEntry Publication Q A)
  | .stop => []
  | .ask g q next => .read g.toSeg q (H q) :: CProg.run verify H (next (H q))
  | .submit pub next =>
    (progRun H (verify pub)).2.map (fun z => CEntry.read .verifier z.1 z.2) ++
      (.submitted pub (progRun H (verify pub)).1 :: CProg.run verify H (next (progRun H (verify pub)).1))

/-- The oracle table of a coupled log (all reads, every segment). -/
def ctable (L : List (CEntry Publication Q A)) : List (Q × A) :=
  L.filterMap fun
    | .read _ q a => some (q, a)
    | _ => none

def segCount (g : CSeg) : List (CEntry Publication Q A) → Nat
  | [] => 0
  | .read g' _ _ :: L => (if g' = g then 1 else 0) + segCount g L
  | .submitted _ _ :: L => segCount g L

def subCount : List (CEntry Publication Q A) → Nat
  | [] => 0
  | .read _ _ _ :: L => subCount L
  | .submitted _ _ :: L => 1 + subCount L

/-- Forget the marks: a call-free `Campaign`. -/
def CProg.toCampaign {Witness Request Ctx : Type} :
    CProg Publication Q A → Campaign Public Witness Request Publication Q A Ctx
  | .stop => .stop false
  | .ask _ q next => .ask q fun a => (next a).toCampaign
  | .submit pub next => .submit (.done pub) fun v => (next v).toCampaign

theorem toCampaign_callFree (P : CProg Publication Q A) :
    CallFree (P.toCampaign (Public := Public) (Witness := Witness) (Request := Request) (Ctx := Ctx)) := by
  induction P with
  | stop => trivial
  | ask g q next ih => exact fun a => ih a
  | submit pub next ih => exact fun v => ih v

end CProg

/-! ## 2. Origins, segments and the translator -/
section Translate

def segOf : Origin → CASeg
  | .requester => .caller
  | .ownProver _ => .caller
  | .verifier _ => .iv
  | .sampler _ => .sim
  | .code _ => .sim
  | .simulator _ _ => .sim

def isVer : Origin → Bool
  | .requester => false
  | .ownProver _ => false
  | .verifier _ => true
  | .sampler _ => false
  | .code _ => false
  | .simulator _ _ => false

/-- Record a verifier ordinal whose read was answered from a patch. -/
def addHit : Origin → List Nat → List Nat
  | .requester, h => h
  | .ownProver _, h => h
  | .verifier j, h => j :: h
  | .sampler _, h => h
  | .code _, h => h
  | .simulator _ _, h => h

/-- Buffer of unpatched verifier reads since the last submission. -/
def pushVer : Origin → Q → A → List (Q × A) → List (Q × A)
  | .requester, _, _, cur => cur
  | .ownProver _, _, _, cur => cur
  | .verifier _, q, a, cur => cur ++ [(q, a)]
  | .sampler _, _, _, cur => cur
  | .code _, _, _, cur => cur
  | .simulator _ _, _, _, cur => cur

def isSub : Event Public Request Publication Ctx → Bool
  | .request _ _ _ => false
  | .checked _ _ _ => false
  | .samplerStarts _ => false
  | .codeStarts _ => false
  | .replyReturned _ _ _ => false
  | .ownReply _ _ => false
  | .submitted _ _ _ => true
  | .contextChanged _ => false

def simSide : Origin → Bool
  | .sampler _ => true
  | .code _ => true
  | .simulator _ _ => true
  | _ => false

theorem addHit_nonver {o : Origin} (ho : isVer o = false) (h : List Nat) : addHit o h = h := by
  cases o <;> simp_all [isVer, addHit]

theorem pushVer_nonver {o : Origin} (ho : isVer o = false) (q : Q) (a : A) (cur : List (Q × A)) :
    pushVer o q a cur = cur := by
  cases o <;> simp_all [isVer, pushVer]

theorem mem_addHit (o : Origin) {h : List Nat} {x : Nat} (hx : x ∈ h) : x ∈ addHit o h := by
  cases o <;> simp [addHit, hx]

theorem mem_addHit_inv (o : Origin) {h : List Nat} {x : Nat} (hx : x ∈ addHit o h) :
    x ∈ h ∨ o = .verifier x := by
  cases o <;> simp_all [addHit]
  rcases hx with hx | hx
  · exact Or.inr hx.symm
  · exact Or.inl hx

theorem pushVer_len (o : Origin) (q : Q) (a : A) (cur : List (Q × A)) :
    (pushVer o q a cur).length = cur.length + (if (segOf o).toSeg = CSeg.iv then 1 else 0) := by
  cases o <;> simp [pushVer, segOf, CASeg.toSeg]

theorem pushVer_mem (o : Origin) (q : Q) (a : A) (cur : List (Q × A)) (z : Q × A)
    (hz : z ∈ pushVer o q a cur) : z ∈ cur ∨ z = (q, a) := by
  cases o <;> simp_all [pushVer]

variable [DecidableEq Q]

def trMark (e : Event Public Request Publication Ctx) (rest : CProg Publication Q A) (h : List Nat) :
    CProg Publication Q A :=
  match e with
  | .submitted j pub _ => if j ∈ h then rest else .submit pub fun _ => rest
  | .request _ _ _ => rest
  | .checked _ _ _ => rest
  | .samplerStarts _ => rest
  | .codeStarts _ => rest
  | .replyReturned _ _ _ => rest
  | .ownReply _ _ => rest
  | .contextChanged _ => rest

/-- THE TRANSLATOR. Interprets a programmed trace with the interface's own
oracle state: a read at a patched address is answered from the state (no
oracle read); any other read becomes an `ask` marked by its origin's segment;
`program` installs exactly as `PTrace.runFrom`; at a `submitted` mark the
submission is sent to the real verifier unless a verifier read of that ordinal
was answered from a patch (`h`). -/
def coupleT {R : Type} (k : R → OracleState Q A → List Nat → CProg Publication Q A) :
    PTrace Public Request Publication Q A Ctx R → OracleState Q A → List Nat → CProg Publication Q A
  | .done r, s, h => k r s h
  | .read o q next, s, h =>
    match findPatch s.patches q with
    | some p => coupleT k (next p.1) { s with reads := (q, o) :: s.reads } (addHit o h)
    | none => .ask (segOf o) q fun a => coupleT k (next a) { s with reads := (q, o) :: s.reads } h
  | .mark e next, s, h => trMark e (coupleT k next s h) h
  | .program owner p next, s, h => coupleT k next (install owner p s).1 h

end Translate

/-! ## 3. The coupled log as a function of the journal -/
section Fold

abbrev Emit (Publication Q A : Type) := Publication → Bool → List (Q × A) → List (CEntry Publication Q A)

/-- What a submission mark contributes. -/
def cpEv (emit : Emit Publication Q A) (e : Event Public Request Publication Ctx) (h : List Nat)
    (cur : List (Q × A)) : List (CEntry Publication Q A) × List (Q × A) :=
  match e with
  | .submitted j pub v => (if j ∈ h then [] else emit pub v cur, [])
  | .request _ _ _ => ([], cur)
  | .checked _ _ _ => ([], cur)
  | .samplerStarts _ => ([], cur)
  | .codeStarts _ => ([], cur)
  | .replyReturned _ _ _ => ([], cur)
  | .ownReply _ _ => ([], cur)
  | .contextChanged _ => ([], cur)

/-- The coupled log computed from the marked journal (state: patched verifier
ordinals, buffer of unpatched verifier reads since the last submission). -/
def cjour (emit : Emit Publication Q A) :
    List (Entry Public Request Publication Q A Ctx × Option Nat) → List Nat → List (Q × A) →
      List (CEntry Publication Q A) × List Nat × List (Q × A)
  | [], h, cur => ([], h, cur)
  | (.read o _ _, some _) :: M, h, cur => cjour emit M (addHit o h) cur
  | (.read o q a, none) :: M, h, cur =>
    (.read (segOf o).toSeg q a :: (cjour emit M h (pushVer o q a cur)).1,
      (cjour emit M h (pushVer o q a cur)).2)
  | (.event e, _) :: M, h, cur =>
    ((cpEv emit e h cur).1 ++ (cjour emit M h (cpEv emit e h cur).2).1,
      (cjour emit M h (cpEv emit e h cur).2).2)

/-- Emission by the real verifier on the plain oracle. -/
def emitV (verify : Publication → Program Q A Bool) (H : Q → A) : Emit Publication Q A :=
  fun pub _ _ =>
    (progRun H (verify pub)).2.map (fun z => CEntry.read .verifier z.1 z.2) ++
      [.submitted pub (progRun H (verify pub)).1]

/-- Emission read off the journal: the buffered verifier reads and the verdict. -/
def emitC : Emit Publication Q A :=
  fun pub v cur => cur.map (fun z => CEntry.read .verifier z.1 z.2) ++ [.submitted pub v]

theorem cpEv_nonsub {ev : Event Public Request Publication Ctx} (hs : isSub ev = false)
    (emit : Emit Publication Q A) (h : List Nat) (cur : List (Q × A)) : cpEv emit ev h cur = ([], cur) := by
  cases ev <;> simp_all [isSub, cpEv]

theorem cjour_append (emit : Emit Publication Q A) (M1 M2 : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    ∀ (h : List Nat) (cur : List (Q × A)),
      cjour emit (M1 ++ M2) h cur =
        ((cjour emit M1 h cur).1 ++ (cjour emit M2 (cjour emit M1 h cur).2.1 (cjour emit M1 h cur).2.2).1,
          (cjour emit M2 (cjour emit M1 h cur).2.1 (cjour emit M1 h cur).2.2).2) := by
  induction M1 with
  | nil => intro h cur; simp [cjour]
  | cons x M1 ih =>
    intro h cur
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none => simp [cjour, ih]
      | some k => simp [cjour, ih]
    | event ev => simp [cjour, ih, List.append_assoc]

theorem hits_mono (emit : Emit Publication Q A) :
    ∀ (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) (h : List Nat) (cur : List (Q × A))
      (x : Nat), x ∈ h → x ∈ (cjour emit M h cur).2.1
  | [], _, _, _, hx => hx
  | (.read o _ _, some _) :: M, h, cur, x, hx => hits_mono emit M (addHit o h) cur x (mem_addHit o hx)
  | (.read o q a, none) :: M, h, cur, x, hx => hits_mono emit M h (pushVer o q a cur) x hx
  | (.event e, _) :: M, h, cur, x, hx => hits_mono emit M h (cpEv emit e h cur).2 x hx

theorem hits_sub (emit : Emit Publication Q A) :
    ∀ (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) (h : List Nat) (cur : List (Q × A))
      (x : Nat), x ∈ (cjour emit M h cur).2.1 →
        x ∈ h ∨ ∃ q a k, (Entry.read (.verifier x) q a, some k) ∈ M
  | [], _, _, _, hx => Or.inl hx
  | (.read o q a, some k) :: M, h, cur, x, hx => by
    rcases hits_sub emit M (addHit o h) cur x hx with h1 | ⟨q', a', k', hm⟩
    · rcases mem_addHit_inv o h1 with h2 | h2
      · exact Or.inl h2
      · subst h2; exact Or.inr ⟨q, a, k, List.mem_cons_self ..⟩
    · exact Or.inr ⟨q', a', k', List.mem_cons_of_mem _ hm⟩
  | (.read o q a, none) :: M, h, cur, x, hx => by
    rcases hits_sub emit M h (pushVer o q a cur) x hx with h1 | ⟨q', a', k', hm⟩
    · exact Or.inl h1
    · exact Or.inr ⟨q', a', k', List.mem_cons_of_mem _ hm⟩
  | (.event e, _) :: M, h, cur, x, hx => by
    rcases hits_sub emit M h (cpEv emit e h cur).2 x hx with h1 | ⟨q', a', k', hm⟩
    · exact Or.inl h1
    · exact Or.inr ⟨q', a', k', List.mem_cons_of_mem _ hm⟩

end Fold

/-! ## 4. Journal facts for `PTrace.runFrom` -/
section Journal
variable [DecidableEq Q]

theorem hitOwner_runFrom {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s, hitOwner (T.runFrom H s).journal = none := by
  induction T with
  | done r => intro s; rfl
  | read o q next ih => intro s; rfl
  | mark e next ih => intro s; rfl
  | program owner p next ih =>
    intro s
    simp only [PTrace.runFrom]
    cases p with
    | nil => simp only [install, List.map_nil, List.nil_append]; exact ih _
    | cons qa rest =>
      obtain ⟨q, a⟩ := qa
      simp only [install, List.map_cons, List.cons_append]
      rfl

theorem hitOwner_append (J1 J2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (h2 : hitOwner J2 = none) : hitOwner (J1 ++ J2) = hitOwner J1 := by
  rcases J1 with _ | ⟨y, l⟩
  · exact h2
  · rcases y with e | x
    · rfl
    · cases x <;> rfl

theorem marked_append (J1 J2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (h2 : hitOwner J2 = none) : marked (J1 ++ J2) = marked J1 ++ marked J2 := by
  induction J1 with
  | nil => rfl
  | cons x J1 ih =>
    cases x with
    | inl e =>
      show (e, hitOwner (J1 ++ J2)) :: marked (J1 ++ J2) = (e, hitOwner J1) :: marked J1 ++ marked J2
      rw [hitOwner_append _ _ h2, ih]
      rfl
    | inr y => exact ih

theorem marked_append_inl (J1 J2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (e : Entry Public Request Publication Q A Ctx) :
    marked (J1 ++ .inl e :: J2) = marked J1 ++ marked (.inl e :: J2) :=
  marked_append J1 _ rfl

theorem marked_append_run {R : Type} (H : Q → A) (J1 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    marked (J1 ++ (T.runFrom H s).journal) = marked J1 ++ marked (T.runFrom H s).journal :=
  marked_append J1 _ (hitOwner_runFrom H T s)

theorem marked_map_inr_append (l : List (Aux Q A)) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    marked (l.map Sum.inr ++ J) = marked J := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

theorem auxOf_append (J1 J2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    auxOf (J1 ++ J2) = auxOf J1 ++ auxOf J2 := by
  induction J1 with
  | nil => rfl
  | cons x J1 ih => cases x <;> simp [auxOf, ih]

theorem auxOf_map_inr (l : List (Aux Q A)) :
    auxOf (l.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [auxOf, ih]

/-- Unpatched reads of a run answer the plain oracle. -/
theorem pfTable_graph {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s, ∀ z ∈ pfTable (marked (T.runFrom H s).journal), z.2 = H z.1 := by
  induction T with
  | done r => intro s z hz; simp [PTrace.runFrom, marked, pfTable] at hz
  | read o q next ih =>
    intro s z hz
    rw [runFrom_read_eq] at hz
    dsimp only at hz
    cases hp : findPatch s.patches q with
    | none =>
      have he : effective s.patches H q = H q := by simp [effective, hp]
      simp only [hitList, hp, List.nil_append, he, marked, hitOwner_runFrom, pfTable,
        List.filterMap_cons, List.mem_cons] at hz
      rcases hz with hz | hz
      · subst hz; rfl
      · exact ih _ _ z hz
    | some p =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, pfTable, List.filterMap_cons] at hz
      exact ih _ _ z hz
  | mark e next ih =>
    intro s z hz
    simp only [PTrace.runFrom, marked, pfTable, List.filterMap_cons] at hz
    exact ih _ z hz
  | program owner p next ih =>
    intro s z hz
    simp only [PTrace.runFrom, marked_map_inr_append] at hz
    exact ih _ z hz

/-- A read marked as patched is recorded with the same origin and address. -/
theorem marked_aux {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s o q a k, (Entry.read o q a, some k) ∈ marked (T.runFrom H s).journal →
      Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal := by
  induction T with
  | done r => intro s o q a k hm; simp [PTrace.runFrom, marked] at hm
  | read o' q' next ih =>
    intro s o q a k hm
    rw [runFrom_read_eq] at hm ⊢
    dsimp only at hm ⊢
    cases hp : findPatch s.patches q' with
    | none =>
      simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, List.mem_cons, auxOf] at hm ⊢
      rcases hm with hm | hm
      · simp at hm
      · exact ih _ _ o q a k hm
    | some p =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, List.mem_cons, auxOf] at hm ⊢
      rcases hm with hm | hm
      · simp only [Prod.mk.injEq, Entry.read.injEq, Option.some.injEq] at hm
        obtain ⟨⟨h1, h2, _⟩, h4⟩ := hm
        subst h1; subst h2; subst h4
        exact Or.inl rfl
      · exact Or.inr (ih _ _ o q a k hm)
  | mark e next ih =>
    intro s o q a k hm
    simp only [PTrace.runFrom, marked, List.mem_cons, auxOf] at hm ⊢
    rcases hm with hm | hm
    · simp at hm
    · exact ih _ o q a k hm
  | program owner p next ih =>
    intro s o q a k hm
    simp only [PTrace.runFrom, marked_map_inr_append, auxOf_append, auxOf_map_inr, List.mem_append] at hm ⊢
    exact Or.inr (ih _ o q a k hm)

end Journal

/-! ## 5. The translator computes `cjour (emitV ..)` -/
section TrRun
variable [DecidableEq Q]

theorem coupleT_run (verify : Publication → Program Q A Bool) (H : Q → A) {R : Type}
    (k : R → OracleState Q A → List Nat → CProg Publication Q A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (h : List Nat) (cur : List (Q × A)),
      (coupleT k T s h).run verify H =
        (cjour (emitV verify H) (marked (T.runFrom H s).journal) h cur).1 ++
          (k (T.runFrom H s).result (T.runFrom H s).final
            (cjour (emitV verify H) (marked (T.runFrom H s).journal) h cur).2.1).run verify H := by
  induction T with
  | done r =>
    intro s h cur
    simp only [coupleT, PTrace.runFrom, marked, cjour, List.nil_append]
  | read o q next ih =>
    intro s h cur
    rw [runFrom_read_eq]
    dsimp only
    cases hp : findPatch s.patches q with
    | none =>
      have he : effective s.patches H q = H q := by simp [effective, hp]
      simp only [coupleT, hp, hitList, List.nil_append, he, marked, hitOwner_runFrom, cjour, CProg.run,
        List.cons_append]
      rw [ih (H q) _ h (pushVer o q (H q) cur)]
    | some p =>
      have he : effective s.patches H q = p.1 := by simp [effective, hp]
      simp only [coupleT, hp, hitList, he, List.singleton_append, marked, hitOwner, cjour]
      exact ih _ _ _ _
  | mark e next ih =>
    intro s h cur
    simp only [coupleT, PTrace.runFrom, marked, cjour]
    cases e
    case submitted j pub v =>
      simp only [trMark, cpEv]
      by_cases hj : j ∈ h
      · simp only [hj, ↓reduceIte, List.nil_append]
        exact ih _ _ _
      · simp only [hj, ↓reduceIte, CProg.run]
        rw [ih s h []]
        simp only [emitV, List.append_assoc, List.cons_append, List.nil_append]
    all_goals
      simp only [trMark, cpEv, List.nil_append]
      exact ih _ _ _
  | program owner p next ih =>
    intro s h cur
    simp only [coupleT, PTrace.runFrom, marked_map_inr_append]
    exact ih _ _ _

end TrRun

/-! ## 6. Segment lemmas: replacing `emitV` by `emitC` on a programmed run -/
section Segments
variable [DecidableEq Q]

/-- No verifier-origin read and no submission mark. -/
def NV {R : Type} : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read o _ next => isVer o = false ∧ ∀ a, NV (next a)
  | .mark e next => isSub e = false ∧ NV next
  | .program _ _ next => NV next

/-- No submission mark. -/
def NSub {R : Type} : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read _ _ next => ∀ a, NSub (next a)
  | .mark e next => isSub e = false ∧ NSub next
  | .program _ _ next => NSub next

theorem NV_read_iff {R : Type} (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx R) :
    NV (PTrace.read o q next) ↔ isVer o = false ∧ ∀ a, NV (next a) := Iff.rfl
theorem NV_mark_iff {R : Type} (e : Event Public Request Publication Ctx)
    (next : PTrace Public Request Publication Q A Ctx R) :
    NV (PTrace.mark e next) ↔ isSub e = false ∧ NV next := Iff.rfl
theorem NV_program_iff {R : Type} (i : Nat) (p : Patch Q A) (next : PTrace Public Request Publication Q A Ctx R) :
    NV (PTrace.program i p next) ↔ NV next := Iff.rfl
theorem NSub_read_iff {R : Type} (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx R) :
    NSub (PTrace.read o q next) ↔ ∀ a, NSub (next a) := Iff.rfl
theorem NSub_mark_iff {R : Type} (e : Event Public Request Publication Ctx)
    (next : PTrace Public Request Publication Q A Ctx R) :
    NSub (PTrace.mark e next) ↔ isSub e = false ∧ NSub next := Iff.rfl
theorem NSub_program_iff {R : Type} (i : Nat) (p : Patch Q A) (next : PTrace Public Request Publication Q A Ctx R) :
    NSub (PTrace.program i p next) ↔ NSub next := Iff.rfl

theorem NV_NSub {R : Type} (T : PTrace Public Request Publication Q A Ctx R) (hT : NV T) : NSub T := by
  induction T with
  | done r => trivial
  | read o q next ih => exact (NSub_read_iff o q next).2 fun a => ih a (((NV_read_iff o q next).1 hT).2 a)
  | mark e next ih =>
    exact (NSub_mark_iff e next).2 ⟨((NV_mark_iff e next).1 hT).1, ih ((NV_mark_iff e next).1 hT).2⟩
  | program i p next ih => exact (NSub_program_iff i p next).2 (ih ((NV_program_iff i p next).1 hT))

theorem NV_bind {R S : Type} (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (hT : NV T) (hf : ∀ r, NV (f r)) : NV (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih =>
    exact (NV_read_iff o q _).2 ⟨((NV_read_iff o q next).1 hT).1, fun a => ih a (((NV_read_iff o q next).1 hT).2 a)⟩
  | mark e next ih =>
    exact (NV_mark_iff e _).2 ⟨((NV_mark_iff e next).1 hT).1, ih ((NV_mark_iff e next).1 hT).2⟩
  | program i p next ih => exact (NV_program_iff i p _).2 (ih ((NV_program_iff i p next).1 hT))

theorem NV_plift (o : Origin) (ho : isVer o = false) {R : Type} (p : Program Q A R) :
    NV (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => trivial
  | ask q next ih => exact (NV_read_iff o q _).2 ⟨ho, fun a => ih a⟩

theorem NV_ext (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : isVer o = false) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore), NV (embed (external P o p st ss)) := by
  induction p with
  | done r => intro st ss; trivial
  | ask q next ih => intro st ss; exact (NV_read_iff o q _).2 ⟨ho, fun a => ih a _ _⟩

theorem NSub_ext (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore), NSub (embed (external P o p st ss)) := by
  induction p with
  | done r => intro st ss; trivial
  | ask q next ih => intro st ss; exact (NSub_read_iff o q _).2 fun a => ih a _ _

theorem NV_pchecked (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    NV (pcheckedCall RP .simulated d i c r st ss) := by
  simp only [pcheckedCall]
  refine (NV_mark_iff _ _).2 ⟨rfl, ?_⟩
  split
  · refine (NV_mark_iff _ _).2 ⟨rfl, NV_bind _ _ ?_ (fun _ => trivial)⟩
    simp only [simPhaseCall]
    refine (NV_mark_iff _ _).2 ⟨rfl, NV_bind _ _ (NV_plift _ rfl _) (fun z => ?_)⟩
    exact (NV_mark_iff _ _).2 ⟨rfl, NV_bind _ _ (NV_plift _ rfl _) (fun w => trivial)⟩
  · exact (NV_mark_iff _ _).2 ⟨rfl, trivial⟩

theorem NV_cp (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) (hT : NV T) :
    ∀ (s : OracleState Q A) (h : List Nat) (cur : List (Q × A)) (e : Emit Publication Q A),
      (cjour e (marked (T.runFrom H s).journal) h cur).2 = (h, cur) := by
  induction T with
  | done r => intro s h cur e; rfl
  | read o q next ih =>
    intro s h cur e
    have ho := ((NV_read_iff o q next).1 hT).1
    have hn := ((NV_read_iff o q next).1 hT).2
    rw [runFrom_read_eq]
    dsimp only
    cases hp : findPatch s.patches q with
    | none =>
      simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, cjour, pushVer_nonver ho]
      exact ih _ (hn _) _ _ _ _
    | some p =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour, addHit_nonver ho]
      exact ih _ (hn _) _ _ _ _
  | mark ev next ih =>
    intro s h cur e
    have hs := ((NV_mark_iff ev next).1 hT).1
    simp only [PTrace.runFrom, marked, cjour, cpEv_nonsub hs]
    exact ih ((NV_mark_iff ev next).1 hT).2 _ _ _ _
  | program i p next ih =>
    intro s h cur e
    simp only [PTrace.runFrom, marked_map_inr_append]
    exact ih ((NV_program_iff i p next).1 hT) _ _ _ _

theorem NSub_cp (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) (hT : NSub T) :
    ∀ (s : OracleState Q A) (h : List Nat) (cur : List (Q × A)) (e1 e2 : Emit Publication Q A),
      cjour e1 (marked (T.runFrom H s).journal) h cur = cjour e2 (marked (T.runFrom H s).journal) h cur := by
  induction T with
  | done r => intro s h cur e1 e2; rfl
  | read o q next ih =>
    intro s h cur e1 e2
    have hn := (NSub_read_iff o q next).1 hT
    rw [runFrom_read_eq]
    dsimp only
    cases hp : findPatch s.patches q with
    | none =>
      simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, cjour]
      rw [ih _ (hn _) _ _ _ e1 e2]
    | some p =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour]
      exact ih _ (hn _) _ _ _ e1 e2
  | mark ev next ih =>
    intro s h cur e1 e2
    have hs := ((NSub_mark_iff ev next).1 hT).1
    simp only [PTrace.runFrom, marked, cjour, cpEv_nonsub hs, List.nil_append]
    rw [ih ((NSub_mark_iff ev next).1 hT).2 _ _ _ e1 e2]
  | program i p next ih =>
    intro s h cur e1 e2
    simp only [PTrace.runFrom, marked_map_inr_append]
    exact ih ((NSub_program_iff i p next).1 hT) _ _ _ e1 e2

theorem cp_bind_NV (H : Q → A) (e1 e2 : Emit Publication Q A) {R S : Type}
    (T : PTrace Public Request Publication Q A Ctx R) (f : R → PTrace Public Request Publication Q A Ctx S)
    (hT : NV T) (s : OracleState Q A) (h : List Nat) (cur : List (Q × A))
    (hf : cjour e1 (marked ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).journal) h cur =
      cjour e2 (marked ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).journal) h cur) :
    cjour e1 (marked ((T.bind f).runFrom H s).journal) h cur =
      cjour e2 (marked ((T.bind f).runFrom H s).journal) h cur := by
  have hi := NSub_cp H T (NV_NSub T hT) s h cur e1 e2
  have hs := NV_cp H T hT s h cur e1
  rw [runFrom_bind]
  dsimp only
  rw [marked_append_run, cjour_append, cjour_append, ← hi, hs]
  dsimp only
  rw [hf]

theorem cp_mark_nonsub (H : Q → A) (e1 e2 : Emit Publication Q A) {R : Type}
    (ev : Event Public Request Publication Ctx) (next : PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) (h : List Nat) (cur : List (Q × A))
    (hn : cjour e1 (marked (next.runFrom H s).journal) h cur = cjour e2 (marked (next.runFrom H s).journal) h cur)
    (hs : isSub ev = false) :
    cjour e1 (marked ((PTrace.mark ev next).runFrom H s).journal) h cur =
      cjour e2 (marked ((PTrace.mark ev next).runFrom H s).journal) h cur := by
  simp only [PTrace.runFrom, marked, cjour, cpEv_nonsub hs, List.nil_append]
  rw [hn]

theorem cp_read_nonver (H : Q → A) (e1 e2 : Emit Publication Q A) {R : Type} (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (ho : isVer o = false)
    (s : OracleState Q A) (h : List Nat) (cur : List (Q × A))
    (hn : ∀ a, cjour e1 (marked ((next a).runFrom H { s with reads := (q, o) :: s.reads }).journal) h cur =
      cjour e2 (marked ((next a).runFrom H { s with reads := (q, o) :: s.reads }).journal) h cur) :
    cjour e1 (marked ((PTrace.read o q next).runFrom H s).journal) h cur =
      cjour e2 (marked ((PTrace.read o q next).runFrom H s).journal) h cur := by
  rw [runFrom_read_eq]
  dsimp only
  cases hp : findPatch s.patches q with
  | none =>
    simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, cjour, pushVer_nonver ho]
    rw [hn]
  | some p =>
    simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour, addHit_nonver ho]
    exact hn _

/-- The verifier segment: if none of its reads was answered from a patch, its
reads are exactly the plain run of the verifier program and so is its result. -/
theorem ext_ver (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (j : Nat) (e : Emit Publication Q A) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (h : List Nat) (cur : List (Q × A)),
      j ∉ (cjour e (marked ((embed (external P (.verifier j) p st ss)).runFrom H s).journal) h cur).2.1 →
      (cjour e (marked ((embed (external P (.verifier j) p st ss)).runFrom H s).journal) h cur).2.1 = h ∧
      (cjour e (marked ((embed (external P (.verifier j) p st ss)).runFrom H s).journal) h cur).2.2 =
        cur ++ (progRun H p).2 ∧
      ((embed (external P (.verifier j) p st ss)).runFrom H s).result.1 = (progRun H p).1 := by
  induction p with
  | done r =>
    intro st ss s h cur _
    refine ⟨rfl, ?_, rfl⟩
    show cur = cur ++ (progRun H (Program.done r)).2
    simp [progRun]
  | ask q next ih =>
    intro st ss s h cur hj
    have e0 : (embed (external P (.verifier j) (Program.ask q next) st ss) :
        PTrace Public Request Publication Q A Ctx (R × Store × SimStore)) =
        PTrace.read (.verifier j) q (fun a => embed (external P (.verifier j) (next a)
          (P.observeRead q a st) (P.simObserveRead q a ss))) := rfl
    rw [e0, runFrom_read_eq] at hj ⊢
    dsimp only at hj ⊢
    cases hp : findPatch s.patches q with
    | some pp =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour, addHit] at hj
      exact absurd (hits_mono e _ (j :: h) cur j (by simp)) hj
    | none =>
      have he : effective s.patches H q = H q := by simp [effective, hp]
      simp only [hitList, hp, List.nil_append, he, marked, hitOwner_runFrom, cjour, pushVer] at hj ⊢
      obtain ⟨h1, h2, h3⟩ := ih (H q) _ _ _ h (cur ++ [(q, H q)]) hj
      refine ⟨h1, ?_, h3⟩
      rw [h2]
      simp [progRun]

theorem cp_verify_submit (verify : Publication → Program Q A Bool)
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (j : Nat) (pub : Publication) (st : Store) (ss : SimStore) {S : Type}
    (g : Bool × Store × SimStore → PTrace Public Request Publication Q A Ctx S)
    (s : OracleState Q A) (h : List Nat)
    (hg : ∀ h', cjour (emitV verify H) (marked ((g ((embed (external P (.verifier j) (verify pub) st ss)).runFrom H
        s).result).runFrom H ((embed (external P (.verifier j) (verify pub) st ss)).runFrom H s).final).journal) h' [] =
      cjour emitC (marked ((g ((embed (external P (.verifier j) (verify pub) st ss)).runFrom H
        s).result).runFrom H ((embed (external P (.verifier j) (verify pub) st ss)).runFrom H s).final).journal) h' []) :
    cjour (emitV verify H) (marked (((embed (external P (.verifier j) (verify pub) st ss)).bind
        fun v => PTrace.mark (.submitted j pub v.1) (g v)).runFrom H s).journal) h [] =
      cjour emitC (marked (((embed (external P (.verifier j) (verify pub) st ss)).bind
        fun v => PTrace.mark (.submitted j pub v.1) (g v)).runFrom H s).journal) h [] := by
  have hv := ext_ver P H j (emitV verify H) (verify pub) st ss s h []
  have hi := NSub_cp H (embed (external P (.verifier j) (verify pub) st ss)) (NSub_ext P _ (verify pub) st ss)
    s h [] (emitV verify H) emitC
  rw [runFrom_bind]
  dsimp only
  simp only [PTrace.runFrom]
  rw [marked_append_inl]
  generalize (embed (external P (.verifier j) (verify pub) st ss)).runFrom H s = zv at hv hi hg ⊢
  rw [cjour_append, cjour_append, ← hi]
  generalize cjour (emitV verify H) (marked zv.journal) h [] = c0 at hv ⊢
  obtain ⟨out, h1, cur1⟩ := c0
  simp only [marked, cjour, cpEv]
  by_cases hj : j ∈ h1
  · simp only [hj, ↓reduceIte, List.nil_append, hg]
  · obtain ⟨_, hcur, hres⟩ := hv hj
    dsimp only at hcur
    rw [List.nil_append] at hcur
    subst hcur
    simp only [hj, ↓reduceIte, hg, emitV, emitC, hres]

end Segments

/-! ## 7. The coupled object of a campaign -/
section Coupled
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- On a programmed simulated run the two emissions agree. -/
theorem cjour_emitV_emitC (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) (h : List Nat),
      cjour (emitV E.verify H)
          (marked ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) h [] =
        cjour emitC (marked ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) h [] := by
  induction C with
  | stop b => intro c st ss i j o s h; rfl
  | ask q next ih =>
    intro c st ss i j o s h
    simp only [pscheduled]
    exact cp_read_nonver H _ _ _ _ _ rfl _ _ _ (fun a => ih a _ _ _ _ _ _ _ _)
  | call r deliver next ih =>
    intro c st ss i j o s h
    simp only [pscheduled]
    refine cp_bind_NV H _ _ _ _ (NV_pchecked RP d i c r st ss) _ _ _ ?_
    refine cp_mark_nonsub H _ _ _ _ _ _ _ ?_ ?_
    · exact ih _ _ _ _ _ _ _ _ _
    · rfl
  | prove x w next ih =>
    intro c st ss i j o s h
    simp only [pscheduled]
    refine cp_bind_NV H _ _ _ _ (NV_ext RP.base (.ownProver o) rfl _ st ss) _ _ _ ?_
    refine cp_mark_nonsub H _ _ _ _ _ _ _ ?_ ?_
    · exact ih _ _ _ _ _ _ _ _ _
    · rfl
  | submit code next ih =>
    intro c st ss i j o s h
    simp only [pscheduled]
    refine cp_bind_NV H _ _ _ _ (NV_ext RP.base .requester rfl code st ss) _ _ _ ?_
    refine cp_verify_submit E.verify RP.base H j _ _ _ _ _ _ ?_
    intro h'
    exact ih _ _ _ _ _ _ _ _ _
  | advance proposed next ih =>
    intro c st ss i j o s h
    simp only [pscheduled]
    refine cp_mark_nonsub H _ _ _ _ _ _ _ ?_ ?_
    · exact ih _ _ _ _ _ _ _ _
    · rfl

variable (ctx : Ctx)

def stopK {X : Type} : X → OracleState Q A → List Nat → CProg Publication Q A := fun _ _ _ => .stop

/-- THE COUPLED OBJECT of campaign `C` on draw `d` (see `coupledOf_congr`:
only the family, the simulator coins and the own-prover coins are used). -/
def coupledOf (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    CProg Publication Q A :=
  coupleT stopK (pscheduled RP E (fun _ => .simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0)
    OracleState.empty []

/-- The coupled run's log is an explicit function of the programmed simulated
journal, on every draw. -/
theorem coupled_log (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    (coupledOf RP E ctx C d).run E.verify d.oracle =
      (cjour emitC (marked (simJournal RP E ctx C d)) [] []).1 := by
  unfold coupledOf
  rw [coupleT_run E.verify d.oracle _ _ _ _ []]
  simp only [stopK, CProg.run, List.append_nil]
  rw [cjour_emitV_emitC RP E d d.oracle C]
  rfl

omit [DecidableEq Q] in
theorem pscheduled_sim_congr (d d' : Draw Secrets Q A Seed) (hf : d.family = d'.family)
    (h1 : d.simSamplerCoins = d'.simSamplerCoins) (h2 : d.simCodeCoins = d'.simCodeCoins)
    (h3 : d.ownCoins = d'.ownCoins) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      pscheduled RP E (fun _ => .simulated) d C c st ss i j o =
        pscheduled RP E (fun _ => .simulated) d' C c st ss i j o := by
  induction C with
  | stop b => intro c st ss i j o; rfl
  | ask q next ih => intro c st ss i j o; simp only [pscheduled, ih]
  | call r deliver next ih => intro c st ss i j o; simp only [pscheduled, pcheckedCall, hf, h1, h2, ih]
  | prove x w next ih => intro c st ss i j o; simp only [pscheduled, h3, ih]
  | submit code next ih => intro c st ss i j o; simp only [pscheduled, ih]
  | advance p next ih => intro c st ss i j o; simp only [pscheduled, ih]

/-- The coupled object depends on the draw only through the family, the
simulator coins and the own-prover coins (in particular never on the oracle). -/
theorem coupledOf_congr (C : Campaign Public Witness Request Publication Q A Ctx) (d d' : Draw Secrets Q A Seed)
    (hf : d.family = d'.family) (h1 : d.simSamplerCoins = d'.simSamplerCoins)
    (h2 : d.simCodeCoins = d'.simCodeCoins) (h3 : d.ownCoins = d'.ownCoins) :
    coupledOf RP E ctx C d = coupledOf RP E ctx C d' := by
  unfold coupledOf
  rw [pscheduled_sim_congr RP E d d' hf h1 h2 h3]

theorem coupledOf_oracle (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (H : Q → A) : coupledOf RP E ctx C { d with oracle := H } = coupledOf RP E ctx C d :=
  coupledOf_congr RP E ctx C _ _ rfl rfl rfl rfl

end Coupled

/-! ## 8. Counting and tables of `cjour emitC` -/
section Count

def umCount (g : CSeg) : List (Entry Public Request Publication Q A Ctx × Option Nat) → Nat
  | [] => 0
  | (.read o _ _, none) :: M => (if (segOf o).toSeg = g then 1 else 0) + umCount g M
  | (.read _ _ _, some _) :: M => umCount g M
  | (.event _, _) :: M => umCount g M

def subEvM : List (Entry Public Request Publication Q A Ctx × Option Nat) → Nat
  | [] => 0
  | (.read _ _ _, _) :: M => subEvM M
  | (.event e, _) :: M => (if isSub e then 1 else 0) + subEvM M

/-- Number of submission events in a log. -/
def subEvents : List (Entry Public Request Publication Q A Ctx) → Nat
  | [] => 0
  | .read _ _ _ :: l => subEvents l
  | .event e :: l => (if isSub e then 1 else 0) + subEvents l

theorem subEvM_eq (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    subEvM M = subEvents (M.map Prod.fst) := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    obtain ⟨e, k⟩ := x
    cases e <;> simp [subEvM, subEvents, ih]

theorem segCount_append (g : CSeg) (L1 L2 : List (CEntry Publication Q A)) :
    segCount g (L1 ++ L2) = segCount g L1 + segCount g L2 := by
  induction L1 with
  | nil => simp [segCount]
  | cons x L1 ih => cases x <;> simp [segCount, ih, Nat.add_assoc]

theorem subCount_append (L1 L2 : List (CEntry Publication Q A)) :
    subCount (L1 ++ L2) = subCount L1 + subCount L2 := by
  induction L1 with
  | nil => simp [subCount]
  | cons x L1 ih => cases x <;> simp [subCount, ih, Nat.add_assoc]

theorem segCount_map_ver_self (cur : List (Q × A)) :
    segCount CSeg.verifier (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)) =
      cur.length := by
  induction cur with
  | nil => rfl
  | cons z cur ih =>
    simp [segCount, ih, Nat.add_comm]

theorem segCount_map_ver_ne {g : CSeg} (hg : g ≠ CSeg.verifier) (cur : List (Q × A)) :
    segCount g (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)) = 0 := by
  induction cur with
  | nil => rfl
  | cons z cur ih => simp only [List.map_cons, segCount, ih, if_neg (Ne.symm hg)]

theorem subCount_map_ver (cur : List (Q × A)) :
    subCount (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)) = 0 := by
  induction cur with
  | nil => rfl
  | cons z cur ih => simp only [List.map_cons, subCount, ih]

theorem segCount_emitC_self (pub : Publication) (v : Bool) (cur : List (Q × A)) :
    segCount CSeg.verifier (emitC pub v cur) = cur.length := by
  simp only [emitC, segCount_append, segCount_map_ver_self, segCount, Nat.add_zero]

theorem segCount_emitC_ne {g : CSeg} (hg : g ≠ CSeg.verifier) (pub : Publication) (v : Bool) (cur : List (Q × A)) :
    segCount g (emitC pub v cur) = 0 := by
  simp only [emitC, segCount_append, segCount_map_ver_ne hg, segCount, Nat.add_zero]

theorem subCount_emitC (pub : Publication) (v : Bool) (cur : List (Q × A)) :
    subCount (emitC pub v cur) = 1 := by
  simp only [emitC, subCount_append, subCount_map_ver, subCount, Nat.zero_add]

theorem segCount_cpEv {g : CSeg} (hg : g ≠ CSeg.verifier) (ev : Event Public Request Publication Ctx)
    (h : List Nat) (cur : List (Q × A)) : segCount g (cpEv emitC ev h cur).1 = 0 := by
  cases ev
  case submitted j pub v =>
    simp only [cpEv]
    split
    · rfl
    · exact segCount_emitC_ne hg pub v cur
  all_goals rfl

theorem cpEv_ver (ev : Event Public Request Publication Ctx) (h : List Nat) (cur : List (Q × A)) :
    segCount CSeg.verifier (cpEv (emitC (Publication := Publication)) ev h cur).1 +
      (cpEv (emitC (Publication := Publication)) ev h cur).2.length ≤ cur.length := by
  cases ev
  case submitted j pub v =>
    simp only [cpEv, List.length_nil, Nat.add_zero]
    split
    · exact Nat.zero_le _
    · exact le_of_eq (segCount_emitC_self pub v cur)
  all_goals simp [cpEv, segCount]

theorem subCount_cpEv (ev : Event Public Request Publication Ctx) (h : List Nat) (cur : List (Q × A)) :
    subCount (cpEv (emitC (Publication := Publication)) ev h cur).1 ≤ if isSub ev then 1 else 0 := by
  cases ev
  case submitted j pub v =>
    simp only [cpEv, isSub, ↓reduceIte]
    split
    · exact Nat.zero_le _
    · exact le_of_eq (subCount_emitC pub v cur)
  all_goals simp [cpEv, subCount, isSub]

theorem cjour_seg (g : CSeg) (hg : g ≠ CSeg.verifier)
    (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    ∀ (h : List Nat) (cur : List (Q × A)), segCount g (cjour emitC M h cur).1 = umCount g M := by
  induction M with
  | nil => intro h cur; rfl
  | cons x M ih =>
    intro h cur
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none => simp only [cjour, umCount, segCount, ih]
      | some k => simp only [cjour, umCount]; exact ih _ _
    | event ev => simp only [cjour, umCount, segCount_append, segCount_cpEv hg, ih, Nat.zero_add]

theorem cjour_ver (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    ∀ (h : List Nat) (cur : List (Q × A)),
      segCount CSeg.verifier (cjour emitC M h cur).1 + (cjour emitC M h cur).2.2.length ≤
        cur.length + umCount CSeg.iv M := by
  induction M with
  | nil => intro h cur; simp [cjour, segCount, umCount]
  | cons x M ih =>
    intro h cur
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none =>
        have h1 := ih h (pushVer o q a cur)
        rw [pushVer_len] at h1
        simp only [cjour, umCount, segCount, if_neg (toSeg_ne_ver (segOf o))]
        omega
      | some k => simp only [cjour, umCount]; exact ih _ _
    | event ev =>
      have h1 := ih h (cpEv emitC ev h cur).2
      have h2 := cpEv_ver ev h cur
      simp only [cjour, umCount, segCount_append]
      omega

theorem cjour_sub (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    ∀ (h : List Nat) (cur : List (Q × A)), subCount (cjour emitC M h cur).1 ≤ subEvM M := by
  induction M with
  | nil => intro h cur; exact Nat.le_refl _
  | cons x M ih =>
    intro h cur
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none => simp only [cjour, subEvM, subCount]; exact ih _ _
      | some k => simp only [cjour, subEvM]; exact ih _ _
    | event ev =>
      have h1 := ih h (cpEv emitC ev h cur).2
      have h2 := subCount_cpEv ev h cur
      simp only [cjour, subEvM, subCount_append]
      omega

@[simp] theorem ctable_nil : ctable ([] : List (CEntry Publication Q A)) = [] := rfl
theorem ctable_cons_read (g : CSeg) (q : Q) (a : A) (L : List (CEntry Publication Q A)) :
    ctable (.read g q a :: L) = (q, a) :: ctable L := rfl
theorem ctable_cons_sub (pub : Publication) (v : Bool) (L : List (CEntry Publication Q A)) :
    ctable (.submitted pub v :: L) = ctable L := rfl
theorem ctable_append (L1 L2 : List (CEntry Publication Q A)) : ctable (L1 ++ L2) = ctable L1 ++ ctable L2 := by
  unfold ctable; exact List.filterMap_append
theorem ctable_map_ver (cur : List (Q × A)) :
    ctable (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)) = cur := by
  induction cur with
  | nil => rfl
  | cons z cur ih => rw [List.map_cons, ctable_cons_read, ih]
theorem ctable_emitC (pub : Publication) (v : Bool) (cur : List (Q × A)) : ctable (emitC pub v cur) = cur := by
  simp only [emitC, ctable_append, ctable_map_ver, ctable_cons_sub, ctable_nil, List.append_nil]

theorem pfTable_nil : pfTable ([] : List (Entry Public Request Publication Q A Ctx × Option Nat)) = [] := rfl
theorem pfTable_cons_none (o : Origin) (q : Q) (a : A)
    (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    pfTable ((Entry.read o q a, none) :: M) = (q, a) :: pfTable M := rfl
theorem pfTable_cons_some (o : Origin) (q : Q) (a : A) (k : Nat)
    (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    pfTable ((Entry.read o q a, some k) :: M) = pfTable M := rfl
theorem pfTable_cons_event (e : Event Public Request Publication Ctx) (k : Option Nat)
    (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    pfTable ((Entry.event e, k) :: M) = pfTable M := by
  cases k <;> rfl
theorem pfTable_append (M1 M2 : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    pfTable (M1 ++ M2) = pfTable M1 ++ pfTable M2 := by
  unfold pfTable; exact List.filterMap_append

theorem cpEv_tab (ev : Event Public Request Publication Ctx) (h : List Nat) (cur : List (Q × A)) :
    cpEv (emitC (Publication := Publication)) ev h cur = ([], cur) ∨
      ((∀ z ∈ ctable (cpEv (emitC (Publication := Publication)) ev h cur).1, z ∈ cur) ∧
        (cpEv (emitC (Publication := Publication)) ev h cur).2 = []) := by
  cases ev
  case submitted j pub v =>
    refine Or.inr ⟨?_, rfl⟩
    intro z hz
    simp only [cpEv] at hz
    split at hz
    · simp at hz
    · rw [ctable_emitC] at hz; exact hz
  all_goals exact Or.inl rfl

/-- The coupled table, read off the journal: every coupled read is an
unpatched read of the journal (or a buffered copy of one), and every
unpatched read of the journal is a coupled read. -/
theorem cjour_tab (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    ∀ (h : List Nat) (cur : List (Q × A)),
      (∀ z ∈ ctable (cjour emitC M h cur).1, z ∈ pfTable M ∨ z ∈ cur) ∧
      (∀ z ∈ (cjour emitC M h cur).2.2, z ∈ pfTable M ∨ z ∈ cur) ∧
      (∀ z ∈ pfTable M, z ∈ ctable (cjour emitC M h cur).1) := by
  induction M with
  | nil =>
    intro h cur
    refine ⟨fun z hz => by simp [cjour] at hz, fun z hz => Or.inr hz, fun z hz => by simp [pfTable_nil] at hz⟩
  | cons x M ih =>
    intro h cur
    obtain ⟨e, k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none =>
        obtain ⟨i1, i2, i3⟩ := ih h (pushVer o q a cur)
        simp only [cjour, ctable_cons_read, pfTable_cons_none, List.mem_cons]
        refine ⟨?_, ?_, ?_⟩
        · rintro z (rfl | hz)
          · exact Or.inl (Or.inl rfl)
          · rcases i1 z hz with h1 | h1
            · exact Or.inl (Or.inr h1)
            · rcases pushVer_mem o q a cur z h1 with h2 | h2
              · exact Or.inr h2
              · exact Or.inl (Or.inl h2)
        · intro z hz
          rcases i2 z hz with h1 | h1
          · exact Or.inl (Or.inr h1)
          · rcases pushVer_mem o q a cur z h1 with h2 | h2
            · exact Or.inr h2
            · exact Or.inl (Or.inl h2)
        · rintro z (rfl | hz)
          · exact Or.inl rfl
          · exact Or.inr (i3 z hz)
      | some k =>
        simp only [cjour, pfTable_cons_some]
        exact ih _ _
    | event ev =>
      simp only [cjour, pfTable_cons_event, ctable_append]
      rcases cpEv_tab ev h cur with hc | ⟨hc1, hc2⟩
      · simp only [hc, ctable_nil, List.nil_append]
        exact ih h cur
      · obtain ⟨i1, i2, i3⟩ := ih h []
        rw [hc2]
        refine ⟨?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact Or.inr (hc1 z hz)
          · rcases i1 z hz with h1 | h1
            · exact Or.inl h1
            · simp at h1
        · intro z hz
          rcases i2 z hz with h1 | h1
          · exact Or.inl h1
          · simp at h1
        · intro z hz
          exact List.mem_append_right _ (i3 z hz)

end Count

/-! ## 9. Tables with one answer per address -/
section Lookup
variable [DecidableEq Q]

theorem tableLookup_graph (H : Q → A) : ∀ (T : List (Q × A)), (∀ z ∈ T, z.2 = H z.1) → ∀ q,
    tableLookup T q = if q ∈ T.map Prod.fst then some (H q) else none
  | [], _, q => by simp [tableLookup]
  | z :: T, hg, q => by
    have ih := tableLookup_graph H T (fun w hw => hg w (List.mem_cons_of_mem _ hw)) q
    have hz2 : z.2 = H z.1 := hg z (by simp)
    by_cases hz : z.1 = q
    · have e1 : tableLookup (z :: T) q = some z.2 := by simp [tableLookup, List.find?_cons, hz]
      rw [e1, if_pos (show q ∈ (z :: T).map Prod.fst by simp [hz]), hz2, hz]
    · have e1 : tableLookup (z :: T) q = tableLookup T q := by simp [tableLookup, List.find?_cons, hz]
      rw [e1, ih]
      have hm : (q ∈ (z :: T).map Prod.fst) ↔ q ∈ T.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons]
        exact ⟨fun h => h.resolve_left (fun e => hz e.symm), Or.inr⟩
      by_cases hq : q ∈ T.map Prod.fst
      · rw [if_pos hq, if_pos (hm.2 hq)]
      · rw [if_neg hq, if_neg (fun h => hq (hm.1 h))]

/-- Two tables with the same pairs, one answer per address: same lookup. -/
theorem lookup_eq (H : Q → A) (T1 T2 : List (Q × A)) (hg : ∀ z ∈ T2, z.2 = H z.1)
    (h12 : ∀ z ∈ T1, z ∈ T2) (h21 : ∀ z ∈ T2, z ∈ T1) (q : Q) :
    tableLookup T1 q = tableLookup T2 q := by
  rw [tableLookup_graph H T1 (fun z hz => hg z (h12 z hz)), tableLookup_graph H T2 hg]
  have hm : q ∈ T1.map Prod.fst ↔ q ∈ T2.map Prod.fst := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, h12 z hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, h21 z hz, rfl⟩
  by_cases hq : q ∈ T2.map Prod.fst
  · rw [if_pos (hm.2 hq), if_pos hq]
  · rw [if_neg (fun h => hq (hm.1 h)), if_neg hq]

theorem split_at {α : Type} : ∀ (l : List α) (n : Nat) (y : α), l[n]? = some y → l = l.take n ++ y :: l.drop (n+1)
  | [], n, y, h => by simp at h
  | x :: l, 0, y, h => by simp at h; subst h; rfl
  | x :: l, n+1, y, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (split_at l n y h)

theorem take_succ_some {α : Type} (l : List α) (n : Nat) (y : α) (h : l[n]? = some y) :
    l.take (n+1) = l.take n ++ [y] := by
  rw [List.take_succ, h]; rfl

theorem take_mid {α : Type} (l2 : List α) (y : α) : ∀ l1 : List α, (l1 ++ y :: l2).take (l1.length + 1) = l1 ++ [y]
  | [] => by simp
  | x :: l1 => by simp [take_mid l2 y l1]

theorem getElem?_mid {α : Type} (l1 l2 : List α) (y : α) : (l1 ++ y :: l2)[l1.length]? = some y := by
  simp

theorem marked_get (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (pos : Nat)
    (e : Entry Public Request Publication Q A Ctx) (h : (entries J)[pos]? = some e) :
    ∃ k, (marked J)[pos]? = some (e, k) := by
  rw [← marked_fst J, List.getElem?_map] at h
  cases hm : (marked J)[pos]? with
  | none => rw [hm] at h; simp at h
  | some y =>
    rw [hm] at h
    obtain ⟨e', k⟩ := y
    simp at h
    subst h
    exact ⟨k, rfl⟩

/-- The submission statement on an arbitrary marked journal. -/
theorem cjour_submission (H : Q → A) (M : List (Entry Public Request Publication Q A Ctx × Option Nat))
    (pos j : Nat) (pub : Publication) (v : Bool) (k : Option Nat)
    (hk : M[pos]? = some (Entry.event (.submitted j pub v), k))
    (hgraph : ∀ z ∈ pfTable M, z.2 = H z.1)
    (hnohit : ¬ ∃ q a k', (Entry.read (.verifier j) q a, some k') ∈ M) :
    ∃ pos', ((cjour emitC M [] []).1)[pos']? = some (.submitted pub v) ∧
      ∀ q, tableLookup (ctable (((cjour emitC M [] []).1).take (pos'+1))) q =
        tableLookup (pfTable (M.take (pos+1))) q := by
  have hs := split_at M pos _ hk
  rw [take_succ_some M pos _ hk]
  have hpref : ∀ z ∈ pfTable (M.take pos), z.2 = H z.1 := by
    intro z hz
    apply hgraph
    rw [hs, pfTable_append]
    exact List.mem_append_left _ hz
  generalize M.take pos = M1 at hs hpref ⊢
  generalize M.drop (pos+1) = M2 at hs
  subst hs
  have hj : j ∉ (cjour emitC M1 [] []).2.1 := by
    intro hm
    rcases hits_sub emitC M1 [] [] j hm with h1 | ⟨q, a, k', h1⟩
    · simp at h1
    · exact hnohit ⟨q, a, k', List.mem_append_left _ h1⟩
  have ht := cjour_tab M1 [] []
  rw [cjour_append, pfTable_append, pfTable_cons_event, pfTable_nil, List.append_nil]
  generalize cjour emitC M1 [] [] = c0 at hj ht ⊢
  obtain ⟨out, h1, cur1⟩ := c0
  dsimp only at hj ht ⊢
  simp only [cjour, cpEv, hj, ↓reduceIte]
  generalize (cjour emitC M2 h1 []).1 = R
  have hr : out ++ (emitC pub v cur1 ++ R) =
      (out ++ cur1.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)) ++
        (CEntry.submitted pub v :: R) := by
    simp [emitC]
  obtain ⟨t1, t2, t3⟩ := ht
  refine ⟨(out ++ cur1.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Q A)).length, ?_, ?_⟩
  · rw [hr]; exact getElem?_mid _ _ _
  · intro q
    rw [hr, take_mid, ctable_append, ctable_append, ctable_map_ver, ctable_cons_sub, ctable_nil, List.append_nil]
    apply lookup_eq H _ _ hpref
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact (t1 z hz).resolve_right (by simp)
      · exact (t2 z hz).resolve_right (by simp)
    · intro z hz
      exact List.mem_append_left _ (t3 z hz)

end Lookup

/-! ## 10. The coupling theorems on the programmed simulated run -/
section Main
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- TARGET 1 (submissions and tables). Every submission of the programmed
simulated run whose verifier read no patched point (`¬ VerifierMeetsPatch`)
appears in the coupled run with the SAME verdict `v`, and the coupled table up
to it has the same first answer at every address as the patch-free table at
that submission. No `SimulatorMeetsPatch` or `ProgrammingFailure` exclusion is
needed. -/
theorem coupled_submission (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (pos j : Nat) (pub : Publication) (v : Bool)
    (hat : (entries (simJournal RP E ctx C d))[pos]? = some (.event (.submitted j pub v)))
    (hnv : ¬ VerifierMeetsPatch (simJournal RP E ctx C d) j) :
    ∃ pos', ((coupledOf RP E ctx C d).run E.verify d.oracle)[pos']? = some (.submitted pub v) ∧
      ∀ q, tableLookup (ctable (((coupledOf RP E ctx C d).run E.verify d.oracle).take (pos'+1))) q =
        tableLookup (pfTbl (simJournal RP E ctx C d) (pos+1)) q := by
  obtain ⟨k, hk⟩ := marked_get _ pos _ hat
  rw [coupled_log]
  exact cjour_submission d.oracle (marked (simJournal RP E ctx C d)) pos j pub v k hk
    (pfTable_graph d.oracle (pscheduled RP E (fun _ => .simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0)
      OracleState.empty)
    (fun ⟨q, a, k', hm⟩ => hnv ⟨q, k', marked_aux d.oracle
      (pscheduled RP E (fun _ => .simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0)
      OracleState.empty (.verifier j) q a k' hm⟩)

/-- TARGET 1 (read bound, term by term, exact). Segments of the coupled run
against the programmed simulated journal; `umCount g` counts the journal's
reads NOT answered from a patch whose origin has segment `g`. There is no
patch-count term. -/
theorem coupled_reads (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    segCount .caller ((coupledOf RP E ctx C d).run E.verify d.oracle) =
        umCount .caller (marked (simJournal RP E ctx C d)) ∧
      segCount .sim ((coupledOf RP E ctx C d).run E.verify d.oracle) =
        umCount .sim (marked (simJournal RP E ctx C d)) ∧
      segCount .iv ((coupledOf RP E ctx C d).run E.verify d.oracle) =
        umCount .iv (marked (simJournal RP E ctx C d)) ∧
      segCount .verifier ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤
        umCount .iv (marked (simJournal RP E ctx C d)) ∧
      subCount ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤ subEvents (entries (simJournal RP E ctx C d)) := by
  rw [coupled_log]
  refine ⟨cjour_seg _ (by decide) _ _ _, cjour_seg _ (by decide) _ _ _, cjour_seg _ (by decide) _ _ _, ?_, ?_⟩
  · have h1 := cjour_ver (marked (simJournal RP E ctx C d)) [] []
    simp only [List.length_nil, Nat.zero_add] at h1
    omega
  · rw [← marked_fst, ← subEvM_eq]
    exact cjour_sub _ _ _

end Main

section ReadsFrom

theorem readsFrom_cons_read (o : Origin) (q : Q) (a : A) (l : List (Entry Public Request Publication Q A Ctx))
    (t : Origin → Bool) : readsFrom (Entry.read o q a :: l) t = (if t o = true then 1 else 0) + readsFrom l t := by
  by_cases h : t o = true
  · simp [readsFrom, List.filter_cons, h, Nat.add_comm]
  · simp [readsFrom, List.filter_cons, h]

theorem readsFrom_cons_event (e : Event Public Request Publication Ctx) (l : List (Entry Public Request Publication Q A Ctx))
    (t : Origin → Bool) : readsFrom (Entry.event e :: l) t = readsFrom l t := by
  simp [readsFrom, List.filter_cons]

theorem umCount_le (g : CSeg) : ∀ M : List (Entry Public Request Publication Q A Ctx × Option Nat),
    umCount g M ≤ readsFrom (M.map Prod.fst) (fun o => decide ((segOf o).toSeg = g))
  | [] => Nat.le_refl _
  | (.read o q a, none) :: M => by
    have ih := umCount_le g M
    rw [List.map_cons, readsFrom_cons_read]
    by_cases hg : (segOf o).toSeg = g <;> simp [umCount, hg] <;> omega
  | (.read o q a, some _) :: M => by
    have ih := umCount_le g M
    rw [List.map_cons, readsFrom_cons_read]
    simp only [umCount]
    omega
  | (.event e, _) :: M => by
    have ih := umCount_le g M
    rw [List.map_cons, readsFrom_cons_event]
    exact ih

theorem caller_test : (fun o => decide ((segOf o).toSeg = CSeg.caller)) = callerOrigin := by
  funext o; cases o <;> rfl
theorem sim_test : (fun o => decide ((segOf o).toSeg = CSeg.sim)) = simSide := by
  funext o; cases o <;> rfl
theorem iv_test : (fun o => decide ((segOf o).toSeg = CSeg.iv)) = verOrigin := by
  funext o; cases o <;> rfl

theorem umCount_le_entries (g : CSeg) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    umCount g (marked J) ≤ readsFrom (entries J) (fun o => decide ((segOf o).toSeg = g)) := by
  have h := umCount_le g (marked J)
  rwa [marked_fst] at h

end ReadsFrom

section MainLe
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- The read bound against the interface's own read counters. -/
theorem coupled_reads_le (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    segCount .caller ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤
        readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ∧
      segCount .sim ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤
        readsFrom (entries (simJournal RP E ctx C d)) simSide ∧
      segCount .iv ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤
        readsFrom (entries (simJournal RP E ctx C d)) verOrigin ∧
      segCount .verifier ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤
        readsFrom (entries (simJournal RP E ctx C d)) verOrigin ∧
      subCount ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤ subEvents (entries (simJournal RP E ctx C d)) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := coupled_reads RP E ctx C d
  have u1 := umCount_le_entries CSeg.caller (simJournal RP E ctx C d)
  have u2 := umCount_le_entries CSeg.sim (simJournal RP E ctx C d)
  have u3 := umCount_le_entries CSeg.iv (simJournal RP E ctx C d)
  rw [caller_test] at u1
  rw [sim_test] at u2
  rw [iv_test] at u3
  exact ⟨by omega, by omega, by omega, by omega, r5⟩

end MainLe

/-! ## 11. TARGET 2: the patch-free branch from a call-free soundness premise -/
section Target2

/-- Accepted submission whose extraction from the run's table fails. No
freshness clause (soundness has none). -/
def CFail (stmt : Publication → Public) (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (CEntry Publication Q A)) : Prop :=
  ∃ pos pub, L[pos]? = some (.submitted pub true) ∧
    ¬ ∃ w, extract (ctable (L.take (pos+1))) pub = some w ∧ Rel (stmt pub) w

/-- The interface-level soundness premise (soundness lane). For every
call-free segment-marked program whose runs make, on EVERY oracle, at most `Qn`
caller-plus-simulator reads, at most `I` internal-verification reads and at most
`k` submissions, the oracle-law mass of an accepted submission with failed
extraction is at most `K Qn I k`; `K` is monotone. -/
noncomputable def CallFreeExtractionBound (verify : Publication → Program Q A Bool) (stmt : Publication → Public)
    (Rel : Public → W' → Prop) (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : Law (Q → A)) (K : Nat → Nat → Nat → ℚ) : Prop :=
  (∀ a a' b b' c c', a ≤ a' → b ≤ b' → c ≤ c' → K a b c ≤ K a' b' c') ∧
  ∀ (P : CProg Publication Q A) (Qn I k : Nat),
    (∀ H, segCount .caller (P.run verify H) + segCount .sim (P.run verify H) ≤ Qn ∧
      segCount .iv (P.run verify H) ≤ I ∧ subCount (P.run verify H) ≤ k) →
    olaw.mass (fun H => CFail stmt Rel extract (P.run verify H)) ≤ K Qn I k

/-- THE INDEPENDENCE HYPOTHESIS: resampling the oracle of a draw from `olaw`,
independently of everything else, leaves the draw law unchanged; i.e. the
oracle is independent of family and all coins and has law `olaw`. -/
noncomputable def OracleResample (law : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A)) : Prop :=
  ∀ ev : Draw Secrets Q A Seed → Prop,
    law.mass ev = (law.weights.map fun z => z.2 * olaw.mass (fun H => ev { z.1 with oracle := H })).sum

theorem wsum_le {T : Type} (B : ℚ) : ∀ (l : List (T × ℚ)) (f : T → ℚ), (∀ z ∈ l, 0 ≤ z.2) →
    (∀ z ∈ l, f z.1 ≤ B) → (l.map fun z => z.2 * f z.1).sum ≤ (l.map Prod.snd).sum * B
  | [], _, _, _ => by simp
  | z :: l, f, h0, h1 => by
    have ih := wsum_le B l f (fun w hw => h0 w (List.mem_cons_of_mem _ hw)) (fun w hw => h1 w (List.mem_cons_of_mem _ hw))
    have h2 : z.2 * f z.1 ≤ z.2 * B := mul_le_mul_of_nonneg_left (h1 z (by simp)) (h0 z (by simp))
    simp only [List.map_cons, List.sum_cons, add_mul]
    linarith

theorem mass_le_of_resample (law : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A))
    (hI : OracleResample law olaw) (ev : Draw Secrets Q A Seed → Prop) (B : ℚ)
    (h : ∀ d : Draw Secrets Q A Seed, olaw.mass (fun H => ev { d with oracle := H }) ≤ B) :
    law.mass ev ≤ B := by
  rw [hI ev]
  have h1 := wsum_le B law.weights (fun d : Draw Secrets Q A Seed => olaw.mass (fun H => ev { d with oracle := H })) law.nonnegative
    (fun z _ => h z.1)
  rw [law.normalized, one_mul] at h1
  exact h1

theorem mass_le_one {T : Type} (law : Law T) (ev : T → Prop) : law.mass ev ≤ 1 := by
  have h := mass_mono law ev (fun _ => True) (fun _ _ => trivial)
  have e : law.mass (fun _ => True) = 1 := by
    have hn := law.normalized
    unfold Law.mass
    rw [← hn]
    congr 1
    apply List.map_congr_left
    intro z _
    exact if_pos trivial
  linarith

/-- Satisfiability: the premise holds with `K = 1` (so it is not contradictory);
it is a real constraint only for `K < 1`. -/
theorem callFreeExtractionBound_one (verify : Publication → Program Q A Bool) (stmt : Publication → Public)
    (Rel : Public → W' → Prop) (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : Law (Q → A)) : CallFreeExtractionBound verify stmt Rel extract olaw (fun _ _ _ => 1) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => le_refl _, fun _ _ _ _ _ => mass_le_one olaw _⟩

variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (V : PublicParser Public Statement Nullifier)
variable (ctx : Ctx) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))

/-- Branch 1 implies the call-free failure of the coupled run (freshness is
dropped; nothing else is used). -/
theorem pf_cfail (hL : LookupDetermined extract) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (h : PatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) :
    CFail RP.base.publicationStatement Rel extract ((coupledOf RP E ctx C d).run E.verify d.oracle) := by
  obtain ⟨pos, j, pub, ⟨hat, _, _, _, _, hno⟩, hnv, _, _⟩ := h
  obtain ⟨pos', hp', hlook⟩ := coupled_submission RP E ctx C d pos j pub true hat hnv
  refine ⟨pos', pub, hp', fun ⟨w, hw, hr⟩ => hno ⟨w, ?_, hr⟩⟩
  rw [← hL _ _ pub hlook]
  exact hw

/-- TARGET 2. -/
theorem patchFreeFailure_le (law : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A)) (K : Nat → Nat → Nat → ℚ)
    (hK : CallFreeExtractionBound E.verify RP.base.publicationStatement Rel extract olaw K)
    (hL : LookupDetermined extract) (hI : OracleResample law olaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (Qh S I k : Nat)
    (hb : ∀ d, readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C d)) ≤ k) :
    law.mass (fun d => PatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ K (Qh + S) I k := by
  apply mass_le_of_resample law olaw hI
  intro d
  calc olaw.mass (fun H => PatchFreeFailure RP V Rel extract (simJournal RP E ctx C { d with oracle := H }))
      ≤ olaw.mass (fun H => CFail RP.base.publicationStatement Rel extract
          ((coupledOf RP E ctx C d).run E.verify H)) := by
        apply mass_mono
        intro H hpf
        have h1 := pf_cfail RP E V ctx Rel extract hL C { d with oracle := H } hpf
        rw [coupledOf_oracle] at h1
        exact h1
    _ ≤ K (Qh + S) I k := by
        apply hK.2
        intro H
        obtain ⟨r1, r2, r3, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
        obtain ⟨b1, b2, b3, b4⟩ := hb { d with oracle := H }
        rw [coupledOf_oracle] at r1 r2 r3 r5
        dsimp only at r1 r2 r3 r5
        exact ⟨by omega, by omega, by omega⟩

/-- TARGET 2 with the arguments read off the budget: `Q_H = b.work`,
simulator reads at most `s` per reached call (`b.calls * s`), `k = b.submissions`. -/
theorem patchFreeFailure_le_budget (law : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A))
    (K : Nat → Nat → Nat → ℚ)
    (hK : CallFreeExtractionBound E.verify RP.base.publicationStatement Rel extract olaw K)
    (hL : LookupDetermined extract) (hI : OracleResample law olaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (b : Budget) (s I : Nat)
    (hb : ∀ d, Budgeted b (entries (simJournal RP E ctx C d)))
    (hs : ∀ d, readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ b.calls * s)
    (hv : ∀ d, readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I)
    (hk : ∀ d, subEvents (entries (simJournal RP E ctx C d)) ≤ b.submissions) :
    law.mass (fun d => PatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) ≤
      K (b.work + b.calls * s) I b.submissions :=
  patchFreeFailure_le RP E V ctx Rel extract law olaw K hK hL hI C b.work (b.calls * s) I b.submissions
    (fun d => ⟨(hb d).1, hs d, hv d, hk d⟩)

end Target2

/-! ## 12. Expressibility: the forgetful `Campaign` and the stated obligation -/
section Express

/-- The log of the forgetful campaign: every own read becomes a requester read,
verifier reads and submissions get the running submission ordinal. -/
def relab : Nat → List (CEntry Publication Q A) → List (Entry Public Request Publication Q A Ctx)
  | _, [] => []
  | j, .read .caller q a :: L => .read .requester q a :: relab j L
  | j, .read .sim q a :: L => .read .requester q a :: relab j L
  | j, .read .iv q a :: L => .read .requester q a :: relab j L
  | j, .read .verifier q a :: L => .read (.verifier j) q a :: relab j L
  | j, .submitted pub v :: L => .event (.submitted j pub v) :: relab (j+1) L

theorem relab_ver_append (j : Nat) (cur : List (Q × A)) (L : List (CEntry Publication Q A)) :
    relab (Public := Public) (Request := Request) (Ctx := Ctx) j
        (cur.map (fun z => CEntry.read .verifier z.1 z.2) ++ L) =
      cur.map (fun z => Entry.read (.verifier j) z.1 z.2) ++ relab j L := by
  induction cur with
  | nil => rfl
  | cons z cur ih => simp only [List.map_cons, List.cons_append, relab, ih]

theorem external_run (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (H : Q → A) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore),
      ((external P o p st ss).run H).1.1 = (progRun H p).1 ∧
        ((external P o p st ss).run H).2 = (progRun H p).2.map (fun z => Entry.read o z.1 z.2) := by
  induction p with
  | done r => intro st ss; exact ⟨rfl, rfl⟩
  | ask q next ih =>
    intro st ss
    obtain ⟨h1, h2⟩ := ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)
    simp only [external, Trace.run, progRun, List.map_cons, h1, h2, and_self]

theorem game_toCampaign (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (H : Q → A)
    (Pr : CProg Publication Q A) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      ((game P E .real d (Pr.toCampaign) c st ss i j o).run H).2 = relab j (Pr.run E.verify H) := by
  induction Pr with
  | stop => intro c st ss i j o; rfl
  | ask g q next ih =>
    intro c st ss i j o
    simp only [CProg.toCampaign, game, Trace.run, CProg.run, ih]
    cases g <;> rfl
  | submit pub next ih =>
    intro c st ss i j o
    obtain ⟨h1, h2⟩ := external_run P (.verifier j) H (E.verify pub) st ss
    simp only [CProg.toCampaign, game, run_bind, external, Trace.bind, Trace.run, CProg.run, List.nil_append]
    rw [h2, h1, ih, relab_ver_append]
    rfl

theorem relab_take (L : List (CEntry Publication Q A)) : ∀ (j n : Nat),
    (relab (Public := Public) (Request := Request) (Ctx := Ctx) j L).take n = relab j (L.take n) := by
  induction L with
  | nil => intro j n; simp [relab]
  | cons x L ih =>
    intro j n
    cases n with
    | zero => simp [relab]
    | succ n =>
      cases x with
      | read g q a => cases g <;> simp [relab, ih]
      | submitted pub v => simp [relab, ih]

theorem oracleTable_relab (L : List (CEntry Publication Q A)) : ∀ j : Nat,
    oracleTable (relab (Public := Public) (Request := Request) (Ctx := Ctx) j L) = ctable L := by
  induction L with
  | nil => intro j; rfl
  | cons x L ih =>
    intro j
    cases x with
    | read g q a => cases g <;> simp only [relab, oracleTable, List.filterMap_cons, ctable] at ih ⊢ <;> rw [ih]
    | submitted pub v => simp only [relab, oracleTable, List.filterMap_cons, ctable] at ih ⊢; rw [ih]

theorem relab_get (L : List (CEntry Publication Q A)) : ∀ (j n : Nat) (pub : Publication) (v : Bool),
    L[n]? = some (.submitted pub v) →
      ∃ j', (relab (Public := Public) (Request := Request) (Ctx := Ctx) j L)[n]? =
        some (.event (.submitted j' pub v)) := by
  induction L with
  | nil => intro j n pub v h; simp at h
  | cons x L ih =>
    intro j n pub v h
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨j, rfl⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      cases x with
      | read g q a =>
        obtain ⟨j', hj⟩ := ih j n pub v h
        cases g <;> exact ⟨j', by simpa [relab] using hj⟩
      | submitted p w =>
        obtain ⟨j', hj⟩ := ih (j+1) n pub v h
        exact ⟨j', by simpa [relab] using hj⟩

theorem readsFrom_relab_caller (L : List (CEntry Publication Q A)) : ∀ j : Nat,
    readsFrom (relab (Public := Public) (Request := Request) (Ctx := Ctx) j L) callerOrigin =
      segCount .caller L + segCount .sim L + segCount .iv L := by
  induction L with
  | nil => intro j; rfl
  | cons x L ih =>
    intro j
    cases x with
    | read g q a =>
      cases g <;> simp [relab, readsFrom_cons_read, segCount, callerOrigin, ih] <;> omega
    | submitted pub v => simp [relab, readsFrom_cons_event, segCount, ih]

theorem readsFrom_relab_ver (L : List (CEntry Publication Q A)) : ∀ j : Nat,
    readsFrom (relab (Public := Public) (Request := Request) (Ctx := Ctx) j L) verOrigin =
      segCount .verifier L := by
  induction L with
  | nil => intro j; rfl
  | cons x L ih =>
    intro j
    cases x with
    | read g q a => cases g <;> simp [relab, readsFrom_cons_read, segCount, verOrigin, ih]
    | submitted pub v => simp [relab, readsFrom_cons_event, segCount, ih]

/-! No honest-phase origin in the programmed simulated run, so the
simulator-side read count equals `simOrigin`'s. -/
def honestOrigin : Origin → Bool
  | .requester => false
  | .ownProver _ => false
  | .verifier _ => false
  | .sampler _ => true
  | .code _ => true
  | .simulator _ _ => false

def NH {R : Type} : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read o _ next => honestOrigin o = false ∧ ∀ a, NH (next a)
  | .mark _ next => NH next
  | .program _ _ next => NH next

theorem NH_read_iff {R : Type} (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx R) :
    NH (PTrace.read o q next) ↔ honestOrigin o = false ∧ ∀ a, NH (next a) := Iff.rfl

theorem NH_bind {R S : Type} (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (hT : NH T) (hf : ∀ r, NH (f r)) : NH (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih =>
    exact (NH_read_iff o q _).2 ⟨((NH_read_iff o q next).1 hT).1, fun a => ih a (((NH_read_iff o q next).1 hT).2 a)⟩
  | mark e next ih => exact ih hT
  | program i p next ih => exact ih hT

theorem NH_plift (o : Origin) (ho : honestOrigin o = false) {R : Type} (p : Program Q A R) :
    NH (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => trivial
  | ask q next ih => exact (NH_read_iff o q _).2 ⟨ho, fun a => ih a⟩

theorem NH_ext (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : honestOrigin o = false) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore), NH (embed (external P o p st ss)) := by
  induction p with
  | done r => intro st ss; trivial
  | ask q next ih => intro st ss; exact (NH_read_iff o q _).2 ⟨ho, fun a => ih a _ _⟩

theorem NH_pscheduled
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      NH (pscheduled RP E (fun _ => .simulated) d C c st ss i j o) := by
  induction C with
  | stop b => intro c st ss i j o; trivial
  | ask q next ih => intro c st ss i j o; exact (NH_read_iff _ _ _).2 ⟨rfl, fun a => ih a _ _ _ _ _ _⟩
  | call r deliver next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    refine NH_bind _ _ ?_ (fun z => ih _ _ _ _ _ _ _)
    simp only [pcheckedCall]
    show NH (PTrace.mark _ _)
    split
    · refine NH_bind _ _ ?_ (fun _ => trivial)
      simp only [simPhaseCall]
      exact NH_bind _ _ (NH_plift _ rfl _) (fun z => NH_bind _ _ (NH_plift _ rfl _) (fun w => trivial))
    · trivial
  | prove x w next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    exact NH_bind _ _ (NH_ext RP.base _ rfl _ _ _) (fun z => ih _ _ _ _ _ _ _)
  | submit code next ih =>
    intro c st ss i j o
    simp only [pscheduled]
    exact NH_bind _ _ (NH_ext RP.base _ rfl _ _ _)
      (fun z => NH_bind _ _ (NH_ext RP.base _ rfl _ _ _) (fun v => ih _ _ _ _ _ _ _))
  | advance p next ih => intro c st ss i j o; exact ih _ _ _ _ _ _

variable [DecidableEq Q]

theorem NH_entries (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) (hT : NH T) :
    ∀ s o q a, Entry.read o q a ∈ entries (T.runFrom H s).journal → honestOrigin o = false := by
  induction T with
  | done r => intro s o q a hm; simp [PTrace.runFrom] at hm
  | read o' q' next ih =>
    intro s o q a hm
    rw [runFrom_read_eq] at hm
    simp only [entries_inl, entries_append, entries_hitList, List.nil_append, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; exact ((NH_read_iff _ _ next).1 hT).1
    · exact ih _ (((NH_read_iff o' q' next).1 hT).2 _) _ o q a hm
  | mark e next ih =>
    intro s o q a hm
    simp only [PTrace.runFrom, entries_inl, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
    · exact ih hT _ o q a hm
  | program i p next ih =>
    intro s o q a hm
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] at hm
    exact ih hT _ o q a hm

omit [DecidableEq Q] in
theorem readsFrom_simSide_eq (l : List (Entry Public Request Publication Q A Ctx))
    (h : ∀ o q a, Entry.read o q a ∈ l → honestOrigin o = false) :
    readsFrom l simSide = readsFrom l simOrigin := by
  unfold readsFrom
  congr 1
  apply List.filter_congr
  intro e he
  cases e with
  | read o q a =>
    have := h o q a he
    cases o <;> simp_all [simSide, simOrigin, honestOrigin]
  | event _ => rfl

/-- THE OBLIGATION OF THE PREVIOUS RECORD, PROVED. The coupled object is the
forgetful campaign of `coupledOf`; its read bound is in fact tighter (no patch
count needed), see `coupled_reads_le`. -/
theorem couplingObligation_holds
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx) : CouplingObligation RP E ctx := by
  classical
  intro C
  refine ⟨fun f s1 s2 s3 => if h : Nonempty (Q → A) then
    (coupledOf RP E ctx C ⟨f, Classical.choice h, s1, s1, s1, s2, s3⟩).toCampaign else .stop false, ?_, ?_⟩
  · intro f s1 s2 s3
    dsimp only
    split
    · exact toCampaign_callFree _
    · trivial
  · intro d
    have hne : Nonempty (Q → A) := ⟨d.oracle⟩
    have hc : coupledOf RP E ctx C ⟨d.family, Classical.choice hne, d.simSamplerCoins, d.simSamplerCoins,
        d.simSamplerCoins, d.simCodeCoins, d.ownCoins⟩ = coupledOf RP E ctx C d :=
      coupledOf_congr RP E ctx C _ _ rfl rfl rfl rfl
    simp only [dif_pos hne, hc]
    have hlog : (execution RP.base E .real ctx (coupledOf RP E ctx C d).toCampaign d).2 =
        relab 0 ((coupledOf RP E ctx C d).run E.verify d.oracle) :=
      game_toCampaign RP.base E d d.oracle _ _ _ _ _ _ _
    rw [hlog]
    obtain ⟨r1, r2, r3, r4, _⟩ := coupled_reads_le RP E ctx C d
    have hsim := readsFrom_simSide_eq (entries (simJournal RP E ctx C d))
      (NH_entries d.oracle _ (NH_pscheduled RP E d C ctx RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty)
    refine ⟨?_, ?_, ?_⟩
    · rintro pos j pub ⟨hat, hnv, _, _⟩
      obtain ⟨pos', hp, hl⟩ := coupled_submission RP E ctx C d pos j pub true hat hnv
      obtain ⟨j', hj'⟩ := relab_get _ 0 pos' pub true hp
      refine ⟨pos', j', hj', fun q => ?_⟩
      rw [relab_take, oracleTable_relab]
      exact hl q
    · rw [readsFrom_relab_caller]
      rw [hsim] at r2
      omega
    · rw [readsFrom_relab_ver]
      exact r4

end Express

/-! ## 13. The sharp verifier bound: only submissions whose verifier met no patch -/
section Sharp

def verOrd : Origin → Option Nat
  | .requester => none
  | .ownProver _ => none
  | .verifier j => some j
  | .sampler _ => none
  | .code _ => none
  | .simulator _ _ => none

/-- Submission ordinals whose verifier read a patched point. -/
def hitOrds (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : List Nat :=
  (auxOf J).filterMap fun
    | .patchedRead o _ _ => verOrd o
    | .patch _ _ _ _ => none

/-- Verifier reads of submissions not in `G`. -/
def pfVerTest (G : List Nat) : Origin → Bool
  | .requester => false
  | .ownProver _ => false
  | .verifier j => decide (j ∉ G)
  | .sampler _ => false
  | .code _ => false
  | .simulator _ _ => false

theorem mem_hitOrds (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) :
    j ∈ hitOrds J ↔ VerifierMeetsPatch J j := by
  unfold hitOrds VerifierMeetsPatch
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    cases x with
    | patch _ _ _ _ => cases he
    | patchedRead o q k =>
      cases o <;> simp [verOrd] at he
      subst he
      exact ⟨q, k, hx⟩
  · rintro ⟨q, k, hm⟩
    exact ⟨_, hm, rfl⟩

theorem verOrd_nonver {o : Origin} (ho : isVer o = false) : verOrd o = none := by
  cases o <;> simp_all [isVer, verOrd]

theorem pfVerTest_nonver {o : Origin} (ho : isVer o = false) (G : List Nat) : pfVerTest G o = false := by
  cases o <;> simp_all [isVer, pfVerTest]

variable [DecidableEq Q]

theorem hitOrds_append (J1 J2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    hitOrds (J1 ++ J2) = hitOrds J1 ++ hitOrds J2 := by
  simp only [hitOrds, auxOf_append, List.filterMap_append]

theorem hitOrds_inl (e : Entry Public Request Publication Q A Ctx) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    hitOrds (.inl e :: J) = hitOrds J := rfl

theorem readsFrom_append (l1 l2 : List (Entry Public Request Publication Q A Ctx)) (t : Origin → Bool) :
    readsFrom (l1 ++ l2) t = readsFrom l1 t + readsFrom l2 t := by
  simp [readsFrom, List.filter_append]

theorem hitOrds_install (owner : Nat) (p : Patch Q A) : ∀ (s : OracleState Q A),
    hitOrds ((install owner p s).2.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = [] := by
  induction p with
  | nil => intro s; rfl
  | cons qa rest ih =>
    intro s
    obtain ⟨q, a⟩ := qa
    have := ih (match classify s q with
      | .installed => { s with patches := (q, a, owner) :: s.patches }
      | _ => s)
    simp only [install, List.map_cons]
    exact this

theorem hitOrds_hitList (ps : List (Q × A × Nat)) (o : Origin) (q : Q) (ho : isVer o = false) :
    hitOrds (hitList (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) ps o q) = [] := by
  unfold hitList
  split
  · simp [hitOrds, auxOf, verOrd_nonver ho]
  · rfl

theorem NV_hitOrds (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) (hT : NV T) :
    ∀ s, hitOrds (T.runFrom H s).journal = [] := by
  induction T with
  | done r => intro s; rfl
  | read o q next ih =>
    intro s
    rw [runFrom_read_eq]
    dsimp only
    rw [hitOrds_inl, hitOrds_append, hitOrds_hitList _ _ _ ((NV_read_iff o q next).1 hT).1, List.nil_append]
    exact ih _ (((NV_read_iff o q next).1 hT).2 _) _
  | mark e next ih => intro s; exact ih ((NV_mark_iff e next).1 hT).2 s
  | program i p next ih =>
    intro s
    simp only [PTrace.runFrom]
    rw [hitOrds_append, hitOrds_install, List.nil_append]
    exact ih ((NV_program_iff i p next).1 hT) _

theorem NSub_segV (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) (hT : NSub T) :
    ∀ (s : OracleState Q A) (h : List Nat) (cur : List (Q × A)),
      segCount CSeg.verifier (cjour (emitC (Publication := Publication)) (marked (T.runFrom H s).journal) h cur).1 = 0 := by
  induction T with
  | done r => intro s h cur; rfl
  | read o q next ih =>
    intro s h cur
    have hn := (NSub_read_iff o q next).1 hT
    rw [runFrom_read_eq]
    dsimp only
    cases hp : findPatch s.patches q with
    | none =>
      simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, cjour, segCount,
        if_neg (toSeg_ne_ver (segOf o)), Nat.zero_add]
      exact ih _ (hn _) _ _ _
    | some p =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour]
      exact ih _ (hn _) _ _ _
  | mark ev next ih =>
    intro s h cur
    have hs := ((NSub_mark_iff ev next).1 hT).1
    simp only [PTrace.runFrom, marked, cjour, cpEv_nonsub hs, List.nil_append]
    exact ih ((NSub_mark_iff ev next).1 hT).2 _ _ _
  | program i p next ih =>
    intro s h cur
    simp only [PTrace.runFrom, marked_map_inr_append]
    exact ih ((NSub_program_iff i p next).1 hT) _ _ _

theorem ext_hitOrds (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (j : Nat) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (x : Nat),
      x ∈ hitOrds ((embed (external P (.verifier j) p st ss)).runFrom H s).journal → x = j := by
  induction p with
  | done r =>
    intro st ss s x hx
    change x ∈ hitOrds ([] : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) at hx
    simp [hitOrds, auxOf] at hx
  | ask q next ih =>
    intro st ss s x hx
    have e0 : (embed (external P (.verifier j) (Program.ask q next) st ss) :
        PTrace Public Request Publication Q A Ctx (R × Store × SimStore)) =
        PTrace.read (.verifier j) q (fun a => embed (external P (.verifier j) (next a)
          (P.observeRead q a st) (P.simObserveRead q a ss))) := rfl
    rw [e0, runFrom_read_eq] at hx
    dsimp only at hx
    rw [hitOrds_inl, hitOrds_append, List.mem_append] at hx
    rcases hx with hx | hx
    · unfold hitList at hx
      split at hx
      · simp [hitOrds, auxOf, verOrd] at hx; exact hx
      · simp [hitOrds, auxOf] at hx
    · exact ih _ _ _ _ x hx

theorem ext_ver_count (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (j : Nat) (e : Emit Publication Q A) {R : Type} (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (h : List Nat) (cur : List (Q × A)),
      j ∉ (cjour e (marked ((embed (external P (.verifier j) p st ss)).runFrom H s).journal) h cur).2.1 →
      hitOrds ((embed (external P (.verifier j) p st ss)).runFrom H s).journal = [] ∧
      ∀ t : Origin → Bool, readsFrom (entries ((embed (external P (.verifier j) p st ss)).runFrom H s).journal) t =
        if t (.verifier j) = true then (progRun H p).2.length else 0 := by
  induction p with
  | done r =>
    intro st ss s h cur _
    refine ⟨rfl, fun t => ?_⟩
    show readsFrom ([] : List (Entry Public Request Publication Q A Ctx)) t = _
    simp [readsFrom, progRun]
  | ask q next ih =>
    intro st ss s h cur hj
    have e0 : (embed (external P (.verifier j) (Program.ask q next) st ss) :
        PTrace Public Request Publication Q A Ctx (R × Store × SimStore)) =
        PTrace.read (.verifier j) q (fun a => embed (external P (.verifier j) (next a)
          (P.observeRead q a st) (P.simObserveRead q a ss))) := rfl
    rw [e0, runFrom_read_eq] at hj ⊢
    dsimp only at hj ⊢
    cases hp : findPatch s.patches q with
    | some pp =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour, addHit] at hj
      exact absurd (hits_mono e _ (j :: h) cur j (by simp)) hj
    | none =>
      have he : effective s.patches H q = H q := by simp [effective, hp]
      simp only [hitList, hp, List.nil_append, he, marked, hitOwner_runFrom, cjour, pushVer] at hj ⊢
      obtain ⟨h1, h2⟩ := ih (H q) _ _ _ h (cur ++ [(q, H q)]) hj
      refine ⟨by rw [hitOrds_inl, h1], fun t => ?_⟩
      rw [entries_inl, readsFrom_cons_read, h2 t]
      by_cases ht : t (.verifier j) = true <;> simp [ht, progRun] <;> omega

/-- The invariant: coupled verifier reads are verifier reads of submissions
outside `X` and outside the run's own patched ordinals; patched ordinals are
at least the current submission counter. -/
def Inv (j : Nat) (X : List Nat) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (h : List Nat) : Prop :=
  segCount CSeg.verifier (cjour (emitC (Publication := Publication)) (marked J) h []).1 ≤
    readsFrom (entries J) (pfVerTest (X ++ hitOrds J)) ∧ ∀ x ∈ hitOrds J, j ≤ x

theorem inv_bind_NV (H : Q → A) {R S : Type} (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (hT : NV T) (s : OracleState Q A) (h : List Nat)
    (j : Nat) (X : List Nat)
    (hf : Inv j X ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).journal h) :
    Inv j X ((T.bind f).runFrom H s).journal h := by
  have hs := NV_cp H T hT s h [] (emitC (Publication := Publication))
  have h0 := NSub_segV H T (NV_NSub T hT) s h []
  have hh := NV_hitOrds H T hT s
  unfold Inv at hf ⊢
  rw [runFrom_bind]
  dsimp only
  rw [marked_append_run, cjour_append, hs]
  dsimp only
  rw [segCount_append, h0, entries_append, hitOrds_append, hh, List.nil_append, readsFrom_append]
  obtain ⟨a, b⟩ := hf
  exact ⟨by omega, b⟩

theorem inv_mark_nonsub (H : Q → A) {R : Type} (ev : Event Public Request Publication Ctx)
    (next : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) (h : List Nat) (j : Nat) (X : List Nat)
    (hn : Inv j X (next.runFrom H s).journal h) (hs : isSub ev = false) :
    Inv j X ((PTrace.mark ev next).runFrom H s).journal h := by
  unfold Inv at hn ⊢
  simp only [PTrace.runFrom, marked, cjour, cpEv_nonsub hs, List.nil_append, hitOrds_inl, entries_inl,
    readsFrom_cons_event]
  exact hn

theorem inv_read_nonver (H : Q → A) {R : Type} (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (ho : isVer o = false)
    (s : OracleState Q A) (h : List Nat) (j : Nat) (X : List Nat)
    (hn : ∀ a, Inv j X ((next a).runFrom H { s with reads := (q, o) :: s.reads }).journal h) :
    Inv j X ((PTrace.read o q next).runFrom H s).journal h := by
  have hl := hitOrds_hitList (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    s.patches o q ho
  rw [runFrom_read_eq]
  dsimp only
  unfold Inv
  rw [hitOrds_inl, hitOrds_append, hl, List.nil_append, entries_inl, entries_append, entries_hitList,
    List.nil_append, readsFrom_cons_read, pfVerTest_nonver ho]
  have hn' := hn (effective s.patches H q)
  unfold Inv at hn'
  cases hp : findPatch s.patches q with
  | none =>
    simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, cjour, pushVer_nonver ho, segCount,
      if_neg (toSeg_ne_ver (segOf o)), Nat.zero_add]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact hn'
  | some p =>
    simp only [hitList, hp, List.singleton_append, marked, hitOwner, cjour, addHit_nonver ho]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact hn'

theorem inv_verify_submit
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (j : Nat) (pub : Publication) (p : Program Q A Bool) (st : Store) (ss : SimStore) {S : Type}
    (g : Bool × Store × SimStore → PTrace Public Request Publication Q A Ctx S)
    (s : OracleState Q A) (h : List Nat) (X : List Nat) (hX : ∀ x ∈ X, x < j)
    (hg : ∀ (h' X' : List Nat), (∀ x ∈ X', x < j + 1) →
      Inv (j+1) X' ((g ((embed (external P (.verifier j) p st ss)).runFrom H s).result).runFrom H
        ((embed (external P (.verifier j) p st ss)).runFrom H s).final).journal h') :
    Inv j X (((embed (external P (.verifier j) p st ss)).bind
        fun v => PTrace.mark (.submitted j pub v.1) (g v)).runFrom H s).journal h := by
  have hv := ext_ver P H j (emitC (Publication := Publication)) p st ss s h []
  have hc := ext_ver_count P H j (emitC (Publication := Publication)) p st ss s h []
  have hho := ext_hitOrds P H j p st ss s
  have h0 := NSub_segV (Publication := Publication) H (embed (external P (.verifier j) p st ss))
    (NSub_ext P _ p st ss) s h []
  unfold Inv
  rw [runFrom_bind]
  dsimp only
  simp only [PTrace.runFrom]
  rw [marked_append_inl, entries_append, hitOrds_append, hitOrds_inl, entries_inl, readsFrom_append,
    readsFrom_cons_event]
  generalize (embed (external P (.verifier j) p st ss)).runFrom H s = zv at hv hc hho h0 hg ⊢
  have IH := hg ((cjour emitC (marked zv.journal) h []).2.1) (X ++ hitOrds zv.journal) (by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.lt_succ_of_lt (hX x hx)
    · rw [hho x hx]; exact Nat.lt_succ_self j)
  unfold Inv at IH
  rw [List.append_assoc] at IH
  rw [cjour_append]
  generalize cjour emitC (marked zv.journal) h [] = c0 at hv hc h0 IH ⊢
  obtain ⟨out, h1, cur1⟩ := c0
  dsimp only at hv hc h0 IH ⊢
  simp only [marked, cjour, cpEv, segCount_append, h0, Nat.zero_add]
  obtain ⟨IH1, IH2⟩ := IH
  refine ⟨?_, ?_⟩
  · by_cases hj : j ∈ h1
    · simp only [hj, ↓reduceIte, segCount, Nat.zero_add]
      omega
    · obtain ⟨_, hcur, _⟩ := hv hj
      obtain ⟨hz, hr⟩ := hc hj
      simp only [hj, ↓reduceIte, segCount_emitC_self]
      rw [hr, hcur, hz]
      rw [hz] at IH1
      simp only [List.nil_append] at IH1 ⊢
      have ht : pfVerTest (X ++ hitOrds ((g zv.result).runFrom H zv.final).journal) (.verifier j) = true := by
        simp only [pfVerTest, decide_eq_true_eq, List.mem_append, not_or]
        refine ⟨fun hm => Nat.lt_irrefl j (hX j hm), fun hm => ?_⟩
        have := IH2 j hm
        omega
      simp only [ht, ↓reduceIte]
      omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact le_of_eq (hho x hx).symm
    · exact Nat.le_of_succ_le (IH2 x hx)

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem inv_pscheduled (d : Draw Secrets Q A Seed) (H : Q → A) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A) (h X : List Nat),
      (∀ x ∈ X, x < j) →
      Inv j X ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal h := by
  induction C with
  | stop b =>
    intro c st ss i j o s h X _
    unfold Inv
    exact ⟨Nat.zero_le _, fun x hx => by simp [pscheduled, PTrace.runFrom, hitOrds, auxOf] at hx⟩
  | ask q next ih =>
    intro c st ss i j o s h X hX
    simp only [pscheduled]
    exact inv_read_nonver H _ _ _ rfl _ _ _ _ (fun a => ih a _ _ _ _ _ _ _ _ _ hX)
  | call r deliver next ih =>
    intro c st ss i j o s h X hX
    simp only [pscheduled]
    refine inv_bind_NV H _ _ (NV_pchecked RP d i c r st ss) _ _ _ _ ?_
    refine inv_mark_nonsub H _ _ _ _ _ _ ?_ ?_
    · exact ih _ _ _ _ _ _ _ _ _ _ hX
    · rfl
  | prove x w next ih =>
    intro c st ss i j o s h X hX
    simp only [pscheduled]
    refine inv_bind_NV H _ _ (NV_ext RP.base (.ownProver o) rfl _ st ss) _ _ _ _ ?_
    refine inv_mark_nonsub H _ _ _ _ _ _ ?_ ?_
    · exact ih _ _ _ _ _ _ _ _ _ _ hX
    · rfl
  | submit code next ih =>
    intro c st ss i j o s h X hX
    simp only [pscheduled]
    refine inv_bind_NV H _ _ (NV_ext RP.base .requester rfl code st ss) _ _ _ _ ?_
    refine inv_verify_submit RP.base H j _ _ _ _ _ _ _ _ hX ?_
    intro h' X' hX'
    exact ih _ _ _ _ _ _ _ _ _ _ hX'
  | advance proposed next ih =>
    intro c st ss i j o s h X hX
    simp only [pscheduled]
    refine inv_mark_nonsub H _ _ _ _ _ _ ?_ ?_
    · exact ih _ _ _ _ _ _ _ _ _ hX
    · rfl

variable (ctx : Ctx)

/-- THE SHARP VERIFIER BOUND. The coupled run's verifier-origin reads are at
most the simulated run's verifier reads of submissions whose verifier met no
patched point (`pfVerTest (hitOrds J)`; see `mem_hitOrds`). -/
theorem coupled_verifier_pf (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    segCount .verifier ((coupledOf RP E ctx C d).run E.verify d.oracle) ≤
      readsFrom (entries (simJournal RP E ctx C d)) (pfVerTest (hitOrds (simJournal RP E ctx C d))) := by
  rw [coupled_log]
  have h := (inv_pscheduled RP E d d.oracle C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty [] []
    (fun x hx => by simp at hx)).1
  exact h

end Sharp

/-! ## 14. The weakest branch-1 condition: only THIS submission's verifier

The coupling above never uses "no dropped patch" or "no simulator read
answered from a patch": `coupled_submission` assumes only
`¬ VerifierMeetsPatch J j`. Drops are replicated inside the coupled program
(same `install` on the same state) and simulator reads at patched addresses
are answered from the same map. Branch 1 is therefore restated without those
two conditions, and the split has three branches. -/
section Weak

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))

/-- Branch 1, weakest form: the extraction event (accepted, delivered-fresh,
own-fresh, extraction on `pfTbl` fails) at a submission whose verifier read no
patched point. No condition on dropped patches or simulator reads. -/
def VerifierPatchFreeFailure (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAt RP V Rel extract J pos j pub ∧ ¬ VerifierMeetsPatch J j

theorem patchFree_verifierPatchFree (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    PatchFreeFailure RP V Rel extract J → VerifierPatchFreeFailure RP V Rel extract J := by
  rintro ⟨pos, j, pub, h1, h2, _, _⟩
  exact ⟨pos, j, pub, h1, h2⟩

/-- The three-branch split: no programming-failure branch, no simulator branch. -/
theorem sim_extraction_split3 (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    FreshFailurePF RP V Rel extract J →
      VerifierPatchFreeFailure RP V Rel extract J ∨ ShownReuseFailure RP V Rel extract J ∨
        HiddenPatchFailure RP V Rel extract J := by
  intro h
  obtain ⟨pos, j, pub, hat⟩ := (freshFailurePF_iff RP V Rel extract J).mp h
  by_cases hv : VerifierMeetsPatch J j
  · obtain ⟨q, k, hm⟩ := hv
    by_cases hs : ShownBy RP J k q
    · exact Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs⟩)
    · exact Or.inr (Or.inr ⟨pos, j, pub, hat, q, k, hm, hs⟩)
  · exact Or.inl ⟨pos, j, pub, hat, hv⟩

theorem sim_extraction_split3_mass {T : Type} (law : Law T)
    (jour : T → List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    law.mass (fun t => FreshFailurePF RP V Rel extract (jour t)) ≤
      law.mass (fun t => VerifierPatchFreeFailure RP V Rel extract (jour t)) +
      law.mass (fun t => ShownReuseFailure RP V Rel extract (jour t)) +
      law.mass (fun t => HiddenPatchFailure RP V Rel extract (jour t)) := by
  have h0 := mass_mono law _ _ (fun t h => sim_extraction_split3 RP V Rel extract (jour t) h)
  have h1 := mass_or_le law (fun t => VerifierPatchFreeFailure RP V Rel extract (jour t))
    (fun t => ShownReuseFailure RP V Rel extract (jour t) ∨ HiddenPatchFailure RP V Rel extract (jour t))
  have h2 := mass_or_le law (fun t => ShownReuseFailure RP V Rel extract (jour t))
    (fun t => HiddenPatchFailure RP V Rel extract (jour t))
  linarith

variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

theorem vpf_cfail (hL : LookupDetermined extract) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (h : VerifierPatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) :
    CFail RP.base.publicationStatement Rel extract ((coupledOf RP E ctx C d).run E.verify d.oracle) := by
  obtain ⟨pos, j, pub, ⟨hat, _, _, _, _, hno⟩, hnv⟩ := h
  obtain ⟨pos', hp', hlook⟩ := coupled_submission RP E ctx C d pos j pub true hat hnv
  refine ⟨pos', pub, hp', fun ⟨w, hw, hr⟩ => hno ⟨w, ?_, hr⟩⟩
  rw [← hL _ _ pub hlook]
  exact hw

/-- TARGET 2 for the weakest branch 1. -/
theorem verifierPatchFreeFailure_le (law : Law (Draw Secrets Q A Seed)) (olaw : Law (Q → A))
    (K : Nat → Nat → Nat → ℚ)
    (hK : CallFreeExtractionBound E.verify RP.base.publicationStatement Rel extract olaw K)
    (hL : LookupDetermined extract) (hI : OracleResample law olaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (Qh S I k : Nat)
    (hb : ∀ d, readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C d)) ≤ k) :
    law.mass (fun d => VerifierPatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ K (Qh + S) I k := by
  apply mass_le_of_resample law olaw hI
  intro d
  calc olaw.mass (fun H => VerifierPatchFreeFailure RP V Rel extract (simJournal RP E ctx C { d with oracle := H }))
      ≤ olaw.mass (fun H => CFail RP.base.publicationStatement Rel extract
          ((coupledOf RP E ctx C d).run E.verify H)) := by
        apply mass_mono
        intro H hpf
        have h1 := vpf_cfail RP V Rel extract E ctx hL C { d with oracle := H } hpf
        rw [coupledOf_oracle] at h1
        exact h1
    _ ≤ K (Qh + S) I k := by
        apply hK.2
        intro H
        obtain ⟨r1, r2, r3, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
        obtain ⟨b1, b2, b3, b4⟩ := hb { d with oracle := H }
        rw [coupledOf_oracle] at r1 r2 r3 r5
        dsimp only at r1 r2 r3 r5
        exact ⟨by omega, by omega, by omega⟩

variable (law : Law (Draw Secrets Q A Seed))

/-- Three named masses bound the extraction premise. -/
theorem simulatedExtractionBoundPF_of_split3 (b : Budget) (B1 B2 B3 : Budget → ℚ)
    (h : ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
      law.mass (fun d => VerifierPatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B1 b ∧
      law.mass (fun d => ShownReuseFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B2 b ∧
      law.mass (fun d => HiddenPatchFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B3 b) :
    SimulatedExtractionBoundPF RP E V ctx Rel law b (fun b => B1 b + B2 b + B3 b) extract := by
  intro C hr hs
  have hm := sim_extraction_split3_mass RP V Rel extract law (simJournal RP E ctx C)
  obtain ⟨h1, h2, h3⟩ := h C hr hs
  dsimp only
  linarith

/-- The composition on the three-branch split. -/
theorem rr_delivered_composition_split3 (b : Budget) (eps : PrivacyTerms) (B1 B2 B3 : Budget → ℚ) (x0 : Public)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hA : SimDeliveredAligned RP E V ctx law b)
    (h : ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
      law.mass (fun d => VerifierPatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B1 b ∧
      law.mass (fun d => ShownReuseFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B2 b ∧
      law.mass (fun d => HiddenPatchFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B3 b) :
    RRDeliveredTargetPF RP E V ctx Rel law b eps (fun b => B1 b + B2 b + B3 b) extract x0 :=
  rr_delivered_composition_pf RP E V ctx Rel law b eps _ extract x0 hT
    (simulatedExtractionBoundPF_of_split3 RP V Rel extract E ctx law b B1 B2 B3 h) hA

end Weak

#check @coupleT_run
#check @cjour_emitV_emitC
#check @coupled_log
#check @coupledOf_congr
#check @coupled_submission
#check @coupled_reads
#check @coupled_reads_le
#check @coupledOf_oracle
#check @toCampaign_callFree
#check @CallFreeExtractionBound
#check @OracleResample
#check @pf_cfail
#check @patchFreeFailure_le
#check @patchFreeFailure_le_budget
#print axioms coupled_log
#print axioms coupledOf_congr
#print axioms coupled_submission
#print axioms coupled_reads
#print axioms coupled_reads_le
#print axioms toCampaign_callFree
#print axioms pf_cfail
#print axioms patchFreeFailure_le
#print axioms patchFreeFailure_le_budget
#check @game_toCampaign
#check @couplingObligation_holds
#print axioms game_toCampaign
#print axioms couplingObligation_holds
#print axioms callFreeExtractionBound_one
#check @coupled_verifier_pf
#check @mem_hitOrds
#print axioms coupled_verifier_pf
#print axioms mem_hitOrds
#check @sim_extraction_split3
#check @verifierPatchFreeFailure_le
#check @rr_delivered_composition_split3
#print axioms sim_extraction_split3
#print axioms sim_extraction_split3_mass
#print axioms vpf_cfail
#print axioms verifierPatchFreeFailure_le
#print axioms simulatedExtractionBoundPF_of_split3
#print axioms rr_delivered_composition_split3
end AspisRR.RealCoupling
