import AspisRRRealDeliveredB

/-! The event split on the programmed simulated journal (TASK 2 of
RR-REAL-SPLIT-RECORD.md), generic over an arbitrary `ProgProvider`.

Extractor input. A read answered from an installed patch enters `oracleTable`
as an ordinary `(q, a)` pair with `a` the PATCHED value; the table cannot tell
it from an oracle answer. The patch-free table `pfTbl` drops exactly the reads
that the journal marks with a following `Aux.patchedRead` record. The split's
extraction event uses `pfTbl`, not `oracleTable`, because a lazy run of
campaign plus simulator cannot reproduce patched answers in its oracle table,
and an "extractor met a patch" branch would contain every campaign that
re-verifies a delivered proof (not small). The composition is re-proved for
this extractor input, with its own witness adversary (`qrunJ` records the
requester's `patchedRead` marks, which `qrun` omits).

No existing file is edited. No premise is discharged for any real provider. -/
set_option autoImplicit false
namespace AspisRR.RealSimSplit
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

/-! ## 1. Marked journal and the patch-free table -/
section Marked

/-- The owner of the patch that answered the read just recorded, if any. In
`PTrace.runFrom` the `patchedRead` record immediately follows its read. -/
def hitOwner : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) → Option Nat
  | .inr (.patchedRead _ _ k) :: _ => some k
  | _ => none

/-- Every original-format entry, paired with the owner of the patch that
answered it (reads only; `none` = answered by the draw's oracle). -/
def marked : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) →
    List (Entry Public Request Publication Q A Ctx × Option Nat)
  | [] => []
  | .inl e :: J => (e, hitOwner J) :: marked J
  | .inr _ :: J => marked J

theorem marked_fst (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    (marked J).map Prod.fst = entries J := by
  induction J with
  | nil => rfl
  | cons x J ih => cases x <;> simp [marked, ih]

/-- Reads NOT answered from a patch, in order. -/
def pfTable (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) : List (Q × A) :=
  M.filterMap fun
    | (.read _ q a, none) => some (q, a)
    | _ => none

/-- The patch-free extractor input at entry position `n`. -/
def pfTbl (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (n : Nat) : List (Q × A) :=
  pfTable ((marked J).take n)

/-- On a journal with no `patchedRead` record, `pfTbl` is today's table. -/
theorem pfTable_none (l : List (Entry Public Request Publication Q A Ctx)) :
    pfTable (l.map fun e => (e, none)) = oracleTable l := by
  unfold pfTable oracleTable
  rw [List.filterMap_map]
  congr 1
  funext e
  rcases e with ⟨o, q, a⟩ | ev <;> rfl

theorem marked_map_inl (l : List (Entry Public Request Publication Q A Ctx)) :
    marked (l.map (Sum.inl (β := Aux Q A))) = l.map fun e => (e, none) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    show (e, hitOwner (l.map (Sum.inl (β := Aux Q A)))) :: marked (l.map (Sum.inl (β := Aux Q A))) = _
    rw [ih]
    cases l <;> rfl

theorem pfTbl_map_inl (l : List (Entry Public Request Publication Q A Ctx)) (n : Nat) :
    pfTbl (l.map (Sum.inl (β := Aux Q A))) n = fullTable l n := by
  unfold pfTbl fullTable
  rw [marked_map_inl, take_map_comm, pfTable_none]

end Marked

/-! ## 2. Events on the journal -/
section Events
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))

/-- The extraction event with the patch-free extractor input. -/
def FreshFailurePF (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  FreshExtractionFailureG RP.base V Rel extract (entries J) (pfTbl J)

/-- The same event, pinned to one submission (entry position `pos`, ordinal `j`). -/
def FailAt (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (pos j : Nat) (pub : Publication) :
    Prop :=
  (entries J)[pos]? = some (.event (.submitted j pub true)) ∧
  ∃ s, V.parse (RP.base.publicationStatement pub) = some s ∧
    s ∉ deliveredBook RP.base V (visible (entries J)) ∧ s ∉ ownBook RP.base V ((entries J).take pos) ∧
    ¬ ∃ w, extract (pfTbl J (pos+1)) pub = some w ∧ Rel (RP.base.publicationStatement pub) w

/-- A read of submission `j`'s verifier answered from an installed patch. -/
def VerifierMeetsPatch (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J

/-- Call `k`'s point `q` was shown: `k`'s successful reply was delivered and
its publication exposes `q` (the provider's own `exposed`). -/
def ShownBy (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) (q : Q) : Prop :=
  ∃ pub, Entry.event (.replyReturned k (some pub) true) ∈ entries J ∧ q ∈ RP.exposed pub

def VerifierMeetsShownPatch (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ShownBy RP J k q

def VerifierMeetsHiddenPatch (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (j : Nat) : Prop :=
  ∃ q k, Aux.patchedRead (.verifier j) q k ∈ auxOf J ∧ ¬ ShownBy RP J k q

/-- Origins the campaign controls or causes: its own reads, its own-prover
service, and the verifier of its submissions. -/
def campaignSide : Origin → Bool
  | .requester | .ownProver _ | .verifier _ => true
  | _ => false

/-- The campaign met a programmed point it was never shown: a campaign-side
read answered from call `k`'s patch at a point that no delivered reply of `k`
exposes (withheld call, bottom, or a non-exposed point of a delivered call). -/
def HiddenPatchRead (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ o q k, Aux.patchedRead o q k ∈ auxOf J ∧ campaignSide o = true ∧ ¬ ShownBy RP J k q

/-- A simulator-phase read answered from a patch. -/
def SimulatorMeetsPatch (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ i ph q k, Aux.patchedRead (.simulator i ph) q k ∈ auxOf J

/-- A simulator read of call `i` answered from call `i`'s OWN patch. -/
def SelfPatchRead (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ i ph q, Aux.patchedRead (.simulator i ph) q i ∈ auxOf J

/-- The journal's programming-failure records: a dropped patch
(`readBefore` or `patchedBefore`). -/
def ProgrammingFailure (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ owner q a outcome, Aux.patch owner q a outcome ∈ auxOf J ∧ outcome ≠ PatchOutcome.installed

/-- Branch 1: the event at a submission whose verifier read no patched point,
with no simulator read of a patch and no programming failure anywhere. Every
read that can influence the verdict or the extractor input of that submission
is answered by the draw's oracle or by a caller-side patch lookup. -/
def PatchFreeFailure (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAt RP V Rel extract J pos j pub ∧ ¬ VerifierMeetsPatch J j ∧
    ¬ SimulatorMeetsPatch J ∧ ¬ ProgrammingFailure J

def ShownReuseFailure (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAt RP V Rel extract J pos j pub ∧ VerifierMeetsShownPatch RP J j

def HiddenPatchFailure (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ pos j pub, FailAt RP V Rel extract J pos j pub ∧ VerifierMeetsHiddenPatch RP J j

theorem freshFailurePF_iff (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    FreshFailurePF RP V Rel extract J ↔ ∃ pos j pub, FailAt RP V Rel extract J pos j pub := by
  constructor
  · rintro ⟨pos, j, pub, s, h1, h2, h3, h4, h5⟩
    exact ⟨pos, j, pub, h1, s, h2, h3, h4, h5⟩
  · rintro ⟨pos, j, pub, h1, s, h2, h3, h4, h5⟩
    exact ⟨pos, j, pub, s, h1, h2, h3, h4, h5⟩

/-- TASK 2: the pure logical split, on EVERY journal. -/
theorem sim_extraction_split (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    FreshFailurePF RP V Rel extract J →
      PatchFreeFailure RP V Rel extract J ∨ ShownReuseFailure RP V Rel extract J ∨
        HiddenPatchFailure RP V Rel extract J ∨ SimulatorMeetsPatch J ∨ ProgrammingFailure J := by
  intro h
  obtain ⟨pos, j, pub, hat⟩ := (freshFailurePF_iff RP V Rel extract J).mp h
  by_cases hv : VerifierMeetsPatch J j
  · obtain ⟨q, k, hm⟩ := hv
    by_cases hs : ShownBy RP J k q
    · exact Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨pos, j, pub, hat, q, k, hm, hs⟩))
  · by_cases hsim : SimulatorMeetsPatch J
    · exact Or.inr (Or.inr (Or.inr (Or.inl hsim)))
    · by_cases hpf : ProgrammingFailure J
      · exact Or.inr (Or.inr (Or.inr (Or.inr hpf)))
      · exact Or.inl ⟨pos, j, pub, hat, hv, hsim, hpf⟩

/-- The hidden branch is an instance of `HiddenPatchRead` (verifier origin). -/
theorem hiddenFailure_hiddenRead (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    HiddenPatchFailure RP V Rel extract J → HiddenPatchRead RP J := by
  rintro ⟨_, j, _, _, q, k, hm, hs⟩
  exact ⟨.verifier j, q, k, hm, rfl, hs⟩

end Events

section Privacy
/-- A simulator read of a patch is the privacy lane's `ForeignPatchRead` of the
reading call, unless the patch is the reading call's own. -/
theorem simulatorMeets_foreign (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    SimulatorMeetsPatch J → (∃ i, ForeignPatchRead i (auxOf J)) ∨ SelfPatchRead J := by
  rintro ⟨i, ph, q, k, hm⟩
  by_cases hk : k = i
  · subst hk
    exact Or.inr ⟨k, ph, q, hm⟩
  · exact Or.inl ⟨i, .simulator i ph, q, k, hm, Or.inl ⟨rfl, hk⟩⟩

/-- A programming-failure record is the privacy lane's `DroppedPatch` of its owner. -/
theorem programmingFailure_bad (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    ProgrammingFailure J → ∃ k, ProgrammingBad k (auxOf J) := by
  rintro ⟨owner, q, a, outcome, hm, hne⟩
  exact ⟨owner, Or.inl ⟨owner, q, a, outcome, hm, hne, Or.inl rfl⟩⟩
end Privacy

/-! ## 3. Mass form (union bound) -/
section Mass

theorem mass_or5_le {T : Type} (law : Law T) (A1 A2 A3 A4 A5 : T → Prop) :
    law.mass (fun t => A1 t ∨ A2 t ∨ A3 t ∨ A4 t ∨ A5 t) ≤
      law.mass A1 + law.mass A2 + law.mass A3 + law.mass A4 + law.mass A5 := by
  have h1 := mass_or_le law A1 (fun t => A2 t ∨ A3 t ∨ A4 t ∨ A5 t)
  have h2 := mass_or_le law A2 (fun t => A3 t ∨ A4 t ∨ A5 t)
  have h3 := mass_or_le law A3 (fun t => A4 t ∨ A5 t)
  have h4 := mass_or_le law A4 A5
  linarith

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
variable (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))

theorem sim_extraction_split_mass {T : Type} (law : Law T)
    (jour : T → List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    law.mass (fun t => FreshFailurePF RP V Rel extract (jour t)) ≤
      law.mass (fun t => PatchFreeFailure RP V Rel extract (jour t)) +
      law.mass (fun t => ShownReuseFailure RP V Rel extract (jour t)) +
      law.mass (fun t => HiddenPatchFailure RP V Rel extract (jour t)) +
      law.mass (fun t => SimulatorMeetsPatch (jour t)) +
      law.mass (fun t => ProgrammingFailure (jour t)) :=
  le_trans (mass_mono law _ _ (fun t h => sim_extraction_split RP V Rel extract (jour t) h))
    (mass_or5_le law _ _ _ _ _)

end Mass

/-! ## 4. Consistency of the programmed oracle -/
section Consistency
variable [DecidableEq Q]

/-- `q` is blocked in `s`: read earlier, or carrying an installed patch. -/
def Blocked (s : OracleState Q A) (q : Q) : Prop :=
  findReader s.reads q ≠ none ∨ findPatch s.patches q ≠ none

theorem classify_installed (s : OracleState Q A) (q : Q) (h : classify s q = .installed) :
    findReader s.reads q = none ∧ findPatch s.patches q = none := by
  unfold classify at h
  cases hr : findReader s.reads q with
  | some o => rw [hr] at h; cases h
  | none =>
    rw [hr] at h
    cases hp : findPatch s.patches q with
    | some p => rw [hp] at h; cases h
    | none => exact ⟨rfl, rfl⟩

theorem install_frozen (k : Nat) (p : Patch Q A) :
    ∀ (s : OracleState Q A) (q : Q), Blocked s q →
      findPatch (install k p s).1.patches q = findPatch s.patches q ∧ Blocked (install k p s).1 q := by
  induction p with
  | nil => intro s q h; exact ⟨rfl, h⟩
  | cons qa rest ih =>
    intro s q h
    obtain ⟨q', a⟩ := qa
    simp only [install]
    split
    next hc =>
      obtain ⟨hr, hp⟩ := classify_installed s q' hc
      have hne : q' ≠ q := by
        rintro rfl
        rcases h with h | h
        · exact h hr
        · exact h hp
      have hf : findPatch ((q', a, k) :: s.patches) q = findPatch s.patches q := by
        simp [findPatch, hne]
      have hb : Blocked { s with patches := (q', a, k) :: s.patches } q := by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa [hf] using h)
      obtain ⟨h1, h2⟩ := ih { s with patches := (q', a, k) :: s.patches } q hb
      exact ⟨h1.trans hf, h2⟩
    next => exact ih s q h

theorem findReader_cons_ne (o : Origin) (q' q : Q) (rs : List (Q × Origin))
    (h : findReader rs q ≠ none) : findReader ((q', o) :: rs) q ≠ none := by
  by_cases e : q' = q
  · simp [findReader, e]
  · simpa [findReader, e] using h

theorem findReader_cons_self (o : Origin) (q : Q) (rs : List (Q × Origin)) :
    findReader ((q, o) :: rs) q ≠ none := by
  simp [findReader]

/-- Once an address is blocked (read or patched), its programmed answer never
changes for the rest of the run, whatever the trace does. -/
theorem runFrom_frozen {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (q : Q), Blocked s q →
      findPatch (T.runFrom H s).final.patches q = findPatch s.patches q := by
  induction T with
  | done r => intro s q _; rfl
  | read o q' next ih =>
    intro s q h
    simp only [PTrace.runFrom]
    have hb : Blocked { s with reads := (q', o) :: s.reads } q := by
      rcases h with h | h
      · exact Or.inl (findReader_cons_ne o q' q s.reads h)
      · exact Or.inr h
    exact ih _ _ q hb
  | mark e next ih =>
    intro s q h
    simp only [PTrace.runFrom]
    exact ih s q h
  | program owner p next ih =>
    intro s q h
    simp only [PTrace.runFrom]
    obtain ⟨h1, h2⟩ := install_frozen owner p s q h
    rw [ih _ q h2, h1]

/-- One answer per address: every read of a run returns the run's final
programmed answer at that address. -/
theorem read_answer_final {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (o : Origin) (q : Q) (a : A),
      Entry.read o q a ∈ entries (T.runFrom H s).journal →
        a = effective (T.runFrom H s).final.patches H q := by
  induction T with
  | done r => intro s o q a h; simp [PTrace.runFrom] at h
  | read o' q' next ih =>
    intro s o q a h
    have ej : entries (PTrace.runFrom H (PTrace.read o' q' next) s).journal =
        Entry.read o' q' (effective s.patches H q') ::
          entries ((next (effective s.patches H q')).runFrom H { s with reads := (q', o') :: s.reads }).journal :=
      entries_runFrom_read H o' q' next s
    have ef : (PTrace.runFrom H (PTrace.read o' q' next) s).final =
        ((next (effective s.patches H q')).runFrom H { s with reads := (q', o') :: s.reads }).final := by
      simp only [PTrace.runFrom]
    rw [ej] at h
    rw [ef]
    rcases List.mem_cons.mp h with h | h
    · injection h with h1 h2 h3
      subst h1
      subst h2
      subst h3
      have hf := runFrom_frozen H (next (effective s.patches H q)) { s with reads := (q, o) :: s.reads } q
        (Or.inl (findReader_cons_self o q s.reads))
      have he : ∀ ps1 ps2 : List (Q × A × Nat), findPatch ps1 q = findPatch ps2 q →
          effective ps1 H q = effective ps2 H q := by
        intro ps1 ps2 e
        unfold effective
        rw [e]
      exact (he _ _ hf).symm
    · exact ih _ _ o q a h
  | mark e next ih =>
    intro s o q a h
    simp only [PTrace.runFrom, entries_inl] at h ⊢
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact ih s o q a h
  | program owner p next ih =>
    intro s o q a h
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] at h ⊢
    exact ih _ o q a h

/-- Corollary: two reads of the same address in one run return the same answer. -/
theorem one_answer_per_address {R : Type} (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) (o1 o2 : Origin) (q : Q) (a1 a2 : A)
    (h1 : Entry.read o1 q a1 ∈ entries (T.runFrom H s).journal)
    (h2 : Entry.read o2 q a2 ∈ entries (T.runFrom H s).journal) : a1 = a2 :=
  (read_answer_final H T s o1 q a1 h1).trans (read_answer_final H T s o2 q a2 h2).symm

end Consistency

/-! ## 5. The reduction for the patch-free extractor input -/
section ScrubJ

def scrubJ (x0 : Public) : Entry Public Request Publication Q A Ctx ⊕ Aux Q A →
    Entry Public Request Publication Q A Ctx ⊕ Aux Q A :=
  Sum.map (scrub x0) id

@[simp] theorem scrubJ_inl (x0 : Public) (e : Entry Public Request Publication Q A Ctx) :
    scrubJ (Q := Q) (A := A) x0 (Sum.inl e) = Sum.inl (scrub x0 e) := rfl

@[simp] theorem scrubJ_inr (x0 : Public) (x : Aux Q A) :
    scrubJ (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) x0 (Sum.inr x) =
      Sum.inr x := rfl

theorem entries_scrubJ (x0 : Public) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (J.map (scrubJ x0)) = (entries J).map (scrub x0) := by
  induction J with
  | nil => rfl
  | cons x J ih => cases x <;> simp [ih]

theorem hitOwner_scrubJ (x0 : Public) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    hitOwner (J.map (scrubJ x0)) = hitOwner J := by
  rcases J with _ | ⟨x, J⟩
  · rfl
  · rcases x with e | x
    · rfl
    · cases x <;> rfl

theorem marked_scrubJ (x0 : Public) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    marked (J.map (scrubJ x0)) = (marked J).map fun z => (scrub x0 z.1, z.2) := by
  induction J with
  | nil => rfl
  | cons x J ih =>
    rcases x with e | x
    · show (scrub x0 e, hitOwner (J.map (scrubJ x0))) :: marked (J.map (scrubJ x0)) = _
      rw [hitOwner_scrubJ, ih]
      rfl
    · exact ih

theorem pfTable_scrub (x0 : Public) (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    pfTable (M.map fun z => (scrub x0 z.1, z.2)) = pfTable M := by
  unfold pfTable
  apply filterMap_map_inv
  intro z
  obtain ⟨e, k⟩ := z
  rcases e with ⟨o, q, a⟩ | ev
  · rfl
  · cases ev <;> first | rfl | (rename_i b; cases b <;> rfl)

theorem pfTbl_scrubJ (x0 : Public) (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    pfTbl (J.map (scrubJ x0)) = pfTbl J := by
  funext n
  unfold pfTbl
  rw [marked_scrubJ, take_map_comm, pfTable_scrub]

end ScrubJ

section Reduction
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- The aux record `PTrace.runFrom` appends after a read. -/
def hitList (ps : List (Q × A × Nat)) (o : Origin) (q : Q) :
    List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) :=
  match findPatch ps q with
  | some p => [.inr (.patchedRead o q p.2)]
  | none => []

theorem entries_hitList (ps : List (Q × A × Nat)) (o : Origin) (q : Q) :
    entries (hitList (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) ps o q) =
      [] := by
  unfold hitList
  split <;> rfl

theorem runFrom_read_eq {R : Type} (H : Q → A) (o : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    (PTrace.read o q next).runFrom H s =
      ⟨((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).result,
       .inl (.read o q (effective s.patches H q)) :: (hitList s.patches o q ++
         ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal),
       ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).final⟩ := by
  cases h : findPatch s.patches q <;> simp only [PTrace.runFrom, hitList, h]

/-- `qrun` with the requester's `patchedRead` records kept (the only change). -/
def qrunJ (v : WView Q A Seed) (x0 : Public) :
    Campaign Public Witness Request Publication Q A Ctx → Ctx → Store → SimStore → Nat → Nat → Nat →
      OracleState Q A →
      Program (Ctx × Request) (Option Public) (PRun Public Request Publication Q A Ctx (Bool × Store × SimStore))
  | .stop b, _, st, ss, _, _, _, s => .done ⟨(b, st, ss), [], s⟩
  | .ask q next, c, st, ss, i, j, o, s =>
    (qrunJ v x0 (next (effective s.patches v.oracle q)) c
      (RP.base.observeRead q (effective s.patches v.oracle q) st)
      (RP.base.simObserveRead q (effective s.patches v.oracle q) ss) i j o
      { s with reads := (q, .requester) :: s.reads }).bind fun z =>
      .done ⟨z.result, .inl (.read .requester q (effective s.patches v.oracle q)) ::
        (hitList s.patches .requester q ++ z.journal), z.final⟩
  | .call r deliver next, c, st, ss, i, j, o, s =>
    if @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) then
      .ask (c, r) fun ans =>
        let x := ans.getD x0
        let t := (simPhaseCall RP i c r x ss (v.simSamplerCoins i) (v.simCodeCoins i)).runFrom v.oracle s
        (qrunJ v x0 (next (if deliver then some t.result.1 else none)) c st t.result.2 (i+1) j o t.final).bind
          fun z => .done ⟨z.result, .inl (.event (.request i r x)) :: .inl (.event (.checked i x true)) ::
            (t.journal ++ (.inl (.event (.replyReturned i t.result.1 deliver)) :: z.journal)), z.final⟩
    else
      (qrunJ v x0 (next (if deliver then some none else none)) c st ss (i+1) j o s).bind fun z =>
        .done ⟨z.result, .inl (.event (.request i r x0)) :: .inl (.event (.checked i x0 false)) ::
          .inl (.event (.replyReturned i none deliver)) :: z.journal, z.final⟩
  | .prove x w next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (v.ownCoins o) else .done none) st ss)).runFrom v.oracle s
    (qrunJ v x0 (next t.result.1) c t.result.2.1 t.result.2.2 i j (o+1) t.final).bind fun z =>
      .done ⟨z.result, t.journal ++ (.inl (.event (.ownReply x t.result.1)) :: z.journal), z.final⟩
  | .submit code next, c, st, ss, i, j, o, s =>
    let t := (embed (external RP.base .requester code st ss)).runFrom v.oracle s
    let u := (embed (external RP.base (.verifier j) (E.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      v.oracle t.final
    (qrunJ v x0 (next u.result.1) c u.result.2.1 u.result.2.2 i (j+1) o u.final).bind fun z =>
      .done ⟨z.result, t.journal ++ (u.journal ++
        (.inl (.event (.submitted j t.result.1 u.result.1)) :: z.journal)), z.final⟩
  | .advance proposed next, c, st, ss, i, j, o, s =>
    (qrunJ v x0 next (E.contextStep c proposed) st ss i j o s).bind fun z =>
      .done ⟨z.result, .inl (.event (.contextChanged (E.contextStep c proposed))) :: z.journal, z.final⟩

/-- Correctness of `qrunJ`: the same FULL journal (entries and aux records) as
the programmed simulated run, up to `scrub`, and the handed-out statements are
the honest statements. -/
theorem qrunJ_sim (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : OracleState Q A),
      (qeval (pubOracle RP.base d.family) (qrunJ RP E (wview d) x0 C c st ss i j o s)).1.journal.map
          (scrubJ x0) =
        ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom d.oracle s).journal.map
          (scrubJ x0) ∧
      (qeval (pubOracle RP.base d.family) (qrunJ RP E (wview d) x0 C c st ss i j o s)).2 =
        honestStatements (entries ((pscheduled RP E (fun _ => World.simulated) d C c st ss i j o).runFrom
          d.oracle s).journal) := by
  induction C with
  | stop b => intro c st ss i j o s; exact ⟨rfl, rfl⟩
  | ask q next ih =>
    intro c st ss i j o s
    simp only [qrunJ, pscheduled, qeval_bind_done, wview_oracle, runFrom_read_eq, List.map_cons,
      List.map_append, scrubJ_inl, entries_inl, entries_append, entries_hitList, List.nil_append, hs_read, ih, and_self]
  | call r deliver next ih =>
    intro c st ss i j o s
    cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
    | false =>
      have hF : ¬ (@decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) := by
        rw [hal]; exact Bool.false_ne_true
      simp only [qrunJ, pscheduled, pcheckedCall, if_neg hF, qeval_bind_done, PTrace.bind,
        PTrace.runFrom, entries_inl, List.map_cons, scrubJ_inl, scrub_request, scrub_checked_false,
        hs_request, hs_checked_false, hs_reply, ih, and_self]
    | true =>
      have hO : pubOracle RP.base d.family c r = some (RP.base.publicOf d.family c r) := by
        unfold pubOracle; rw [hal]; rfl
      simp only [qrunJ, pscheduled, pcheckedCall, if_pos hal, qeval, hO, Option.getD_some,
        wview_oracle, wview_simSamplerCoins, wview_simCodeCoins, qeval_bind_done, PTrace.bind,
        PTrace.runFrom, runFrom_bind, entries_inl, entries_append, List.map_cons,
        List.map_append, List.append_nil, List.append_assoc, scrubJ_inl, hs_request, hs_checked_true, hs_append,
        hs_simPhaseCall, hs_reply, List.nil_append, Option.toList_some, List.singleton_append, ih, and_self]
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [qrunJ, pscheduled, qeval_bind_done, wview_oracle, wview_ownCoins, runFrom_bind,
      PTrace.runFrom, entries_inl, entries_append, List.map_cons, List.map_append, scrubJ_inl, hs_append,
      hs_external, hs_ownReply, List.nil_append, ih, and_self]
  | submit code next ih =>
    intro c st ss i j o s
    simp only [qrunJ, pscheduled, qeval_bind_done, wview_oracle, runFrom_bind,
      PTrace.runFrom, entries_inl, entries_append, List.map_cons, List.map_append, List.append_assoc,
      scrubJ_inl, hs_append, hs_external, hs_submitted, List.nil_append, ih, and_self]
  | advance proposed next ih =>
    intro c st ss i j o s
    simp only [qrunJ, pscheduled, qeval_bind_done, PTrace.runFrom, entries_inl, List.map_cons,
      scrubJ_inl, hs_context, ih, and_self]

variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (Rel : Public → W' → Prop)

/-- The simulated journal. -/
def simJournal (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  (pexecution RP E .simulated ctx C d).journal

theorem simLog_journal (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :
    simLog RP E ctx C d = entries (simJournal RP E ctx C d) := rfl

/-- The witness adversary for the patch-free extractor input. -/
noncomputable def witnessAdversaryPF (x0 : Public) (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WAdversary Ctx Request Public W' Q A Seed := fun v =>
  (qrunJ RP E v x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).bind fun z =>
    .done (candidatesG RP.base V extract (entries z.journal) (pfTbl z.journal))

theorem winAnyPF_reduction (d : Draw Secrets Q A Seed) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    WitnessWinAnyX V Rel (honestStatements (simLog RP E ctx C d))
        (candidatesG RP.base V extract (simLog RP E ctx C d) (pfTbl (simJournal RP E ctx C d))) ↔
      WitnessGameAnyX RP.base V Rel (witnessAdversaryPF RP E V ctx x0 C extract) d := by
  obtain ⟨h3, h4⟩ := qrunJ_sim RP E d x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversaryPF RP E V ctx x0 C extract (wview d)) =
      (candidatesG RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)
        (pfTbl (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
       (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  unfold WitnessGameAnyX
  rw [hq]
  dsimp only
  rw [h4]
  apply winAnyX_congr
  intro x w
  have e1 : pfTbl (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal =
      pfTbl (simJournal RP E ctx C d) := by
    rw [← pfTbl_scrubJ x0, h3, pfTbl_scrubJ]
    all_goals rfl
  have e2 : (entries (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal).map
        (scrub x0) = (simLog RP E ctx C d).map (scrub x0) := by
    rw [← entries_scrubJ, h3, entries_scrubJ]
    all_goals rfl
  rw [e1, ← mem_candidatesG_scrub RP.base V x0 extract (entries (qeval (pubOracle RP.base d.family)
      (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
    e2, mem_candidatesG_scrub]

variable (law : Law (Draw Secrets Q A Seed))

/-- The soundness-lane premise with the patch-free extractor input. -/
noncomputable def SimulatedExtractionBoundPF (b : Budget) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    law.mass (fun d => FreshFailurePF RP V Rel extract (simJournal RP E ctx C d)) ≤ B b

noncomputable def RRDeliveredTargetPF (b : Budget) (eps : PrivacyTerms) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) (x0 : Public) : Prop :=
  ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      B b + eps.bound b + witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryPF RP E V ctx x0 C extract)

/-- The composition with the patch-free extractor input. -/
theorem rr_delivered_composition_pf (b : Budget) (eps : PrivacyTerms) (B : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) (x0 : Public)
    (hT : VisibleTransportPendingPrivacy RP E ctx law b eps)
    (hX : SimulatedExtractionBoundPF RP E V ctx Rel law b B extract)
    (hA : SimDeliveredAligned RP E V ctx law b) :
    RRDeliveredTargetPF RP E V ctx Rel law b eps B extract x0 := by
  intro C hr hs
  exact delivered_composition_core RP E V ctx Rel law b eps B extract C
    (fun d => pfTbl (simJournal RP E ctx C d)) (witnessAdversaryPF RP E V ctx x0 C extract) hT hA hr hs
    (fun d h => (winAnyPF_reduction RP E V ctx Rel d x0 C extract).mp h) (hX C hr hs)

/-- The split, integrated: five named masses on the simulated journal bound
the extraction premise. -/
theorem simulatedExtractionBoundPF_of_split (b : Budget) (B1 B2 B3 B4 B5 : Budget → ℚ)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (h : ∀ C, CampaignBudget RP.base E ctx law b .real C → PCampaignBudget RP E ctx law b .simulated C →
      law.mass (fun d => PatchFreeFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B1 b ∧
      law.mass (fun d => ShownReuseFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B2 b ∧
      law.mass (fun d => HiddenPatchFailure RP V Rel extract (simJournal RP E ctx C d)) ≤ B3 b ∧
      law.mass (fun d => SimulatorMeetsPatch (simJournal RP E ctx C d)) ≤ B4 b ∧
      law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) ≤ B5 b) :
    SimulatedExtractionBoundPF RP E V ctx Rel law b (fun b => B1 b + B2 b + B3 b + B4 b + B5 b) extract := by
  intro C hr hs
  have hm := sim_extraction_split_mass RP V Rel extract law (simJournal RP E ctx C)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h C hr hs
  dsimp only
  linarith

end Reduction

/-! ## 6. The coupling obligation (stated, NOT proved) -/
section Coupling
variable [DecidableEq Q]

/-- First-answer lookup in a table. -/
def tableLookup (T : List (Q × A)) (q : Q) : Option A :=
  (T.find? fun z => decide (z.1 = q)).map Prod.snd

/-- An extractor that depends on its table only through first-answer lookup.
Needed because the coupled run may read an address twice (internal check, then
the real verifier), which changes the list but not the lookup. -/
def LookupDetermined (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) : Prop :=
  ∀ T1 T2 pub, (∀ q, tableLookup T1 q = tableLookup T2 q) → extract T1 pub = extract T2 pub

def simOrigin : Origin → Bool
  | .simulator _ _ => true
  | _ => false

def verOrigin : Origin → Bool
  | .verifier _ => true
  | _ => false

/-- Installation attempts recorded in the journal. -/
def patchCount (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Nat :=
  ((auxOf J).filter fun | .patch _ _ _ _ => true | _ => false).length

/-- The context of branch 1 at one submission. -/
def PatchFreeAt (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (pos j : Nat) (pub : Publication) :
    Prop :=
  (entries J)[pos]? = some (.event (.submitted j pub true)) ∧ ¬ VerifierMeetsPatch J j ∧
    ¬ SimulatorMeetsPatch J ∧ ¬ ProgrammingFailure J

/-- A campaign with no honest-call node: every read it causes is a requester,
own-prover or verifier read of the plain oracle when run in the real world. -/
def CallFree : Campaign Public Witness Request Publication Q A Ctx → Prop
  | .stop _ => True
  | .ask _ next => ∀ a, CallFree (next a)
  | .call _ _ _ => False
  | .prove _ _ next => ∀ r, CallFree (next r)
  | .submit _ next => ∀ v, CallFree (next v)
  | .advance _ next => CallFree next

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- THE COUPLING THE NEXT JOB MUST PROVE (definition only, no proof).
For every campaign `C` there is a CALL-FREE campaign `coupled`, depending on
the draw only through the family and the simulator and own-prover coins (not
on the oracle), run in the interface's REAL world (plain oracle, submissions
verified by `E.verify`), such that on every draw:
* every submission in the branch-1 context of the programmed simulated run
  has an ACCEPTED submission of the same publication in the coupled run, whose
  oracle-table prefix has the same first-answer lookup as the programmed run's
  patch-free table at that submission;
* the coupled run's requester and own-prover reads are at most the campaign's
  own (requester and own-prover) reads, plus the simulator's shared reads,
  plus the patch count, plus the verifier reads (internal verification of
  submissions whose verifier may meet a patch; see the record);
* the coupled run's verifier reads are at most the programmed run's.
Intended construction: patched answers supplied internally, unpatched reads
forwarded, every submission first verified internally, and only the patch-free
ones submitted. `CallFree` campaigns carry no segment marks, so the route-mass
exemption for simulator and internal-verification segments is NOT expressed
here; it belongs to the mapping onto the soundness lane's origin-marked
adversary. -/
def CouplingObligation : Prop :=
  ∀ C : Campaign Public Witness Request Publication Q A Ctx,
    ∃ coupled : Secrets → (Nat → Seed) → (Nat → Seed) → (Nat → Seed) →
        Campaign Public Witness Request Publication Q A Ctx,
      (∀ f s1 s2 s3, CallFree (coupled f s1 s2 s3)) ∧
      ∀ d : Draw Secrets Q A Seed,
        (∀ pos j pub, PatchFreeAt (simJournal RP E ctx C d) pos j pub →
          ∃ pos' j', (execution RP.base E .real ctx
                (coupled d.family d.simSamplerCoins d.simCodeCoins d.ownCoins) d).2[pos']? =
              some (.event (.submitted j' pub true)) ∧
            ∀ q, tableLookup (oracleTable ((execution RP.base E .real ctx
                (coupled d.family d.simSamplerCoins d.simCodeCoins d.ownCoins) d).2.take (pos'+1))) q =
              tableLookup (pfTbl (simJournal RP E ctx C d) (pos+1)) q) ∧
        readsFrom (execution RP.base E .real ctx (coupled d.family d.simSamplerCoins d.simCodeCoins d.ownCoins) d).2
            callerOrigin ≤
          readsFrom (entries (simJournal RP E ctx C d)) callerOrigin +
            readsFrom (entries (simJournal RP E ctx C d)) simOrigin + patchCount (simJournal RP E ctx C d) +
            readsFrom (entries (simJournal RP E ctx C d)) verOrigin ∧
        readsFrom (execution RP.base E .real ctx (coupled d.family d.simSamplerCoins d.simCodeCoins d.ownCoins) d).2
            verOrigin ≤
          readsFrom (entries (simJournal RP E ctx C d)) verOrigin

end Coupling

#check @sim_extraction_split
#check @sim_extraction_split_mass
#check @hiddenFailure_hiddenRead
#check @simulatorMeets_foreign
#check @programmingFailure_bad
#check @runFrom_frozen
#check @read_answer_final
#check @one_answer_per_address
#check @pfTbl_map_inl
#check @qrunJ_sim
#check @winAnyPF_reduction
#check @rr_delivered_composition_pf
#check @simulatedExtractionBoundPF_of_split
#check @CouplingObligation
#check @CallFree
#check @LookupDetermined
#print axioms sim_extraction_split
#print axioms sim_extraction_split_mass
#print axioms hiddenFailure_hiddenRead
#print axioms simulatorMeets_foreign
#print axioms programmingFailure_bad
#print axioms runFrom_frozen
#print axioms read_answer_final
#print axioms one_answer_per_address
#print axioms pfTbl_map_inl
#print axioms qrunJ_sim
#print axioms winAnyPF_reduction
#print axioms rr_delivered_composition_pf
#print axioms simulatedExtractionBoundPF_of_split
end AspisRR.RealSimSplit
