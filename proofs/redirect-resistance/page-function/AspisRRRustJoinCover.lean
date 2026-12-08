import AspisRRRustJoinSym
import AspisRRRustCtxConv

/-! Covering `DisagreeSym` for the real Rust verifier (`rustVerdict`, `adm`,
`pubOf d0`, `rustParser`) under the six adopted library rows and `ClaimsBoxOK`:
any symmetric disagreement on draw `d` implies either a Merkle collision (`Coll`)
in the single ordered read list `allModelReads` of the real model run, or a
model-accepted admitted submission with `circlePointsCoincideCtx`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace AspisRR.RustJoin

open Classical
open HonestCall AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent AspisRREnv
open AspisRR.RustGame AspisRRRustCtx
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8PairedCommitment (Table put)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisBlitzRustBad (circlePointsCoincideCtx)
open AspisRR.RealKSBridge (verifyI)

section CollMonotonicity

variable {I A : Type} [DecidableEq I]

/-- A bad hit in a prefix `l1` is a bad hit in `l1 ++ l2`. -/
theorem hitsBad_append_left (bad : I → Table I A → A → Prop) :
    ∀ (l1 l2 : List (I × A)) (T : Table I A),
      FS.hitsBad bad T l1 → FS.hitsBad bad T (l1 ++ l2)
  | [], _, _, h => False.elim h
  | (i, a) :: rest, l2, T, h => by
      simp only [List.cons_append, FS.hitsBad] at h ⊢
      rcases h with hhead | htail
      · exact Or.inl hhead
      · exact Or.inr (hitsBad_append_left bad rest l2 (put T i a) htail)

/-- If `s` covers the domain of `T` and `s.card + l.length ≤ M`, then `Small T M`
holds at every step of `l`, so any `Q`-bounded `AllAddressCollision.bad` hit on `l`
implies an `M`-bounded hit on `l`. -/
theorem hitsBad_of_table_bound {B : Nat} {iv : A} {pred : Fin B → I → Option A} {Q M : Nat} :
    ∀ (l : List (I × A)) (T : Table I A) (s : Finset I),
      (∀ b, T b ≠ none → b ∈ s) →
      s.card + l.length ≤ M →
      FS.hitsBad (AllAddressCollision.bad iv pred Q) T l →
      FS.hitsBad (AllAddressCollision.bad iv pred M) T l
  | [], _, _, _, _, h => False.elim h
  | (i, a) :: rest, T, s, hdom, hlen, h => by
      simp only [FS.hitsBad] at h ⊢
      rcases h with ⟨ht, _, hhit⟩ | htail
      · left
        refine ⟨ht, ⟨s, ?_, hdom⟩, hhit⟩
        simp only [List.length_cons] at hlen
        omega
      · right
        apply hitsBad_of_table_bound rest (put T i a) (insert i s)
        · intro b hb
          by_cases hbi : b = i
          · subst hbi; exact Finset.mem_insert_self _ _
          · have htb : T b ≠ none := by
              simpa [put, hbi, Ne.symm hbi] using hb
            exact Finset.mem_insert_of_mem (hdom b htb)
        · have hcard : (insert i s).card ≤ s.card + 1 := Finset.card_insert_le i s
          simp only [List.length_cons] at hlen
          omega
        · exact htail

/-- For any list `l` with `l.length ≤ M`, a `Q`-bounded `Coll` implies an
`M`-bounded `Coll`. -/
theorem coll_of_length_le {iv : State} {Q M : Nat} (l : List (Bytes × State))
    (hlen : l.length ≤ M)
    (h : BinCombinedMerkleCollision.Coll iv Q (l, ())) :
    BinCombinedMerkleCollision.Coll iv M (l, ()) := by
  exact hitsBad_of_table_bound l FS.emptyTable ∅
    (fun _ hb => absurd rfl hb)
    (by simpa using hlen) h

/-- A `Q`-bounded `Coll` in a prefix `l1` implies an `M`-bounded `Coll` in `l1 ++ l2`
whenever `(l1 ++ l2).length ≤ M`. -/
theorem coll_append_right_of_length_le {iv : State} {Q M : Nat}
    (l1 l2 : List (Bytes × State)) (hlen : (l1 ++ l2).length ≤ M)
    (h : BinCombinedMerkleCollision.Coll iv Q (l1, ())) :
    BinCombinedMerkleCollision.Coll iv M (l1 ++ l2, ()) :=
  coll_of_length_le (l1 ++ l2) hlen
    (hitsBad_append_left (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      l1 l2 FS.emptyTable h)

end CollMonotonicity

section ReadDecomposition

variable {Secrets Public Witness Request Publication Sub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

private theorem oracleTable_append
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) :
    oracleTable (L1 ++ L2) = oracleTable L1 ++ oracleTable L2 :=
  List.filterMap_append

private theorem oracleTable_cons_event
    (e : Event Public Request Publication Ctx)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    oracleTable (.event e :: L) = oracleTable L := rfl

/-- Every `(q, a)` entry in `oracleTable (t.run H).2` is consistent with `H`. -/
theorem oracleTable_trace_run_consistent {R : Type} (H : Q → A)
    (t : Trace Public Request Publication Q A Ctx R) :
    ∀ p ∈ oracleTable (t.run H).2, p.2 = H p.1 := by
  induction t with
  | done _ =>
      intro _ hp
      simp [Trace.run, oracleTable] at hp
  | read o q next ih =>
      intro p hp
      simp only [Trace.run, oracleTable, List.filterMap_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · rfl
      · exact ih (H q) p hrest
  | mark e next ih =>
      intro p hp
      rw [Trace.run, oracleTable_cons_event] at hp
      exact ih p hp

/-- The `oracleTable` of `external P origin p st ss` equals `(progRun H p).2`. -/
theorem oracleTable_external_eq_progRun {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore),
      oracleTable ((external P origin p st ss).run H).2 = (progRun H p).2 := by
  induction p with
  | done _ =>
      intro _ _; rfl
  | ask q next ih =>
      intro st ss
      simp only [external, Trace.run, oracleTable, List.filterMap_cons, progRun]
      exact congrArg (List.cons (q, H q))
        (ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss))

private theorem external_run_eq_externalReal_cov {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store) (ss : SimStore),
      let z := (external P origin p st ss).run H
      let w := (externalReal P origin p st).run H
      z.1.1 = w.1.1 ∧ z.1.2.1 = w.1.2 ∧ z.2 = w.2 := by
  induction p with
  | done _ => intro _ _; exact ⟨rfl, rfl, rfl⟩
  | ask q next ih =>
      intro st ss
      have h := ih (H q) (P.observeRead q (H q) st) (P.simObserveRead q (H q) ss)
      simp only [external, externalReal, Trace.run]
      exact ⟨h.1, h.2.1, congrArg (List.cons _) h.2.2⟩

private theorem externalReal_run_fst_cov {R : Type} (origin : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store), ((externalReal P origin p st).run H).1.1 = (progRun H p).1 := by
  induction p with
  | done _ => intro _; rfl
  | ask q next ih =>
      intro st
      simp only [externalReal, Trace.run, progRun]
      exact ih (H q) (P.observeRead q (H q) st)

private theorem externalReal_run_fst_origin_cov {R : Type} (o1 o2 : Origin) (H : Q → A)
    (p : Program Q A R) :
    ∀ (st : Store), ((externalReal P o1 p st).run H).1 = ((externalReal P o2 p st).run H).1 := by
  induction p with
  | done _ => intro _; rfl
  | ask q next ih =>
      intro st
      simp only [externalReal, Trace.run]
      exact ih (H q) (P.observeRead q (H q) st)

private theorem game_askProg_run_cov {R : Type}
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (p : Program Q A R)
    (cont : R → Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      (HonestCall.game P E .real d (askProg p cont) c st ss i j o).run d.oracle =
        let z := (external P .requester p st ss).run d.oracle
        let w := (HonestCall.game P E .real d (cont z.1.1) c z.1.2.1 z.1.2.2 i j o).run d.oracle
        (w.1, z.2 ++ w.2) := by
  induction p with
  | done _ =>
      intro c st ss i j o
      simp only [askProg, external, Trace.run, List.nil_append]
  | ask q next ih =>
      intro c st ss i j o
      simp only [askProg, HonestCall.game, external, Trace.run,
        ih (d.oracle q) c (P.observeRead q (d.oracle q) st) (P.simObserveRead q (d.oracle q) ss) i j o,
        List.cons_append]

private theorem checkedCall_real_eq_checkedCallReal_cov
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    let z1 := (checkedCallReal P d i c r st).run d.oracle
    let z2 := (checkedCall P .real d i c r st ss).run d.oracle
    z1.1.1 = z2.1.1 ∧ z1.1.2 = z2.1.2.1 ∧ z1.2 = z2.2 := by
  dsimp only
  simp only [checkedCallReal, checkedCall]
  by_cases hallow : @decide (P.allowed c r) (P.allowedDecidable c r) = true
  · simp only [hallow, ↓reduceIte, Trace.run, run_bind, List.append_nil, and_self]
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, Trace.run, and_self]

/-- Every `(s, v) ∈ modelSubs ...` has `v = (progRun d.oracle (E.verify (pubOf s))).1`,
and the verifier's read log `(progRun d.oracle (E.verify (pubOf s))).2` appears as a
contiguous slice inside `oracleTable` of the real model run. -/
theorem modelSubs_mem_decompose
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (pubOf : Sub → Publication) (adm : Sub → Bool)
    (d : Draw Secrets Q A Seed)
    (C : CtxCampaign Public Request Publication Sub Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (s : Sub) (v : Bool),
      (s, v) ∈ modelSubs P E pubOf adm d C c st i →
      v = (progRun d.oracle (E.verify (pubOf s))).1 ∧
      ∃ pre suf : List (Q × A),
        oracleTable ((HonestCall.game P E .real d (toModel (Witness := Witness) pubOf adm C)
          c st ss i j o).run d.oracle).2 =
          pre ++ (progRun d.oracle (E.verify (pubOf s))).2 ++ suf := by
  induction C with
  | stop _ =>
      intro _ _ _ _ _ _ _ _ hmem
      simp [modelSubs] at hmem
  | ask q next ih =>
      intro c st ss i j o s v hmem
      simp only [modelSubs] at hmem
      rcases ih (d.oracle q) c (P.observeRead q (d.oracle q) st)
          (P.simObserveRead q (d.oracle q) ss) i j o s v hmem with ⟨hv, pre, suf, hlog⟩
      refine ⟨hv, (q, d.oracle q) :: pre, suf, ?_⟩
      simp only [toModel, HonestCall.game, Trace.run, oracleTable, List.filterMap_cons,
        List.cons_append]
      exact congrArg (List.cons (q, d.oracle q)) hlog
  | call r deliver next ih =>
      intro c st ss i j o s v hmem
      have hcm := checkedCall_real_eq_checkedCallReal_cov P d i c r st ss
      rcases hcm with ⟨hrep, hst, _⟩
      simp only [modelSubs] at hmem
      rw [hrep, hst] at hmem
      rcases ih (if deliver then some ((checkedCall P .real d i c r st ss).run d.oracle).1.1 else none)
          c ((checkedCall P .real d i c r st ss).run d.oracle).1.2.1
          ((checkedCall P .real d i c r st ss).run d.oracle).1.2.2 (i + 1) j o s v hmem
        with ⟨hv, pre, suf, hlog⟩
      refine ⟨hv, oracleTable ((checkedCall P .real d i c r st ss).run d.oracle).2 ++ pre, suf, ?_⟩
      simp only [toModel, HonestCall.game, run_bind, Trace.run]
      rw [oracleTable_append, oracleTable_cons_event, hlog]
      simp only [List.append_assoc]
  | submit code next ih =>
      intro c st ss i j o s v hmem
      have hreqE := external_run_eq_externalReal_cov P .requester d.oracle code st ss
      rcases hreqE with ⟨hsE, hstE, _⟩
      let s0 := ((externalReal P .requester code st).run d.oracle).1.1
      let st' := ((externalReal P .requester code st).run d.oracle).1.2
      let ss' := ((external P .requester code st ss).run d.oracle).1.2.2
      have hverE := external_run_eq_externalReal_cov P (.verifier j) d.oracle (E.verify (pubOf s0)) st' ss'
      have hverOrig := externalReal_run_fst_origin_cov P (.verifier j) (.verifier 0) d.oracle
        (E.verify (pubOf s0)) st'
      have hverFst := externalReal_run_fst_cov P (.verifier 0) d.oracle (E.verify (pubOf s0)) st'
      let v0 := ((externalReal P (.verifier 0) (E.verify (pubOf s0)) st').run d.oracle).1.1
      let st'' := ((externalReal P (.verifier 0) (E.verify (pubOf s0)) st').run d.oracle).1.2
      let ss'' := ((external P (.verifier j) (E.verify (pubOf s0)) st' ss').run d.oracle).1.2.2
      have hver1_eq : ((external P (.verifier j) (E.verify (pubOf s0)) st' ss').run d.oracle).1.1 = v0 :=
        hverE.1.trans (congrArg Prod.fst hverOrig)
      have hverSt_eq : ((external P (.verifier j) (E.verify (pubOf s0)) st' ss').run d.oracle).1.2.1 = st'' :=
        hverE.2.1.trans (congrArg Prod.snd hverOrig)
      have hgame :
          oracleTable ((HonestCall.game P E .real d
            (toModel (Witness := Witness) pubOf adm (.submit code next))
            c st ss i j o).run d.oracle).2 =
          oracleTable ((external P .requester code st ss).run d.oracle).2 ++
          (progRun d.oracle (E.verify (pubOf s0))).2 ++
          oracleTable ((HonestCall.game P E .real d
            (toModel (Witness := Witness) pubOf adm (next (v0 && adm s0)))
            c st'' ss'' i (j + 1) o).run d.oracle).2 := by
        simp only [toModel, game_askProg_run_cov, HonestCall.game, run_bind, Trace.run,
          List.nil_append]
        change oracleTable
          (((external P .requester code st ss).run d.oracle).2 ++
            (((external P (.verifier j)
                (E.verify (pubOf ((external P .requester code st ss).run d.oracle).1.1))
                ((external P .requester code st ss).run d.oracle).1.2.1 ss').run d.oracle).2 ++
              (.event (.submitted j
                (pubOf ((external P .requester code st ss).run d.oracle).1.1)
                ((external P (.verifier j)
                  (E.verify (pubOf ((external P .requester code st ss).run d.oracle).1.1))
                  ((external P .requester code st ss).run d.oracle).1.2.1 ss').run d.oracle).1.1) ::
                ((HonestCall.game P E .real d
                  (toModel (Witness := Witness) pubOf adm
                    (next (((external P (.verifier j)
                      (E.verify (pubOf ((external P .requester code st ss).run d.oracle).1.1))
                      ((external P .requester code st ss).run d.oracle).1.2.1 ss').run d.oracle).1.1 &&
                      adm ((external P .requester code st ss).run d.oracle).1.1)))
                  c
                  ((external P (.verifier j)
                    (E.verify (pubOf ((external P .requester code st ss).run d.oracle).1.1))
                    ((external P .requester code st ss).run d.oracle).1.2.1 ss').run d.oracle).1.2.1
                  ((external P (.verifier j)
                    (E.verify (pubOf ((external P .requester code st ss).run d.oracle).1.1))
                    ((external P .requester code st ss).run d.oracle).1.2.1 ss').run d.oracle).1.2.2
                  i (j + 1) o).run d.oracle).2))) = _
        rw [hsE, hstE, hver1_eq, hverSt_eq]
        rw [oracleTable_append, oracleTable_append, oracleTable_cons_event]
        rw [oracleTable_external_eq_progRun P (.verifier j) d.oracle (E.verify (pubOf s0)) st' ss']
        simp only [List.append_assoc]
        rfl
      simp only [modelSubs] at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        exact ⟨hverFst,
          oracleTable ((external P .requester code st ss).run d.oracle).2,
          oracleTable ((HonestCall.game P E .real d
            (toModel (Witness := Witness) pubOf adm (next (v0 && adm s0)))
            c st'' ss'' i (j + 1) o).run d.oracle).2,
          hgame⟩
      · rcases ih (v0 && adm s0) c st'' ss'' i (j + 1) o s v htail with ⟨hv, pre', suf', hlog'⟩
        refine ⟨hv,
          oracleTable ((external P .requester code st ss).run d.oracle).2 ++
            (progRun d.oracle (E.verify (pubOf s0))).2 ++ pre',
          suf', ?_⟩
        rw [hgame, hlog']
        simp only [List.append_assoc]
  | advance proposed next ih =>
      intro c st ss i j o s v hmem
      simp only [modelSubs] at hmem
      rcases ih (E.contextStep c proposed) st ss i j o s v hmem with ⟨hv, pre, suf, hlog⟩
      refine ⟨hv, pre, suf, ?_⟩
      simp only [toModel, HonestCall.game, Trace.run]
      rw [oracleTable_cons_event]
      exact hlog

end ReadDecomposition

section Cover

variable {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets Public Witness Request ManySpend2.AspisPublication.Publication
  Bytes State Ctx Store SimStore Seed Sample SimSample)

/-- The single ordered list of all `.read` entries (requester, honest sampler/code,
verifier) of the real execution of `toModel pubOf adm C` on draw `d`. -/
def allModelReads {Sub : Type}
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (pubOf : Sub → ManySpend2.AspisPublication.Publication) (adm : Sub → Bool)
    (c : Ctx) (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) : List (Bytes × State) :=
  oracleTable ((HonestCall.execution P E .real c
    (toModel (Witness := Witness) pubOf adm C) d).2)

/-- Collision event on the single ordered read list `allModelReads` (bounded by its own length,
equivalent to `CollEventN` for any `N ≥ allModelReads.length`). -/
def CollEvent {Sub : Type}
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (pubOf : Sub → ManySpend2.AspisPublication.Publication) (adm : Sub → Bool)
    (c : Ctx) (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) : Prop :=
  BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
    (allModelReads P E pubOf adm c C d).length
    (allModelReads P E pubOf adm c C d, ())

/-- Collision event on `allModelReads` with an explicit total read bound `N`. -/
def CollEventN {Sub : Type}
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (pubOf : Sub → ManySpend2.AspisPublication.Publication) (adm : Sub → Bool)
    (N : Nat) (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) : Prop :=
  BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
    (allModelReads P E pubOf adm c C d, ())

/-- Circle-point coincidence event on an admitted submission that the model accepts. -/
def CircleEvent
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (d0 : Input) (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication EntryContext Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) : Prop :=
  ∃ s : EntryContext,
    (s, true) ∈ modelSubs P E (pubOf d0) adm d C c P.initial 0 ∧
    adm s = true ∧
    circlePointsCoincideCtx d0 s d.oracle

/-- Under the six adopted library rows and `ClaimsBoxOK`, `DisagreeSym` on draw `d`
implies `CollEvent` on `allModelReads` or `CircleEvent`. -/
theorem disagreeSym_imp_coll_or_circle
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (hver : ∀ p, E.verify p = verifyI D (ManySpend.RplPrem.toInput rustParser p))
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication EntryContext Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hDis : DisagreeSym P E (pubOf d0) adm rustVerdict c C d) :
    CollEvent P E (pubOf d0) adm c C d ∨ CircleEvent P E d0 c C d := by
  rcases hDis with ⟨s, v, hmem, hne⟩
  rcases modelSubs_mem_decompose P E (pubOf d0) adm d C c P.initial P.simInitial 0 0 0 s v hmem
    with ⟨hv, pre, suf, hlog⟩
  rw [hver (pubOf d0 s)] at hv hlog
  cases hadm : adm s
  · have hr : rustVerdict d.oracle s = false := by
      cases hrv : rustVerdict d.oracle s
      · rfl
      · exfalso
        have ht := rustVerdict_true_adm ContractNe ContractReserve s d.oracle hrv
        rw [hadm] at ht
        exact Bool.noConfusion ht
    exfalso
    apply hne
    simp [hr, hadm]
  · have hne' : rustVerdict d.oracle s ≠ (progRun d.oracle (verifyI D (rustInput d0 s))).1 := by
      simpa [hadm, hv] using hne
    have hall_eq : allModelReads P E (pubOf d0) adm c C d =
        pre ++ (progRun d.oracle (verifyI D (rustInput d0 s))).2 ++ suf := hlog
    have hcons : ∀ p ∈ pre, p.2 = d.oracle p.1 := by
      intro p hp
      have hp_all : p ∈ allModelReads P E (pubOf d0) adm c C d := by
        rw [hall_eq]
        exact List.mem_append_left suf (List.mem_append_left _ hp)
      exact oracleTable_trace_run_consistent d.oracle _ p hp_all
    rcases rust_model_disagreement_single D d0 ContractNe ContractMap ContractAny ContractUnwrap
        ContractReserve ContractClone hBox s d.oracle pre pre.length hcons (Nat.le_refl _)
        hadm hne' with hcoll | ⟨hmod, hco⟩
    · left
      unfold CollEvent
      rw [hall_eq]
      exact coll_append_right_of_length_le
        (pre ++ (progRun d.oracle (verifyI D (rustInput d0 s))).2) suf
        (Nat.le_refl _) hcoll
    · right
      have hv_true : v = true := hv.trans hmod
      exact ⟨s, hv_true ▸ hmem, hadm, hco⟩

/-- Lifting `CollEvent` to `CollEventN` for any total read bound `N ≥ allModelReads.length`. -/
theorem collEvent_imp_collEventN {Sub : Type}
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (pubOf : Sub → ManySpend2.AspisPublication.Publication) (adm : Sub → Bool)
    (N : Nat) (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hN : (allModelReads P E pubOf adm c C d).length ≤ N)
    (h : CollEvent P E pubOf adm c C d) :
    CollEventN P E pubOf adm N c C d :=
  coll_of_length_le (allModelReads P E pubOf adm c C d) hN h

/-- Fixed-`N` version of `disagreeSym_imp_coll_or_circle` when `allModelReads.length ≤ N`. -/
theorem disagreeSym_imp_collEventN_or_circle
    (E : Environment Public Witness ManySpend2.AspisPublication.Publication Bytes State Ctx Seed)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (hver : ∀ p, E.verify p = verifyI D (ManySpend.RplPrem.toInput rustParser p))
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (N : Nat) (c : Ctx)
    (C : CtxCampaign Public Request ManySpend2.AspisPublication.Publication EntryContext Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (hN : (allModelReads P E (pubOf d0) adm c C d).length ≤ N)
    (hDis : DisagreeSym P E (pubOf d0) adm rustVerdict c C d) :
    CollEventN P E (pubOf d0) adm N c C d ∨ CircleEvent P E d0 c C d :=
  (disagreeSym_imp_coll_or_circle P E D d0 hver ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone hBox c C d hDis).imp
    (collEvent_imp_collEventN P E (pubOf d0) adm N c C d hN) id

end Cover

#check @coll_of_length_le
#check @modelSubs_mem_decompose
#check @disagreeSym_imp_coll_or_circle
#check @disagreeSym_imp_collEventN_or_circle

#print axioms coll_of_length_le
#print axioms modelSubs_mem_decompose
#print axioms disagreeSym_imp_coll_or_circle
#print axioms disagreeSym_imp_collEventN_or_circle

end AspisRR.RustJoin
