import PlatformWord
import ComposeReadback49cP
import CpTracePack
import CpLinkRefusal

/-!
# CpAlign Part 2(a) Base: Abstract `HonestCompactPub` Construction from `Stage27` (`CpAlignEmittedBase`)

Proves:
1. `callCode21_published_attempt`: lifts `.published k pub` from `callCode21` to `attemptCode21`.
2. `runOfEmitted` & `nodeValOfEvents`: explicit run-data and Merkle-node constructors.
3. `prelude_accepted_on_runOfEmitted`: exact coupling of `preludeRun26` acceptance to
   `PVSim.Prelude.material` acceptance on `runOfEmitted c pc H k`, plus 480-byte C1 leaf width.
4. `honestCompactPub_of_stage27`: ABSTRACT construction of ALL 16 fields of `HonestCompactPub`
   for any `s : CallInputs21 C D` and `q : Stage27 ... modelPub` given C2 leaf width `128` and
   `SemanticRowsHighZero (priorRecords o)`. Zero unfolding of `CompiledPayment`!
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Causal
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic27P
open PTOP.ComposeReadback47P PTOP.ComposeReadback49P
open PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Repair PTOP.R2L.Asm
open ManySpend.Multi ManySpend.Quick
open CpLink CpTrace

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-! ## 1. Call-to-Attempt Extraction (`callCode21` → `attemptCode21`) -/

theorem callCode21_published_attempt
    {C D : Type} (s : CallInputs21 C D) (H : Hash)
    (fuel k0 : Nat) (store0 : Store) (k : Nat) (pub : Publication)
    (hpub : (eval H (callCode21 s fuel k0 store0)).2.outcome = .published k pub) :
    k0 ≤ k ∧ k < k0 + fuel ∧
    ∃ st_k : Store, (eval H (attemptCode21 s k st_k)).2.outcome = .published pub := by
  induction fuel generalizing k0 store0 with
  | zero =>
    simp [callCode_eval21, callAnswers21] at hpub
  | succ n ih =>
    rw [callCode_eval21] at hpub
    dsimp only [callAnswers21] at hpub
    cases ho : (attemptAnswers21 H s k0 store0).2.outcome with
    | refused _ =>
      rw [ho] at hpub
      dsimp only [prependAttempt21] at hpub
      have hpub' : (eval H (callCode21 s n (k0 + 1) (attemptAnswers21 H s k0 store0).2.store)).2.outcome =
          .published k pub := by
        rw [callCode_eval21]; exact hpub
      obtain ⟨hge, hlt, st_k, hatt⟩ := ih (k0 + 1) (attemptAnswers21 H s k0 store0).2.store hpub'
      exact ⟨by omega, by omega, st_k, hatt⟩
    | terminal why =>
      simp [terminalCall21, terminalOutcome21, ho] at hpub
    | published p =>
      simp only [terminalCall21, terminalOutcome21, ho, CallOutcome21.published.injEq] at hpub
      obtain ⟨rfl, rfl⟩ := hpub
      exact ⟨le_refl _, by omega, store0, ho⟩

/-! ## 2. Explicit `runOfEmitted` and `nodeValOfEvents` Constructions -/

/-- Explicit 8-attempt `(Context × Secrets)` sequence extracted from `(c, pc, H)`. -/
def runOfEmitted (c : CompiledPayment) (pc : PC50) (H : Hash) :
    Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets := fun j =>
  let pubBytes := (attemptInput c pc).publicInput.pubBytes
  let dig := H (ExtraFrame.statement pubBytes).address
  let sec := match PVSim.Prelude.getSecrets (coinsOf50 pc j) (c.effects.data j.val).available with
    | .ok s => s
    | .error _ => ⟨pc (j, .nonce), pc (j, .root 0), pc (j, .saltSeed 0)⟩
  let bind := H (ExtraFrame.precommit pubBytes 2 dig sec.nonce).address
  (⟨dig, bind, sec.nonce⟩, sec)

/-- Explicit Merkle tree node oracle for trees `0 = C1`, `1 = C2`, `2 = folded` read directly
from the PVSim event list `es`. -/
def nodeValOfEvents (es : List SEvent) : Nat → Nat × Nat → Array U8 32#usize
  | 0, (d, pos) => PTOP.R2L.sourceState ((nodeData8 es .C1 d pos).getD zero)
  | 1, (d, pos) => PTOP.R2L.sourceState ((nodeData8 es .C2 d pos).getD zero)
  | _, (d, pos) => PTOP.R2L.sourceState ((nodeData8 es .folded d pos).getD zero)

/-! ## 3. Prelude Accepted → `PVSim.Prelude.material` Accepted on `runOfEmitted` -/

theorem prelude_accepted_on_runOfEmitted
    (c : CompiledPayment) (pc : PC50) (H : Hash) (k : Fin 8) (st_k : Store) (ready : Ready)
    (hacc : (preludeRun26 H (attemptInput27 H (attemptInput c pc) k.val st_k)
      (attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k)).2.outcome = .Accepted ready) :
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k.val st_k
    let run := runOfEmitted c pc H k
    PVSim.Prelude.getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok run.2 ∧
    (∃ (ns : Store) (readyRaw : Ready),
      PVSim.Prelude.reserve run.1.digest run.2.nonce st_k = some ns ∧
      (PVSim.Prelude.material H (eraseEncoder d.encoder) d.witness run.1 run.2 ns).outcome = .Accepted readyRaw ∧
      finiteReady readyRaw = ready ∧
      (∀ i, ready.payload i = readyRaw.payload i) ∧
      (∀ i, i < 2 ^ 18 → ready.c1Salt i = readyRaw.c1Salt i) ∧
      (∀ i, i < 2 ^ 18 → ready.c2Salt i = readyRaw.c2Salt i)) ∧
    (∀ i, (ready.payload i).length = 480) := by
  intro d run
  have hcoins : d.coins = coinsOf50 pc k := by
    simp [d, attemptData7, backbone21, attemptInput, withCoins50, k.isLt]
  have hav : d.available = (c.effects.data k.val).available := by
    simp [d, attemptData7, backbone21, attemptInput, withCoins50, k.isLt, rowOf_available]
  have hvar : d.variant = 2 := rfl
  have hst : d.store = st_k := rfl
  have h1 : (eval H (preludeCode ⟨(attemptInput c pc).publicInput, d.variant⟩ d.witness d.coins
      d.encoder d.available d.store)).2.outcome = .Accepted ready := hacc
  rw [preludeCode_eval] at h1
  dsimp only [finiteResult, finiteOutcome] at h1
  cases hpo : (prelude ⟨(attemptInput c pc).publicInput, d.variant⟩ d.witness d.coins H
      (eraseEncoder d.encoder) d.available d.store).outcome with
  | Rejected why => rw [hpo] at h1; cases h1
  | Accepted readyRaw =>
    rw [hpo] at h1
    have hfin : finiteReady readyRaw = ready := by injection h1
    unfold prelude at hpo
    rw [hcoins, hav, hvar, hst] at hpo
    cases hgs : PVSim.Prelude.getSecrets (coinsOf50 pc k) (c.effects.data k.val).available with
    | error os => rw [hgs] at hpo; cases hpo
    | ok sec =>
      rw [hgs] at hpo
      dsimp only at hpo
      have hrun2 : run.2 = sec := by simp [run, runOfEmitted, hgs]
      have hrun1 : run.1 = ⟨answer H (.statement (attemptInput c pc).publicInput.pubBytes),
          answer H (.precommit (attemptInput c pc).publicInput.pubBytes 2
            (answer H (.statement (attemptInput c pc).publicInput.pubBytes)) sec.nonce),
          sec.nonce⟩ := by simp [run, runOfEmitted, hgs, answer]
      cases hres : PVSim.Prelude.reserve
          (answer H (.statement (attemptInput c pc).publicInput.pubBytes)) sec.nonce st_k with
      | none => rw [hres] at hpo; cases hpo
      | some ns =>
        rw [hres] at hpo
        dsimp only at hpo
        have hmat : (PVSim.Prelude.material H (eraseEncoder d.encoder) d.witness run.1 run.2 ns).outcome =
            .Accepted readyRaw := by rw [hrun1, hrun2]; exact hpo
        have hpay_eq : ∀ i, ready.payload i = readyRaw.payload i := fun i => by rw [← hfin]; rfl
        have hc1_eq : ∀ i, i < 2 ^ 18 → ready.c1Salt i = readyRaw.c1Salt i := fun i hi => by
          have hi' : i < 262144 := hi
          rw [← hfin]; simp [finiteReady, finiteSalts, answerAt, List.getElem?_map, List.getElem?_range hi']
        have hc2_eq : ∀ i, i < 2 ^ 18 → ready.c2Salt i = readyRaw.c2Salt i := fun i hi => by
          have hi' : i < 262144 := hi
          rw [← hfin]; simp [finiteReady, finiteSalts, answerAt, List.getElem?_map, List.getElem?_range hi']
        have hwidth : ∀ i, (ready.payload i).length = 480 := fun i => by
          rw [hpay_eq i]
          exact material_widths H d.encoder d.witness run.1 run.2 ns readyRaw hmat i
        refine ⟨congrArg Except.ok hrun2.symm,
          ⟨ns, readyRaw, by rw [hrun1, hrun2]; exact hres, hmat, hfin, hpay_eq, hc1_eq, hc2_eq⟩,
          hwidth⟩

/-! ## 4. Record Lengths & Abstract `HonestCompactPub` Construction -/

theorem rawQ23_length (q : Q4) : (rawQ23 q).length = 16 := by
  unfold rawQ23
  rw [List.length_flatMap]
  have h4 : ∀ i ∈ List.finRange 4, (le (q i).val 4).length = 4 := fun _ _ => by simp [le]
  rw [List.map_congr_left h4, List.map_const', List.sum_replicate, List.length_finRange]
  rfl

theorem encodeC223_length
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base)
    (tower : PTOP.LinkModel.TowerBasis base)
    (rep : _root_.Equiv Q4 F)
    (pre : PTOP.EarlyRows.Columns F 10) (index : Nat) (variant : R0P.Variant)
    (domain : Nat → F × F)
    (r : Ready21) (hs : List Semantic.Q) (i : Nat) :
    (encodeC223 pivot g base layout words tower rep pre index variant domain r hs i).length = 128 := by
  simp [encodeC223, List.length_flatMap, List.length_append, rawQ23_length]

private theorem closedOpening6_success_records
    {C : Type} (a : Arith5 C) (m : Material5) (x : AspisRR.Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State)
    (hcut : (closedOpening6 a m x H v s attempt ctx seed).cut = .success) :
    let op := closedOpening6 a m x H v s attempt ctx seed
    ∃ (p27 p28 p29 p30 p31 : Bytes),
      (op.first.map (fun b => PublishedRecord8.mk b.row b.payload) ++
       (op.second.toList.map fun b => PublishedRecord8.mk b.row b.payload) ++
       (op.queries.toList.map fun q => PublishedRecord8.mk 31 q.payload)) =
      [⟨27, p27⟩, ⟨28, p28⟩, ⟨29, p29⟩, ⟨30, p30⟩, ⟨31, p31⟩] ∧
      p27.length = 29 * 32 ∧ p28.length = 32 ∧ p29.length = 224 ∧
      p30.length = 256 ∧ p31.length = 2048 := by
  intro op
  dsimp only [op] at hcut ⊢
  unfold closedOpening6 at hcut ⊢
  split_ifs at hcut with hv
  · simp [emptyOpening6] at hcut
  · rw [if_neg hv]
    dsimp only at hcut ⊢
    generalize hw : a.weights (restrictMaterial5 m) _ = wOpt at hcut ⊢
    cases wOpt with
    | none => simp at hcut
    | some w =>
      dsimp only at hcut ⊢
      generalize hev : a.evaluate _ = wordOpt at hcut ⊢
      cases wordOpt with
      | none => simp at hcut
      | some word =>
        dsimp only at hcut ⊢
        generalize hqr : (queryAnswers5 H _ _).outcome = qrOut at hcut ⊢
        cases qrOut with
        | exhausted _ => simp at hcut
        | accepted qs st =>
          dsimp only
          simp only [emptyOpening6, blockAnswers5, queryAnswers5, List.map_cons, List.map_nil,
            Option.toList_some, List.cons_append, List.nil_append, List.append_assoc]
          refine ⟨_, _, _, _, _, rfl, (a.encode _).2, (a.encode _).2, (a.encode _).2, ?_, (a.encode _).2⟩
          rw [List.length_append, bytes_length, (a.encode _).2]

private theorem find?_append_left_false {α : Type} (p : α → Bool) (A B : List α)
    (hA : ∀ a ∈ A, p a = false) :
    (A ++ B).find? p = B.find? p := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?_cons, hA a List.mem_cons_self]
    exact ih (fun x hx => hA x (List.mem_cons_of_mem a hx))

private theorem find?_append_right_false {α : Type} (p : α → Bool) (A B : List α)
    (hB : ∀ b ∈ B, p b = false) :
    (A ++ B).find? p = A.find? p := by
  induction A with
  | nil =>
    simp only [List.nil_append, List.find?_nil]
    rw [List.find?_eq_none]
    intro b hb; rw [hB b hb]; simp
  | cons a rest ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a <;> simp [ih]

private theorem openingsMatchTree_of_assemble8
    (es : List SEvent) (qs : List Nat) (t : Tree) (tid : Nat)
    (htid : (tid = 0 ∧ t = .C1) ∨ (tid = 1 ∧ t = .C2) ∨ (tid = 2 ∧ t = .folded))
    (f : Nat → Nat) :
    OpeningsMatchTree (qs.map fun q => openingData8 es t (f q)) (nodeValOfEvents es tid) := by
  intro op hop d hd
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hop
  rw [openingData8_sibling es t (f q) d hd, Option.getD_some]
  change bytes ((nodeData8 es t d (siblingIndex8 (f q / 2 ^ d))).getD zero) =
    (nodeValOfEvents es tid (d, siblingIndex8 (f q / 2 ^ d))).val.map PTOP.R2L.sourceByte
  rcases htid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (PTOP.R2L.sourceState_bytes _).symm
  · exact (PTOP.R2L.sourceState_bytes _).symm
  · exact (PTOP.R2L.sourceState_bytes _).symm

theorem priorRecords_rows_lt27 (o : Result6)
    (hr4 : ∀ z ∈ o.priorResult.rows, z.row < 27) :
    ∀ rec ∈ priorRecords o, rec.row < 27 := by
  intro rec hrec
  unfold priorRecords at hrec
  rcases List.mem_append.mp hrec with h14 | hsem
  · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp h14
    cases e with
    | ordinary ord =>
      cases ord with
      | query q' _ _ _ _ =>
        cases q' with
        | semantic _ r _ p =>
          dsimp only at he
          split_ifs at he with hr
          injection he with hrec_eq
          rw [← hrec_eq, hr]; dsimp only; omega
        | _ => simp at he
      | _ => simp at he
    | _ => simp at he
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hsem
    exact hr4 z hz

/-- Abstract `HonestCompactPub` + guard-pass theorem for ANY `s : CallInputs21 C D`.
Zero unfolding of `CompiledPayment`! -/
theorem honestCompactPub_of_stage27
    {C D : Type} (s : CallInputs21 C D) (H : Hash) (k : Nat) (st_k : Store)
    (modelPub : Publication)
    (hp : (eval H (attemptCode21 s k st_k)).2.outcome = .published modelPub)
    (q : Stage27 H (attemptInput27 H s k st_k) (attemptData7 (backbone21 s).data k st_k) modelPub)
    (hc1_width : ∀ i, (q.ready.payload i).length = 480)
    (hc2_width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (hr4_lt : ∀ z ∈ (body27 H (attemptInput27 H s k st_k) (attemptData7 (backbone21 s).data k st_k)).2.priorResult.rows, z.row < 27)
    (hhigh_prior : SemanticRowsHighZero (priorRecords (body27 H (attemptInput27 H s k st_k) (attemptData7 (backbone21 s).data k st_k)).2)) :
    let es := (body27 H (attemptInput27 H s k st_k) (attemptData7 (backbone21 s).data k st_k)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree
    HonestCompactPub modelPub (nodeValOfEvents es) ∧
    s.traceGuard q.received = true ∧
    s.guard4 q.received = true ∧
    s.publicCheck q.received = true := by
  let s7 := attemptInput27 H s k st_k
  let d := attemptData7 (backbone21 s).data k st_k
  let o := (body27 H s7 d).2
  let es := o.priorResult.priorCall.privateRun.events ++ q.op.tree
  obtain ⟨m5, ctx5, seed5, st5, _, hop5⟩ := body_opening26 H s7 d q.op q.opening
  have ev5 := openingCode_eval (backbone21 s).arith5 m5 s.publicInput H d.variant st5
    (nonceId d.coins.1) ctx5 seed5
  have hop_eq : q.op = closedOpening6 (backbone21 s).arith5 m5 s.publicInput H d.variant st5
      (nonceId d.coins.1) ctx5 seed5 := hop5.trans (congrArg Prod.snd ev5)
  have hcut5 : (closedOpening6 (backbone21 s).arith5 m5 s.publicInput H d.variant st5
      (nonceId d.coins.1) ctx5 seed5).cut = .success := by rw [← hop_eq]; exact q.op_cut
  have hch5 : challenges7 q.sem q.sc q.circ (closedOpening6 (backbone21 s).arith5 m5 s.publicInput H d.variant st5
      (nonceId d.coins.1) ctx5 seed5) = some q.received := by rw [← hop_eq]; exact q.challenges
  obtain ⟨hqlen, hqofn, hqlt_fin⟩ := published_queries24 (backbone21 s).arith5 m5 s.publicInput H d.variant st5
    (nonceId d.coins.1) ctx5 seed5 q.sem q.sc q.circ q.received hcut5 hch5
  have hqbounds : ∀ q0 ∈ q.received.queries, q0 < 2 ^ 18 ∧ q0 / 4 < 2 ^ 16 := by
    intro q0 hq0
    rw [← hqofn] at hq0
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq0
    exact hqlt_fin i
  obtain ⟨p27, p28, p29, p30, p31, hopen_recs, hp27, hp28, hp29, hp30, hp31⟩ :=
    closedOpening6_success_records (backbone21 s).arith5 m5 s.publicInput H d.variant st5
      (nonceId d.coins.1) ctx5 seed5 hcut5
  rw [← hop_eq] at hopen_recs
  have hrecs_eq : modelPub.records = priorRecords o ++
      [⟨27, p27⟩, ⟨28, p28⟩, ⟨29, p29⟩, ⟨30, p30⟩, ⟨31, p31⟩] := by
    have := congrArg Publication.records q.publication
    rw [this]
    unfold assemble8 priorRecords
    dsimp only
    simp only [List.append_assoc] at hopen_recs ⊢
    rw [← hopen_recs]
    rfl
  have hprior_lt : ∀ rec ∈ priorRecords o, rec.row < 27 := priorRecords_rows_lt27 o hr4_lt
  have hrec_lt27 : ∀ r < 27, recordPayload modelPub.records r = recordPayload (priorRecords o) r := by
    intro r hr
    unfold recordPayload
    rw [hrecs_eq, find?_append_right_false]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have hrec_27 : recordPayload modelPub.records 27 = p27 := by
    unfold recordPayload; rw [hrecs_eq, find?_append_left_false]; rfl
    intro a ha; have := hprior_lt a ha; simp; omega
  have hrec_28 : recordPayload modelPub.records 28 = p28 := by
    unfold recordPayload; rw [hrecs_eq, find?_append_left_false]; rfl
    intro a ha; have := hprior_lt a ha; simp; omega
  have hrec_29 : recordPayload modelPub.records 29 = p29 := by
    unfold recordPayload; rw [hrecs_eq, find?_append_left_false]; rfl
    intro a ha; have := hprior_lt a ha; simp; omega
  have hrec_30 : recordPayload modelPub.records 30 = p30 := by
    unfold recordPayload; rw [hrecs_eq, find?_append_left_false]; rfl
    intro a ha; have := hprior_lt a ha; simp; omega
  have hrec_31 : recordPayload modelPub.records 31 = p31 := by
    unfold recordPayload; rw [hrecs_eq, find?_append_left_false]; rfl
    intro a ha; have := hprior_lt a ha; simp; omega
  obtain ⟨_, hc1_leaf, _⟩ := c1_events47 H s k st_k modelPub q
  obtain ⟨_, hc2_leaf, _⟩ := c2_events49 H s k st_k modelPub q
  obtain ⟨df, word, _, _, _, _, _, _, hpay_f, _, _, htree_f⟩ := opening_block49 H s k st_k modelPub q
  obtain ⟨_, hf_leaf, _⟩ := folded_events49 H s k st_k modelPub q df htree_f
  have hq_eq : modelPub.queries = q.received.queries := pub_queries47 H s k st_k modelPub q
  have hops_eq : modelPub.openings = q.received.queries.map (fun q0 =>
      QueryOpening8.mk q0 (openingData8 es .C1 q0) (openingData8 es .C2 q0) (openingData8 es .folded (q0 / 4))) :=
    pub_openings47 H s k st_k modelPub q
  have hguards : s.traceGuard q.received = true ∧ s.guard4 q.received = true ∧ s.publicCheck q.received = true := by
    have hbody := attempt_body26 H s k st_k
    rw [hbody] at hp
    change (finishAttempt21 s d (paddingAt14m H (backbone21 s) (padding21 s) d)
      (body27 H s7 d).1 (body27 H s7 d).2).outcome = .published modelPub at hp
    have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper s7.padding
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5
    change prefixRun7 d s.publicInput (body27 H s7 d).1 s.helper s7.padding
      (backbone21 s).encodeC2 (backbone21 s).maskSum = _ at hid
    have hacc_pre : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder
        d.available d.store)).2.outcome = .Accepted q.ready := q.accepted
    have hpre_rec : (prefixRun7 d s.publicInput (body27 H s7 d).1 s.helper s7.padding
        (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted q.ready := by
      rw [hid]; simp only [prefixExecution9, eval_bind, hacc_pre, eval_done26]
    have hsem_rec : (prefixRun7 d s.publicInput (body27 H s7 d).1 s.helper s7.padding
        (backbone21 s).encodeC2 (backbone21 s).maskSum).2 =
        some (semanticRun26 H s7 d q.ready).2 := by
      rw [hid]; simp only [prefixExecution9, eval_bind, hacc_pre, eval_done26]; rfl
    unfold finishAttempt21 at hp
    dsimp only at hp
    change (match (prefixRun7 d s.publicInput (body27 H s7 d).1 s.helper s7.padding
        (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome,
        (prefixRun7 d s.publicInput (body27 H s7 d).1 s.helper s7.padding
        (backbone21 s).encodeC2 (backbone21 s).maskSum).2 with
      | .Rejected why, _ => preludeFailure21 why
      | .Accepted _, none => .terminal .helperPublic
      | .Accepted _, some run => match run.outcome with
        | .stopped why => semanticFailure21 why
        | .success sem => match (body27 H s7 d).2.priorResult.cut with
          | .prefix => .terminal .helperPublic
          | .sumcheck (.boundary r) => .terminal (.boundary ⟨r % 10, Nat.mod_lt _ (by omega)⟩)
          | .sumcheck .terminal => .terminal .terminal
          | .sumcheck (.extraMask _) => .refused .extraMask9
          | .equalCirclePoints => .refused .equalCirclePoints
          | .success => match (body27 H s7 d).2.opening with
            | none => .terminal .helperPublic
            | some op => match op.cut with
              | .variant => .terminal .helperPublic
              | .weightsAllocation => .terminal .weightsAllocation
              | .evaluationAllocation => .terminal .evaluationAllocation
              | .queryExhausted => .refused .queryExhausted
              | .success => match (body27 H s7 d).2.priorResult.sumcheck, (body27 H s7 d).2.priorResult.circle with
                | some sc, some circ => match challenges7 sem sc circ op with
                  | none => .terminal .helperPublic
                  | some c => postQuery21 s c (assemble8 (body27 H s7 d).2 op c.queries)
                | _, _ => .terminal .helperPublic) = .published modelPub at hp
    rw [hpre_rec, hsem_rec] at hp
    dsimp only at hp
    rw [q.semantic] at hp
    dsimp only at hp
    rw [q.body_cut] at hp
    dsimp only at hp
    rw [q.opening] at hp
    dsimp only at hp
    rw [q.op_cut] at hp
    dsimp only at hp
    rw [q.sumcheck, q.circle] at hp
    dsimp only at hp
    rw [q.challenges] at hp
    dsimp only at hp
    unfold postQuery21 at hp
    by_cases h1 : s.traceGuard q.received = true
    · rw [h1] at hp
      by_cases h2 : s.guard4 q.received = true
      · rw [h2] at hp
        by_cases h3 : s.publicCheck q.received = true
        · exact ⟨h1, h2, h3⟩
        · simp [h3] at hp
      · simp [h2] at hp
    · simp [h1] at hp
  refine ⟨?_, hguards.1, hguards.2.1, hguards.2.2⟩
  refine
    { highZero := fun r hr14 hr26 => by
        rw [hrec_lt27 r (by omega)]
        exact hhigh_prior r hr14 hr26
      r27_len := by rw [hrec_27]; exact hp27
      r28_len := by rw [hrec_28]; exact hp28
      r29_len := by rw [hrec_29]; exact hp29
      r30_len := by rw [hrec_30]; exact hp30
      r31_len := by rw [hrec_31]; exact hp31
      q_len := by rw [hq_eq]; exact hqlen
      q_lt := fun q0 hq0 => by rw [hq_eq] at hq0; exact (hqbounds q0 hq0).1
      ops_len := by rw [hops_eq, List.length_map]; exact hqlen
      ops_c1_len := fun op hop => by
        rw [hops_eq] at hop
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hop
        rw [openingData8_leaf es .C1 q0 _ (hc1_leaf q0 (hqbounds q0 hq0).1)]
        exact hc1_width q0
      ops_c2_len := fun op hop => by
        rw [hops_eq] at hop
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hop
        rw [openingData8_leaf es .C2 q0 _ (hc2_leaf q0 (hqbounds q0 hq0).1)]
        exact hc2_width (restrictReady q.ready) q.sem.helper q0
      ops_f_len := fun op hop => by
        rw [hops_eq] at hop
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hop
        have hq4 : q0 / 4 < 2 ^ 18 := by have := (hqbounds q0 hq0).2; omega
        rw [openingData8_leaf es .folded (q0 / 4) _ (hf_leaf (q0 / 4) hq4)]
        dsimp only
        rw [hpay_f (q0 / 4)]
        exact foldedPayload5_width _ word (q0 / 4)
      ops_pos := fun i ho hq => by
        simp only [hops_eq, hq_eq, List.getElem_map]
        exact ⟨rfl, rfl, rfl⟩
      tree_c1 := by
        rw [hops_eq, List.map_map]
        exact openingsMatchTree_of_assemble8 es q.received.queries .C1 0 (Or.inl ⟨rfl, rfl⟩) id
      tree_c2 := by
        rw [hops_eq, List.map_map]
        exact openingsMatchTree_of_assemble8 es q.received.queries .C2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) id
      tree_f := by
        rw [hops_eq, List.map_map]
        exact openingsMatchTree_of_assemble8 es q.received.queries .folded 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (· / 4) }

#print axioms callCode21_published_attempt
#print axioms prelude_accepted_on_runOfEmitted
#print axioms encodeC223_length
#print axioms honestCompactPub_of_stage27

end CpAlign
end
