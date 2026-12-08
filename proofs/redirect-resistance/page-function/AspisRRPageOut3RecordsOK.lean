import AspisRRPageOut3PrepParse
import AspisRRPageOut3FreshSim

/-!
# AspisRRPageOut3RecordsOK — `CompactPrepRecordsOK` for `MultiRpl` Calls & `install` Agreement

Proves:
1. `compactPrepRecordsOK_of_recordsOf50`: every `recordsOf50` for `(compiledRow c).protocol`
   satisfies `CompactPrepRecordsOK`.
2. `compactPrepRecordsOK_of_callDraw`: every `.inr (some (j_sel, pub, replay))` outcome of
   `ManySpend.PublicSampler.callDraw` for `(compiledRows schedule j).protocol` satisfies
   `CompactPrepRecordsOK pub.records` (and hence `CompactPrepRecordsOK (replacePublication tr' pub).records`).
3. `bytesToSlice_map_sourceByte`: `bytesToSlice bs = some s → s.val.map Asm.sourceByte = bs`.
4. `agreesWithTranscriptLog_of_install_clean`: if `¬ ProgrammingFailure` on an `install`,
   or more generally if `¬ Incons L` and `L` is disjoint from `s2.reads` and `s2.patches`,
   then `(install owner (L ++ rest) s2).1` satisfies `AgreesWithTranscriptLog`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3RecordsOK

open Classical
open Aeneas Aeneas.Std ProverAspis
open PTOP PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Asm PTOP.R2L.Facts
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeReadback50P PTOP.ComposeFactor33P
open PTOP.ComposeChallenge40P PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.CallLawPivot PTOP.AspisPrivacyCertificate50P V1Close
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.PublicSampler
open AspisRRPageOut AspisRRPageOut3PrepProg AspisRRPageOut3PrepParse AspisRRPageOut3FreshSim

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. `encodeQ23` and `encodeE23` High-Half-Zero Helpers -/

private theorem flatMap_uniform_getElem {α β : Type} [Inhabited β]
    (l : List α) (f : α → List β) (w : Nat) (hw : 0 < w)
    (hf : ∀ a ∈ l, (f a).length = w) :
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < w),
      (l.flatMap f)[w * i + j]! = (f (l[i]'hi))[j]! := by
  induction l with
  | nil => intro i _ hi; cases hi
  | cons a tl ih =>
    intro i j hi hj
    have hfa : (f a).length = w := hf a List.mem_cons_self
    have hft : ∀ x ∈ tl, (f x).length = w := fun x hx => hf x (List.mem_cons_of_mem a hx)
    have hfl_len : (tl.flatMap f).length = w * tl.length := by
      rw [List.length_flatMap]
      have : tl.map (fun x => (f x).length) = List.replicate tl.length w := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        have hkt : k < tl.length := by simpa using hk1
        simp [hft tl[k] (List.getElem_mem hkt)]
      rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have hlt : j < (f a ++ tl.flatMap f).length := by rw [List.length_append, hfa]; omega
      rw [getElem!_pos _ j hlt, List.getElem_append_left (by rw [hfa]; exact hj),
        getElem!_pos _ j (by rw [hfa]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
      have hmul : w * (i' + 1) = w * i' + w := Nat.mul_succ w i'
      have hlt : w * (i' + 1) + j < (f a ++ tl.flatMap f).length := by
        rw [List.length_append, hfa, hfl_len, hmul]
        have hle : w * (i' + 1) ≤ w * tl.length := Nat.mul_le_mul_left w hi'
        rw [hmul] at hle; omega
      have hge : (f a).length ≤ w * (i' + 1) + j := by rw [hfa, hmul]; omega
      rw [getElem!_pos (f a ++ tl.flatMap f) (w * (i' + 1) + j) hlt, List.getElem_append_right hge]
      have hsub : w * (i' + 1) + j - (f a).length = w * i' + j := by rw [hfa, hmul]; omega
      have hlt_tl : w * i' + j < (tl.flatMap f).length := by
        rw [hfl_len]
        have hle : w * (i' + 1) ≤ w * tl.length := Nat.mul_le_mul_left w hi'
        rw [hmul] at hle; omega
      have hget : (tl.flatMap f)[w * (i' + 1) + j - (f a).length]'(by rw [hsub]; exact hlt_tl) =
          (tl.flatMap f)[w * i' + j]! := by
        rw [getElem!_pos (tl.flatMap f) (w * i' + j) hlt_tl]; congr 1
      rw [hget]
      exact ih hft i' j hi' hj

private theorem encodeQ23_highZero {n : Nat} (v : Values4 n) :
    ∀ i < n, ∀ k, 16 ≤ k → k < 32 → (encodeQ23 v).val[32 * i + k]! = ⟨0, by omega⟩ := by
  intro i hi k hk1 hk2
  unfold encodeQ23
  have h1 := flatMap_uniform_getElem (List.finRange n) (fun j => Semantic.wide (v j)) 32 (by decide)
    (fun j _ => by simp [Semantic.wide, le]) i k (by simp [hi]) hk2
  rw [h1]
  simp only [List.getElem_finRange, Fin.cast_mk, Semantic.wide]
  have hlen16 : ((List.finRange 4).flatMap (fun m => le (v ⟨i, hi⟩ m).val 4)).length = 16 := by
    simp [le, List.length_flatMap]
  have hlt : k < (((List.finRange 4).flatMap (fun m => le (v ⟨i, hi⟩ m).val 4)) ++
      List.replicate 16 (0 : Fin 256)).length := by
    rw [List.length_append, hlen16, List.length_replicate]; omega
  rw [getElem!_pos _ k hlt, List.getElem_append_right (by rw [hlen16]; exact hk1),
    List.getElem_replicate]
  rfl

private theorem encodeE23_highZero {n : Nat} (v : Vector5 n)
    (hz : ∀ (i : Fin n) (m : Fin 8), 4 ≤ m.val → (v i m).val = 0) :
    ∀ i < n, ∀ k, 16 ≤ k → k < 32 → (encodeE23 v).val[32 * i + k]! = ⟨0, by omega⟩ := by
  intro i hi k hk1 hk2
  unfold encodeE23
  have h1 := flatMap_uniform_getElem (List.finRange n)
    (fun j => (List.finRange 8).flatMap (fun m => le (v j m).val 4)) 32 (by decide)
    (fun j _ => by simp [le, List.length_flatMap]) i k (by simp [hi]) hk2
  rw [h1]
  simp only [List.getElem_finRange, Fin.cast_mk]
  have h2 := flatMap_uniform_getElem (List.finRange 8)
    (fun m => le (v ⟨i, hi⟩ m).val 4) 4 (by decide)
    (fun m _ => by simp [le]) (k / 4) (k % 4) (by simp; omega) (by omega)
  have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  rw [hdiv] at h2
  rw [h2]
  simp only [List.getElem_finRange, Fin.cast_mk]
  have hm4 : 4 ≤ (⟨k / 4, by omega⟩ : Fin 8).val := by simp; omega
  have hv0 : (v ⟨i, hi⟩ ⟨k / 4, by omega⟩).val = 0 := hz ⟨i, hi⟩ ⟨k / 4, by omega⟩ hm4
  rw [hv0]
  have hrem : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases (k % 4) <;> rfl

private theorem wideEmbedding_highZero (c : CompiledPayment) (x : FieldInstance54.QM31) (m : Fin 8)
    (hm : 4 ≤ m.val) :
    ((compiledRow c).protocol.ext.symm ((compiledRow c).protocol.g.embedding x) m).val = 0 := by
  change (FieldInstance54.wideLimbEquiv.symm (algebraMap FieldInstance54.QM31 FieldInstance54.WideE x) m).val = 0
  have hnot : ¬ (m.val < 4) := by omega
  simp only [FieldInstance54.wideLimbEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
  have him0 : (algebraMap FieldInstance54.QM31 FieldInstance54.WideE x).im = 0 := rfl
  rw [him0]
  have hidx : m.val - 4 < 4 := by omega
  have h0 : FieldInstance54.qm31ToLimbs (0 : FieldInstance54.QM31) ⟨m.val - 4, hidx⟩ = 0 := by
    have hq : FieldInstance54.qm31ToLimbs (0 : FieldInstance54.QM31) = fun _ => 0 := by
      funext j; fin_cases j <;> simp [FieldInstance54.qm31ToLimbs, FieldInstance54.m31Res]
    rw [hq]
  rw [h0]; rfl

/-! ## 2. `CompactPrepRecordsOK` for `recordsOf50` and `callDraw` -/

private theorem recordPayload_recordsOf50
    {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (Dd : Full F E 10 64 22) (root : State) :
    let recs := recordsOf50 g rep ext Dd root
    recordPayload recs 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm Dd.1.1)).val ∧
    (∀ i : Fin 10, recordPayload recs (15 + i.val) =
      (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 i) k))).val) ∧
    recordPayload recs 25 = (encodeQ23 (fun k => rep.symm (flattenClaims23 Dd.1.2.2 k))).val ∧
    recordPayload recs 26 = (encodeQ23 (fun l => rep.symm (Dd.2.1 0 l))).val ∧
    recordPayload recs 27 = (encodeE23 (fun l => ext.symm (g.embedding (Dd.2.1 1 l)))).val ∧
    recordPayload recs 28 = (encodeE23 (fun _ : Fin 1 => ext.symm Dd.2.2.1)).val ∧
    recordPayload recs 29 = (encodeE23 (fun k => ext.symm (Dd.2.2.2.2.1 k))).val ∧
    recordPayload recs 30 = bytes root ++ (encodeE23 (fun k => ext.symm (Dd.2.2.2.2.2.1 k))).val ∧
    recordPayload recs 31 = (encodeE23 (fun k => ext.symm (Dd.2.2.2.2.2.2.1 k))).val := by
  dsimp only
  have hofFn : List.ofFn (fun i : Fin 10 => PublishedRecord8.mk (15 + i.val)
      (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 i) k))).val) =
    [PublishedRecord8.mk 15 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 0) k))).val,
     PublishedRecord8.mk 16 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 1) k))).val,
     PublishedRecord8.mk 17 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 2) k))).val,
     PublishedRecord8.mk 18 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 3) k))).val,
     PublishedRecord8.mk 19 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 4) k))).val,
     PublishedRecord8.mk 20 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 5) k))).val,
     PublishedRecord8.mk 21 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 6) k))).val,
     PublishedRecord8.mk 22 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 7) k))).val,
     PublishedRecord8.mk 23 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 8) k))).val,
     PublishedRecord8.mk 24 (encodeQ23 (fun k => rep.symm (wireValues23 (Dd.1.2.1 9) k))).val] := by
    simp [List.ofFn_succ]
  unfold recordsOf50 recordPayload
  rw [hofFn]
  refine ⟨by simp, fun i => by fin_cases i <;> simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp⟩

theorem compactPrepRecordsOK_of_recordsOf50 (c : CompiledPayment)
    (rep : _root_.Equiv Q4 FieldInstance54.QM31)
    (Dd : Full FieldInstance54.QM31 FieldInstance54.WideE 10 64 22) (root : State) :
    CompactPrepRecordsOK (recordsOf50 (compiledRow c).protocol.g rep (compiledRow c).protocol.ext Dd root) := by
  have hr := recordPayload_recordsOf50 (compiledRow c).protocol.g rep (compiledRow c).protocol.ext Dd root
  rcases hr with ⟨h14, hmid, h25, h26, h27, h28, h29, h30, h31⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr1 hr2
    have hq : ∀ {m : Nat} (v : Values4 m) (hsz : 32 * m = semanticRowSize r),
        (encodeQ23 v).val.length = semanticRowSize r ∧
        ∀ i < semanticRowSize r / 32, ∀ k, 16 ≤ k → k < 32 →
          (encodeQ23 v).val[32 * i + k]! = ⟨0, by omega⟩ := fun v hsz =>
      ⟨(encodeQ23 v).property.trans hsz, fun i hi k hk1 hk2 =>
        encodeQ23_highZero v i (by rw [← hsz] at hi; omega) k hk1 hk2⟩
    interval_cases r
    · rw [h14]; exact hq _ rfl
    · rw [show recordPayload _ 15 = _ from hmid 0]; exact hq _ rfl
    · rw [show recordPayload _ 16 = _ from hmid 1]; exact hq _ rfl
    · rw [show recordPayload _ 17 = _ from hmid 2]; exact hq _ rfl
    · rw [show recordPayload _ 18 = _ from hmid 3]; exact hq _ rfl
    · rw [show recordPayload _ 19 = _ from hmid 4]; exact hq _ rfl
    · rw [show recordPayload _ 20 = _ from hmid 5]; exact hq _ rfl
    · rw [show recordPayload _ 21 = _ from hmid 6]; exact hq _ rfl
    · rw [show recordPayload _ 22 = _ from hmid 7]; exact hq _ rfl
    · rw [show recordPayload _ 23 = _ from hmid 8]; exact hq _ rfl
    · rw [show recordPayload _ 24 = _ from hmid 9]; exact hq _ rfl
    · rw [h25]; exact hq _ rfl
    · rw [h26]; exact hq _ rfl
  · rw [h27]; exact (encodeE23 _).property
  · rw [h27]
    exact encodeE23_highZero _ (fun i m hm => wideEmbedding_highZero c _ m hm)
  · rw [h28]; exact (encodeE23 _).property
  · rw [h29]; exact (encodeE23 _).property
  · rw [h30, List.length_append, (encodeE23 _).property]; simp [bytes]
  · rw [h31]; exact (encodeE23 _).property

private theorem call31_eq_some {X O : Type} (f : Nat → X → O) (retry : O → Prop) :
    ∀ (fuel k : Nat) (t : Fin fuel → X) (j : Fin fuel) (val : O),
      call31 f retry fuel k t = some (j, val) →
      f (k + j.val) (t j) = val
  | 0, _, _, j, _, _ => Fin.elim0 j
  | n + 1, k, t, j, val, h => by
    unfold call31 at h
    split_ifs at h with hr
    · cases hrec : call31 f retry n (k + 1) (Fin.tail t) with
      | none => rw [hrec] at h; cases h
      | some p =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih := call31_eq_some f retry n (k + 1) (Fin.tail t) p.1 p.2 hrec
        simpa [Fin.tail, Nat.add_assoc, Nat.add_comm 1] using ih
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa using h

private theorem render32_inr_some {PC C Y R Pi : Type} (e : Environment32 PC) (g : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R) (sampled : Option (Option Y)) (val : Pi)
    (h : render32 e g publish pc c r sampled = .inr (some val)) :
    ∃ v : Y, publish v r = val := by
  unfold render32 at h
  cases hp : e.prelude pc with
  | some _ => rw [hp] at h; simp at h
  | none =>
    rw [hp] at h; simp only [Option.elim] at h
    cases sampled with
    | none => simp at h
    | some y =>
      simp only [Option.elim] at h
      cases hl : lateControl32 e g pc c with
      | some out =>
        rw [hl] at h; simp only [Option.getD] at h
        cases out with
        | inl _ => cases h
        | inr o =>
          cases o with
          | none => cases h
          | some _ =>
            unfold lateControl32 at hl
            split_ifs at hl <;> simp at hl
      | none =>
        rw [hl] at h; simp only [Option.getD] at h
        cases y with
        | none => simp at h
        | some v =>
          simp only [Option.elim, Sum.inr.injEq, Option.some.injEq] at h
          exact ⟨v, h⟩

theorem compactPrepRecordsOK_of_callDraw
    (schedule : List CompiledPayment) (j : Fin schedule.length)
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Fin PTOP.CallLawPivot.K →
      AttemptSeed Compile.maskPivot (compiledRows schedule j).protocol.g
        (compiledRows schedule j).protocol.base (compiledRows schedule j).protocol.words
        (protocolLayout (compiledRows schedule j).protocol)
        (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
        (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.queryPoint
        (compiledRows schedule j).protocol.foldPoint)
    (j_sel : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (hdraw : callDraw Compile.maskPivot (compiledRows schedule j).protocol.g
      (compiledRows schedule j).protocol.base (compiledRows schedule j).protocol.words
      (protocolLayout (compiledRows schedule j).protocol)
      (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
      (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.queryPoint
      (compiledRows schedule j).protocol.foldPoint
      (compiledRows schedule j).protocol.earlyGuard (compiledRows schedule j).protocol.traceGuard
      (compiledRows schedule j).protocol.guard4 v pc dig id tape = .inr (some (j_sel, pub, replay))) :
    CompactPrepRecordsOK pub.records := by
  unfold callDraw callOutcome runRetry at hdraw
  have hcall : call31 (attemptDraw Compile.maskPivot (compiledRows schedule j).protocol.g
      (compiledRows schedule j).protocol.base (compiledRows schedule j).protocol.words
      (protocolLayout (compiledRows schedule j).protocol)
      (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
      (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.queryPoint
      (compiledRows schedule j).protocol.foldPoint
      (compiledRows schedule j).protocol.earlyGuard (compiledRows schedule j).protocol.traceGuard
      (compiledRows schedule j).protocol.guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape =
      some (j_sel, .inr (some (pub, replay))) := by
    cases h : call31 _ retry31 PTOP.CallLawPivot.K 0 tape with
    | none => rw [h] at hdraw; simp [modelOutput31] at hdraw
    | some p =>
      rw [h] at hdraw
      rcases p with ⟨i0, out0⟩
      cases out0 with
      | inl _ => simp [modelOutput31] at hdraw
      | inr o0 =>
        cases o0 with
        | none => simp [modelOutput31] at hdraw
        | some pr =>
          simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at hdraw
          rcases hdraw with ⟨rfl, rfl⟩
          rfl
  have hatt := call31_eq_some _ retry31 PTOP.CallLawPivot.K 0 tape j_sel _ hcall
  unfold attemptDraw at hatt
  obtain ⟨fields, hpub⟩ := render32_inr_some _ _ _ _ _ _ _ _ hatt
  have hpub1 : pub = (publicPublication (compiledRows schedule j).protocol.g
      (canonicalRep22 (compiledRows schedule j).protocol.base (compiledRows schedule j).protocol.words
        (compiledRows schedule j).protocol.tower)
      (compiledRows schedule j).protocol.ext v id dig (publicCoins pc (0 + j_sel.val)).1
      (publicTCReader (tape j_sel).tc) fields (tape j_sel).tr).1 := by
    rw [hpub]
  rw [hpub1]
  simp only [V1Close.publicPublication, V1Close.publicPublish, pubOf50, compiledRows]
  exact compactPrepRecordsOK_of_recordsOf50 schedule[j] _ _ _

/-! ## 3. `bytesToSlice` & `install` Agreement Helpers -/

private theorem listN_toList_fromList_r {α : Type} :
    ∀ l : List α, (Data.ListN.ListN.fromList l).toList = l
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listN_toList_fromList_r xs)

theorem bytesToSlice_map_sourceByte (bs : Bytes) (s : Slice U8)
    (h : bytesToSlice bs = some s) :
    s.val.map Asm.sourceByte = bs := by
  unfold bytesToSlice at h
  split_ifs at h with hle
  cases h
  have hval : (Slice.from (bytesToU8List bs) hle).val = bytesToU8List bs := by
    simp only [Slice.from, Slice.val, listN_toList_fromList_r]
  rw [hval]
  clear hle hval
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [bytesToU8List, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih⟩
    apply Fin.ext
    simp [Asm.sourceByte, Nat.mod_eq_of_lt b.isLt]

private theorem findReader_eq_none_iff (q : Bytes) :
    ∀ (rs : List (Bytes × Origin)), findReader rs q = none ↔ ∀ o, (q, o) ∉ rs
  | [] => by simp [findReader]
  | (q0, o0) :: rest => by
    unfold findReader
    by_cases h : q0 = q
    · subst h
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨o0, List.mem_cons_self⟩
    · simp only [h, ↓reduceIte, findReader_eq_none_iff q rest, List.mem_cons, Prod.mk.injEq,
        Ne.symm h, false_and, false_or]

theorem findPatch_install_of_some (owner : Nat) :
    ∀ (pts : Patch Bytes State) (s : OracleState Bytes State) (q : Bytes) (p : State × Nat),
      findPatch s.patches q = some p →
      findPatch (install owner pts s).1.patches q = some p
  | [], _, _, _, hp => hp
  | (q0, a0) :: rest, s, q, p, hp => by
    unfold install
    cases hcl : classify s q0 with
    | installed =>
      simp only
      apply findPatch_install_of_some owner rest
      have hne : q0 ≠ q := by
        intro heq; subst heq
        unfold classify at hcl
        cases hr : findReader s.reads q0 with
        | some _ => rw [hr] at hcl; cases hcl
        | none => rw [hr, hp] at hcl; cases hcl
      simp [findPatch, hne, hp]
    | readBefore _ =>
      exact findPatch_install_of_some owner rest s q p hp
    | patchedBefore _ =>
      exact findPatch_install_of_some owner rest s q p hp

theorem install_append_fst (owner : Nat) :
    ∀ (L1 L2 : Patch Bytes State) (s : OracleState Bytes State),
      (install owner (L1 ++ L2) s).1 = (install owner L2 (install owner L1 s).1).1
  | [], _, _ => rfl
  | (q0, a0) :: rest, L2, s => by
    cases hcl : classify s q0 with
    | installed =>
      simp only [List.cons_append, install, hcl]
      exact install_append_fst owner rest L2 { s with patches := (q0, a0, owner) :: s.patches }
    | readBefore _ =>
      simp only [List.cons_append, install, hcl]
      exact install_append_fst owner rest L2 s
    | patchedBefore _ =>
      simp only [List.cons_append, install, hcl]
      exact install_append_fst owner rest L2 s

theorem findPatch_install_of_consistent (owner : Nat) :
    ∀ (L : Patch Bytes State) (s : OracleState Bytes State),
      (∀ qa ∈ L, ∀ qa' ∈ L, qa.1 = qa'.1 → qa.2 = qa'.2) →
      (∀ qa ∈ L, (∀ o, (qa.1, o) ∉ s.reads) ∧
        (findPatch s.patches qa.1 = none ∨ ∃ ow, findPatch s.patches qa.1 = some (qa.2, ow))) →
      ∀ qa ∈ L, ∃ ow, findPatch (install owner L s).1.patches qa.1 = some (qa.2, ow)
  | [], _, _, _, _, h => nomatch h
  | (q0, a0) :: tl, s, hcons, hpre, qa, hqa => by
    have hcons_tl : ∀ x ∈ tl, ∀ y ∈ tl, x.1 = y.1 → x.2 = y.2 :=
      fun x hx y hy => hcons x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hpre0 := hpre (q0, a0) List.mem_cons_self
    have hfr0 : findReader s.reads q0 = none := (findReader_eq_none_iff q0 s.reads).mpr hpre0.1
    rcases hpre0.2 with hnone | ⟨ow0, hsome0⟩
    · have hcl : classify s q0 = .installed := by simp [classify, hfr0, hnone]
      let s1 : OracleState Bytes State := { s with patches := (q0, a0, owner) :: s.patches }
      have hstep : (install owner ((q0, a0) :: tl) s).1 = (install owner tl s1).1 := by
        simp [install, hcl, s1]
      rw [hstep]
      rcases List.mem_cons.mp hqa with rfl | htl
      · exact ⟨owner, findPatch_install_of_some owner tl s1 q0 (a0, owner) (by simp [s1, findPatch])⟩
      · apply findPatch_install_of_consistent owner tl s1 hcons_tl ?_ qa htl
        intro x hx
        have hpx := hpre x (List.mem_cons_of_mem _ hx)
        refine ⟨hpx.1, ?_⟩
        by_cases hxq : q0 = x.1
        · right
          have hxa : x.2 = a0 := hcons x (List.mem_cons_of_mem _ hx) (q0, a0) List.mem_cons_self hxq.symm
          exact ⟨owner, by simp [s1, findPatch, hxq, hxa]⟩
        · simp only [s1, findPatch, hxq, ↓reduceIte]
          exact hpx.2
    · have hcl : classify s q0 = .patchedBefore ow0 := by simp [classify, hfr0, hsome0]
      have hstep : (install owner ((q0, a0) :: tl) s).1 = (install owner tl s).1 := by
        simp [install, hcl]
      rw [hstep]
      rcases List.mem_cons.mp hqa with rfl | htl
      · exact ⟨ow0, findPatch_install_of_some owner tl s q0 (a0, ow0) hsome0⟩
      · exact findPatch_install_of_consistent owner tl s hcons_tl
          (fun x hx => hpre x (List.mem_cons_of_mem _ hx)) qa htl

theorem agreesWithTranscriptLog_of_install_consistent (owner : Nat)
    (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40)
    (rest : Patch Bytes State) (s2 : OracleState Bytes State) (H : Bytes → State) (S : Finset Bytes)
    (hcons : ∀ qa ∈ transcriptLogX x pub' tc, ∀ qa' ∈ transcriptLogX x pub' tc, qa.1 = qa'.1 → qa.2 = qa'.2)
    (hfresh : ∀ qa ∈ transcriptLogX x pub' tc,
      (∀ o, (qa.1, o) ∉ s2.reads) ∧ findPatch s2.patches qa.1 = none) :
    let s3 := (install owner (transcriptLogX x pub' tc ++ rest) s2).1
    AgreesWithTranscriptLog x pub' tc (effective s3.patches H) (S ∪ patchAddrSet s3.patches) := by
  intro s3 qa hqa
  have hmid := findPatch_install_of_consistent owner (transcriptLogX x pub' tc) s2 hcons
    (fun y hy => ⟨(hfresh y hy).1, Or.inl (hfresh y hy).2⟩) qa hqa
  rcases hmid with ⟨ow, hfp⟩
  have hfp3 : findPatch s3.patches qa.1 = some (qa.2, ow) := by
    dsimp only [s3]
    rw [install_append_fst]
    exact findPatch_install_of_some owner rest _ qa.1 (qa.2, ow) hfp
  refine ⟨Finset.mem_union_right S ((findPatch_isSome_iff_mem_patchAddrSet qa.1 s3.patches).mp (by simp [hfp3])), ?_⟩
  simp [effective, hfp3]

end AspisRRPageOut3RecordsOK

#check @AspisRRPageOut3RecordsOK.compactPrepRecordsOK_of_callDraw
#check @AspisRRPageOut3RecordsOK.agreesWithTranscriptLog_of_install_consistent
#print axioms AspisRRPageOut3RecordsOK.compactPrepRecordsOK_of_callDraw
#print axioms AspisRRPageOut3RecordsOK.agreesWithTranscriptLog_of_install_consistent
end
