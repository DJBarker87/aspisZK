import AspisRRPageOut3Call
import AspisRRPageOut2Call

/-!
# AspisRRPageOut3PrepProg — Tracked `prepare_packed` Program & Transcript-Match Bridge

Replaces `prepareViewProg35` with `prepareViewProgTracked : PrepProgFn` built via
`OracleTracked` (carrying both the unconditional `≤ 115` query / `≤ 35` non-dead bounds AND
the conditional `0` fresh non-dead reads property when the view matches `(x, pub')` and `H`/`S`
agree with `transcriptLogX x pub' tc`).

Combining with `AspisRRPageOut3Call.walletVerifyProg_reads_prefix_append_dead` yields
`walletPostProgTracked_freshNonDead_le_7`: whenever `preparePackedParse` produces a view
matching `(x, pub')` and `H`/`S` agree with `transcriptLogX x pub' tc`, the entire post-retry
program `walletPostProg prepareViewProgTracked` makes at most `7` fresh non-dead reads
(the 7 Class-D duplex frames of `final_sumcheck_rounds`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3PrepProg

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Gm PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2 PTOP.R2L.Exits
open PTOP.R2L.Fix32 PTOP.R2L.Fix32Core PTOP.R2L.WrapDCore
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.Quick
open AspisRR.RealNativeDead
open AspisRR.RoundKSW4 (NodeDec)
open AspisRRPageOut (bytesToSlice)
open PTOP.R2L.FixQuick PTOP.R2L.FixWrap AspisRREmit AspisRRIdxFinal AspisRRIdxGame AspisRRPage PTOP.QuickObligations
abbrev WireI : Type := ManySpend.AttSampler.Wire
open AspisRRPageOut2QClass (isNonDead)
open AspisRRPageOut2SqDead (qChallengeInput_dead qAdvanceInput_dead)
open AspisRRPageOut3Call

private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-! ## 1. `OracleTracked` Combinator -/

private def resMapL {α β : Type} (f : α → β) (r : Result α) : Result β :=
  match r.match with
  | .ok a => ok (f a)
  | .vis (.fail e) _ => fail e
  | .div => div

private theorem resMapL_ok {α β : Type} (f : α → β) (a : α) :
    resMapL f (ok a) = ok (f a) := by
  simp [resMapL, Result.match.ok]

private theorem resMapL_fail {α β : Type} (f : α → β) (e : Aeneas.Std.Error) :
    resMapL f (fail e) = fail e := by
  simp [resMapL, Result.match.fail]

private theorem resMapL_div {α β : Type} (f : α → β) :
    resMapL f div = div := by
  simp [resMapL, Result.match.div]

private theorem resMapL_id {α : Type} (r : Result α) :
    resMapL (fun a => a) r = r := by
  cases r with
  | ret a => exact resMapL_ok (fun a => a) a
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he]; exact resMapL_fail (fun a => a) e
  | div => exact resMapL_div (fun a => a)

private theorem fail_ne_ok_local {α : Type} (e : Aeneas.Std.Error) (a : α) : fail e ≠ ok a := by
  intro h
  have h1 := congrArg Result.match h
  simp [Result.match.fail, Result.match.ok] at h1

private theorem div_ne_ok_local {α : Type} (a : α) : (div : Result α) ≠ ok a := by
  intro h
  have h1 := congrArg Result.match h
  simp [Result.match.div, Result.match.ok] at h1

/-- A function `f : Hash → Result β` is realized by an oracle-free `HonestCall.Program`
making at most `B` queries and satisfying `Inv H (progReadPairs H p) (evalProgram H p)`
for every oracle `H`. -/
def OracleTracked {α β : Type} (liftVal : α → Hash → β) (f : Hash → Result β) (B : Nat)
    (Inv : Hash → List (Bytes × State) → Result α → Prop) : Prop :=
  ∃ p : HonestCall.Program Bytes State (Result α),
    (∀ H, resMapL (fun a => liftVal a H) (ManySpend.TraceFold.evalProgram H p) = f H) ∧
    (∀ H, ManySpend.FiniteTree.queries H p ≤ B) ∧
    (∀ H, Inv H (progReadPairs H p) (ManySpend.TraceFold.evalProgram H p))

private theorem bind_tc_eq_local {α β : Type} (m : Result α) (f : α → Result β) :
    (m >>= f) = Aeneas.Std.bind m f := rfl

private theorem fail_bind_local {α β : Type} (e : Aeneas.Std.Error) (f : α → Result β) :
    (fail e >>= f) = fail e := by
  simp only [bind_tc_eq_local, bind_fail]

private theorem div_bind_local {α β : Type} (f : α → Result β) :
    (div >>= f) = div := by
  simp only [bind_tc_eq_local, bind_div]

private theorem oracleTracked_mono {α β : Type} {liftVal : α → Hash → β} {f : Hash → Result β}
    {B B' : Nat} {Inv Inv' : Hash → List (Bytes × State) → Result α → Prop}
    (hf : OracleTracked liftVal f B Inv) (hB : B ≤ B')
    (hInv : ∀ H L r, Inv H L r → Inv' H L r) :
    OracleTracked liftVal f B' Inv' := by
  rcases hf with ⟨p, hev, hq, hi⟩
  exact ⟨p, hev, fun H => (hq H).trans hB, fun H => hInv H _ _ (hi H)⟩

private theorem oracleTracked_congr {α β : Type} {liftVal : α → Hash → β}
    {f g : Hash → Result β} {B : Nat}
    {Inv : Hash → List (Bytes × State) → Result α → Prop}
    (hfg : ∀ H, f H = g H) (hg : OracleTracked liftVal g B Inv) :
    OracleTracked liftVal f B Inv := by
  rcases hg with ⟨p, hev, hq, hi⟩
  exact ⟨p, fun H => (hev H).trans (hfg H).symm, hq, hi⟩

private theorem oracleTracked_const {α : Type} (r : Result α)
    (Inv : Hash → List (Bytes × State) → Result α → Prop)
    (hInv : ∀ H, Inv H [] r) :
    OracleTracked (idLift α) (fun _ => r) 0 Inv :=
  ⟨.done r, fun _ => by simp [ManySpend.TraceFold.evalProgram, idLift, resMapL_id],
    fun _ => Nat.zero_le _, fun H => by simpa [progReadPairs, ManySpend.TraceFold.evalProgram] using hInv H⟩

private theorem oracleTracked_const_lift {α β : Type} (liftVal : α → Hash → β) (r : Result α)
    (Inv : Hash → List (Bytes × State) → Result α → Prop)
    (hInv : ∀ H, Inv H [] r) :
    OracleTracked liftVal (fun H => resMapL (fun a => liftVal a H) r) 0 Inv :=
  ⟨.done r, fun _ => by simp [ManySpend.TraceFold.evalProgram],
    fun _ => Nat.zero_le _, fun H => by simpa [progReadPairs, ManySpend.TraceFold.evalProgram] using hInv H⟩

private theorem oracleTracked_ok_lift {α β : Type} (liftVal : α → Hash → β) (a : α)
    (Inv : Hash → List (Bytes × State) → Result α → Prop)
    (hInv : ∀ H, Inv H [] (ok a)) :
    OracleTracked liftVal (fun H => ok (liftVal a H)) 0 Inv :=
  ⟨.done (ok a), fun _ => by simp [ManySpend.TraceFold.evalProgram, resMapL_ok],
    fun _ => Nat.zero_le _, fun H => by simpa [progReadPairs, ManySpend.TraceFold.evalProgram] using hInv H⟩

private theorem oracleTracked_bind {α₁ β₁ α₂ β₂ : Type}
    {lift1 : α₁ → Hash → β₁} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result β₁} {k : β₁ → Hash → Result β₂}
    {B1 B2 : Nat}
    {Inv1 : Hash → List (Bytes × State) → Result α₁ → Prop}
    {Inv2 : α₁ → Hash → List (Bytes × State) → Result α₂ → Prop}
    {Inv : Hash → List (Bytes × State) → Result α₂ → Prop}
    (hf : OracleTracked lift1 f B1 Inv1)
    (hk : ∀ a, OracleTracked lift2 (fun H => k (lift1 a H) H) B2 (Inv2 a))
    (hfail : ∀ H L1 r1, Inv1 H L1 r1 → (∀ a, r1 ≠ ok a) →
      ∀ r2, (∀ a2, r2 ≠ ok a2) → Inv H L1 r2)
    (hok : ∀ H L1 a L2 r2, Inv1 H L1 (ok a) → Inv2 a H L2 r2 → Inv H (L1 ++ L2) r2) :
    OracleTracked lift2 (fun H => f H >>= fun b => k b H) (B1 + B2) Inv := by
  rcases hf with ⟨p1, hev1, hq1, hi1⟩
  choose p2 hev2 hq2 hi2 using hk
  refine ⟨progBindRes p1 p2, ?_, ?_, ?_⟩
  · intro H
    dsimp only
    rw [← hev1 H, evalProgram_progBindRes]
    cases hp1 : ManySpend.TraceFold.evalProgram H p1 with
    | ret a =>
      simp only [bind_tc_eq_local, bind_ok, resMapL_ok]
      exact hev2 a H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      rw [he]
      simp only [fail_bind_local, resMapL_fail]
    | div =>
      simp only [div_bind_local, resMapL_div]
  · intro H
    exact queries_progBindRes_le H p1 p2 (hq1 H) (fun a _ => hq2 a H)
  · intro H
    have hi1H := hi1 H
    cases hp1 : ManySpend.TraceFold.evalProgram H p1 with
    | ret a =>
      have hp1' : ManySpend.TraceFold.evalProgram H p1 = ok a := hp1
      rw [progReadPairs_progBindRes_ok H p1 p2 hp1']
      rw [evalProgram_progBindRes, hp1']
      simp only [bind_tc_eq_local, bind_ok]
      rw [hp1'] at hi1H
      exact hok H _ a _ _ hi1H (hi2 a H)
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      have hp1' : ManySpend.TraceFold.evalProgram H p1 = fail e := hp1.trans he
      rw [hp1'] at hi1H
      have hpr : progReadPairs H (progBindRes p1 p2) = progReadPairs H p1 := by
        unfold progBindRes; rw [progReadPairs_progBind, hp1']; simp [Result.match.fail, progReadPairs]
      have hev : ManySpend.TraceFold.evalProgram H (progBindRes p1 p2) = fail e := by
        rw [evalProgram_progBindRes, hp1']; exact fail_bind_local e _
      rw [hpr, hev]
      exact hfail H _ (fail e) hi1H (fail_ne_ok_local e) (fail e) (fail_ne_ok_local e)
    | div =>
      rw [hp1] at hi1H
      have hpr : progReadPairs H (progBindRes p1 p2) = progReadPairs H p1 := by
        unfold progBindRes; rw [progReadPairs_progBind, hp1]; simp [Result.match.div, progReadPairs]
      have hev : ManySpend.TraceFold.evalProgram H (progBindRes p1 p2) = div := by
        rw [evalProgram_progBindRes, hp1]; exact div_bind_local _
      rw [hpr, hev]
      exact hfail H _ div hi1H div_ne_ok_local div div_ne_ok_local

private theorem oracleTracked_bind_const {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B : Nat}
    {Inv : Hash → List (Bytes × State) → Result α₂ → Prop}
    (hfail : ∀ H r2, (∀ a2, r2 ≠ ok a2) → Inv H [] r2)
    (hk : ∀ a, r = ok a → OracleTracked lift2 (fun H => k a H) B Inv) :
    OracleTracked lift2 (fun H => r >>= fun a => k a H) B Inv := by
  cases hr : r with
  | ret a =>
    have hka := hk a hr
    rcases hka with ⟨p, hev, hq, hi⟩
    exact ⟨p, fun H => by
      have h1 : (ok a >>= fun a => k a H) = k a H := bind_ok a (fun a => k a H)
      exact (hev H).trans h1.symm, hq, hi⟩
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'
    rw [he] at hr ⊢
    refine ⟨.done (fail e), fun _ => by simp only [ManySpend.TraceFold.evalProgram, resMapL_fail, fail_bind_local],
      fun _ => Nat.zero_le _, fun H => ?_⟩
    simpa [progReadPairs, ManySpend.TraceFold.evalProgram] using hfail H (fail e) (fail_ne_ok_local e)
  | div =>
    refine ⟨.done div, fun _ => by simp only [ManySpend.TraceFold.evalProgram, resMapL_div, div_bind_local],
      fun _ => Nat.zero_le _, fun H => ?_⟩
    simpa [progReadPairs, ManySpend.TraceFold.evalProgram] using hfail H div div_ne_ok_local

private theorem oracleTracked_ite {α β : Type} {liftVal : α → Hash → β}
    {p : Prop} [Decidable p] {f g : Hash → Result β} {B : Nat}
    {Inv : Hash → List (Bytes × State) → Result α → Prop}
    (hf : p → OracleTracked liftVal f B Inv)
    (hg : ¬ p → OracleTracked liftVal g B Inv) :
    OracleTracked liftVal (fun H => if p then f H else g H) B Inv := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using hf hp
  · simpa only [hp, ↓reduceIte] using hg hp

private theorem oracleTracked_digest (parts : Slice (Slice U8))
    (Inv : Hash → List (Bytes × State) → Result (Array U8 32#usize) → Prop)
    (hInv : ∀ H, Inv H [(Asm.digestAddress parts, H (Asm.digestAddress parts))]
      (ok (Asm.sourceState (H (Asm.digestAddress parts))))) :
    OracleTracked (idLift (Array U8 32#usize)) (fun H => Asm.oracleDigest.digest H parts) 1 Inv := by
  refine ⟨.ask (Asm.digestAddress parts) (fun a => .done (ok (Asm.sourceState a))),
    fun H => by simp [ManySpend.TraceFold.evalProgram, Asm.oracleDigest, idLift, resMapL_ok],
    fun _ => by simp [ManySpend.FiniteTree.queries],
    fun H => by simpa [progReadPairs, ManySpend.TraceFold.evalProgram] using hInv H⟩

/-! ## 2. `freshNonDeadPairs` Helpers & `transcriptLogX` Membership -/

private theorem toState_sourceState (s : State) : toState (Asm.sourceState s) = s := by
  funext i
  change Asm.sourceByte ((Asm.sourceState s).val[i.val]'(by simp [Asm.sourceState, Array.make_val])) = s i
  have hget : (Asm.sourceState s).val[i.val]'(by simp [Asm.sourceState, Array.make_val]) =
      PTOP.R2L.S8.byteToU8 (s i) := by
    simp only [Asm.sourceState, Array.make_val, PTOP.R2L.S8.byteToU8]
    fin_cases i <;> rfl
  rw [hget]
  exact PTOP.R2L.S8.sourceByte_byteToU8 (s i)

private theorem sourceState_toState_val (a : Array U8 32#usize) :
    (Asm.sourceState (toState a)).val = a.val := by
  apply List.ext_getElem
  · simp [Asm.sourceState, Array.make_val, a.property]
  · intro i h1 h2
    have hi32 : i < 32 := by have h32 : a.val.length = 32 := a.property; omega
    have hget : (Asm.sourceState (toState a)).val[i]'h1 =
        PTOP.R2L.S8.byteToU8 (Asm.sourceByte (a.val[i]'h2)) := by
      simp only [Asm.sourceState, Array.make_val, toState, PTOP.R2L.S8.byteToU8]
      interval_cases i <;> rfl
    rw [hget]
    exact PTOP.R2L.S8.byteToU8_sourceByte (a.val[i]'h2)

private theorem freshNonDeadPairs_mono_local {S1 S2 : Finset Bytes} (hsub : S1 ⊆ S2) :
    ∀ L : List (Bytes × State), freshNonDeadPairs S2 L ≤ freshNonDeadPairs S1 L
  | [] => Nat.le_refl 0
  | (q, _) :: rest => by
    simp only [freshNonDeadPairs]
    have ih := freshNonDeadPairs_mono_local (Finset.insert_subset_insert q hsub) rest
    by_cases hd : DeadAddr NodeDec q
    · simp only [hd, not_true_eq_false, false_and, ↓reduceIte, Nat.zero_add]; exact ih
    · by_cases hm1 : q ∈ S1
      · have hm2 : q ∈ S2 := hsub hm1
        simp only [hd, hm1, hm2, not_true_eq_false, and_false, ↓reduceIte, Nat.zero_add]; exact ih
      · by_cases hm2 : q ∈ S2
        · simp only [hd, hm1, hm2, not_false_eq_true, not_true_eq_false, and_false, and_true, ↓reduceIte]; omega
        · simp only [hd, hm1, hm2, not_false_eq_true, and_self, ↓reduceIte]; omega

private theorem freshNonDeadPairs_append_le (S : Finset Bytes) (L1 L2 : List (Bytes × State)) :
    freshNonDeadPairs S (L1 ++ L2) ≤ freshNonDeadPairs S L1 + freshNonDeadPairs S L2 := by
  rw [freshNonDeadPairs_append]
  exact Nat.add_le_add_left (freshNonDeadPairs_mono_local Finset.subset_union_left L2) _

private theorem freshNonDeadPairs_singleton_of_dead (S : Finset Bytes) (q : Bytes) (a : State)
    (hd : DeadAddr NodeDec q) :
    freshNonDeadPairs S [(q, a)] = 0 := by
  simp [freshNonDeadPairs, hd]

private theorem freshNonDeadPairs_singleton_of_mem (S : Finset Bytes) (q : Bytes) (a : State)
    (hm : q ∈ S) :
    freshNonDeadPairs S [(q, a)] = 0 := by
  simp [freshNonDeadPairs, hm]

private theorem freshNonDeadPairs_singleton_le_one (S : Finset Bytes) (q : Bytes) (a : State) :
    freshNonDeadPairs S [(q, a)] ≤ 1 := by
  simp only [freshNonDeadPairs]
  split_ifs <;> omega

private theorem freshNonDeadPairs_cons_dead_le (S : Finset Bytes) (q : Bytes) (a : State)
    (L : List (Bytes × State)) (hd : DeadAddr NodeDec q) :
    freshNonDeadPairs S ((q, a) :: L) ≤ freshNonDeadPairs S L := by
  simp only [freshNonDeadPairs, hd, not_true_eq_false, false_and, ↓reduceIte, Nat.zero_add]
  exact freshNonDeadPairs_mono_local (Finset.subset_insert q S) L

private theorem freshNonDeadPairs_cons_dead_zero (S : Finset Bytes) (q : Bytes) (a : State)
    (L : List (Bytes × State)) (hd : DeadAddr NodeDec q) (hz : freshNonDeadPairs S L = 0) :
    freshNonDeadPairs S ((q, a) :: L) = 0 :=
  Nat.eq_zero_of_le_zero ((freshNonDeadPairs_cons_dead_le S q a L hd).trans (Nat.le_of_eq hz))

private theorem flatMap_parts_2_local (a b : Slice U8) :
    Asm.digestAddress (Array.to_slice (Array.make 2#usize [a, b])) =
      a.val.map Asm.sourceByte ++ b.val.map Asm.sourceByte := by
  simp [Asm.digestAddress, Array.to_slice, Array.make, List.flatMap]

private theorem squeeze_addr_eq (a : Array U8 32#usize) :
    Asm.digestAddress (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [1#u8])])) =
    qChallengeInput (toState a) := by
  rw [flatMap_parts_2_local]
  have ha : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have hb : (Array.to_slice (Array.make 1#usize [1#u8])).val.map Asm.sourceByte = [⟨1, by omega⟩] := by
    simp [Array.to_slice, Array.make, Asm.sourceByte]
  rw [ha, hb]
  change a.val.map Asm.sourceByte ++ [⟨1, by omega⟩] =
    bytes (toState a) ++ [⟨1, by omega⟩]
  rw [array32_map_sourceByte_eq_bytes]

private theorem advance_addr_eq (a : Array U8 32#usize) :
    Asm.digestAddress (Array.to_slice (Array.make 2#usize
      [Array.to_slice a, Array.to_slice (Array.make 1#usize [2#u8])])) =
    qAdvanceInput (toState a) := by
  rw [flatMap_parts_2_local]
  have ha : (Array.to_slice a).val = a.val := by simp [Array.to_slice]
  have hb : (Array.to_slice (Array.make 1#usize [2#u8])).val.map Asm.sourceByte = [⟨2, by omega⟩] := by
    simp [Array.to_slice, Array.make, Asm.sourceByte]
  rw [ha, hb]
  change a.val.map Asm.sourceByte ++ [⟨2, by omega⟩] =
    bytes (toState a) ++ [⟨2, by omega⟩]
  rw [array32_map_sourceByte_eq_bytes]

/-- Agreement of `(H, S)` with `transcriptLogX x pub' tc`: every address in `transcriptLogX`
is in `S` and answered identically by `H`. -/
def AgreesWithTranscriptLog (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) (H : Hash) (S : Finset Bytes) : Prop :=
  ∀ qa ∈ transcriptLogX x pub' tc, qa.1 ∈ S ∧ H qa.1 = qa.2

private theorem mem_transcriptLogX_start (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) :
    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
    (AspisRR.Repaired.frameAddress x (.start pub'.roots.1), g.answer10 0) ∈
      transcriptLogX x pub' tc := by
  simp [transcriptLogX, transcriptReads10]

private theorem mem_transcriptLogX_sem (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) (r : Nat) (hr : r < 27) :
    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
    ∀ qa ∈ (semanticRow10 g r).reads x, qa ∈ transcriptLogX x pub' tc := by
  intro g qa hqa
  have h : qa ∈ (List.range 27).flatMap (fun r => (semanticRow10 ⟨pub', transcriptAnswersX tc⟩ r).reads x) :=
    List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, hqa⟩
  simp [transcriptLogX, transcriptReads10, h]

private theorem mem_transcriptLogX_open_start (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) :
    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
    ((OpeningFrame5.start 2 (g.answer10 81)).address, g.answer10 82) ∈
      transcriptLogX x pub' tc := by
  simp [transcriptLogX, transcriptReads10]

private theorem mem_transcriptLogX_open (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) (r : Nat) (hr1 : 27 ≤ r) (hr2 : r < 31) :
    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
    ∀ qa ∈ (openingRow10 g r).reads, qa ∈ transcriptLogX x pub' tc := by
  intro g qa hqa
  have h : qa ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 ⟨pub', transcriptAnswersX tc⟩ r).reads) :=
    List.mem_flatMap.mpr ⟨r, List.mem_range'.mpr ⟨r - 27, by omega, by omega⟩, hqa⟩
  simp [transcriptLogX, transcriptReads10, h]

private theorem mem_transcriptLogX_scanner (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) :
    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
    ∀ qa ∈ (scanner10 g).reads, qa ∈ transcriptLogX x pub' tc := by
  intro g qa hqa
  have h : qa ∈ (scanner10 ⟨pub', transcriptAnswersX tc⟩).reads := hqa
  simp [transcriptLogX, transcriptReads10, h]

private theorem mem_transcriptLogX_rho (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (tc : Reader40) :
    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
    ∀ qa ∈ (rhoRow10 g).reads, qa ∈ transcriptLogX x pub' tc := by
  intro g qa hqa
  have h : qa ∈ (rhoRow10 ⟨pub', transcriptAnswersX tc⟩).reads := hqa
  simp [transcriptLogX, transcriptReads10, h]

/-! ## 3. `ViewMatchesPub` Specification -/

private def u8Of (r : Nat) (hr : r < 27) : U8 :=
  U8.ofNatCore r (by change r < 256; omega)

@[simp] private theorem u8Of_val (r : Nat) (hr : r < 27) : (u8Of r hr).val = r := rfl

/-- Prefix-level match between `r1_wire.Prefix` and a model `Publication`. -/
def PrefixMatchesPub (pub' : PVSim.Causal.Publication) (pref : r1_wire.Prefix) : Prop :=
  toState pref.c1_root = pub'.roots.1 ∧
  ∀ (r : Nat) (hr : r < 27) (vr : r1_wire.ValidatedRecord),
    r1_wire.Prefix.validated_record pref (u8Of r hr) = ok (.Ok vr) →
      r1_wire.ValidatedRecord.impl.row vr = ok (u8Of r hr) ∧
      ∃ fr, r1_wire.ValidatedRecord.impl.framed vr = ok fr ∧
        fr.val.map Asm.sourceByte =
          let sp := semanticPayloadOf pub'.roots.2.1 pub'.records r
          framed4 sp.1 sp.2

/-- Exact match between a parsed `verifier.View` (and emitted `r0.Public`) and a model
`(x, pub')`, guaranteeing that every one of the 35 non-dead queries of `preparePackedFromView`
matches `transcriptLogX x pub' tc`. -/
structure ViewMatchesPub (x : AspisRR.Public) (pub' : PVSim.Causal.Publication)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) : Prop where
  pubBytes_eq : ∀ bvec,
    aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bvec) →
    bvec.val.map Asm.sourceByte = x.pubBytes
  variant_eq : v.variant = transport.Variant.S2
  prefix_match : ∀ pref, r1_wire.Prefix.parse v.semantic = ok (.Ok pref) →
    PrefixMatchesPub pub' pref
  y1_eq : v.y1.val.map Asm.sourceByte = recordPayload pub'.records 27
  y1_len : v.y1.val.length < 2 ^ 32
  inactive_eq : ∀ a1, aspis_core.field.wide_exact.WideExact.to_le_bytes v.inactive = ok a1 →
    a1.val.map Asm.sourceByte = recordPayload pub'.records 28
  round0_eq : v.round0.val.map Asm.sourceByte = recordPayload pub'.records 29
  round0_len : v.round0.val.length < 2 ^ 32
  round1_eq : ∃ fr, v.folded_root = some fr ∧
    fr.val.map Asm.sourceByte ++ v.round1.val.map Asm.sourceByte = recordPayload pub'.records 30 ∧
    fr.val.length + v.round1.val.length < 2 ^ 32
  final_eq : v.final_message.val.map Asm.sourceByte = recordPayload pub'.records 31
  final_len : v.final_message.val.length < 2 ^ 32

/-! ## 4. Address Equalities (Emitted Parts = Model `transcriptLogX` Addresses) -/

private theorem gamePub_payload10_eq (pub' : PVSim.Causal.Publication) (tc : Reader40) (r : Nat) :
    (⟨pub', transcriptAnswersX tc⟩ : GamePublication).payload10 r =
      recordPayload pub'.records r := by
  unfold GamePublication.payload10 recordPayload
  have hpred : (fun p : PublishedRecord8 => decide (p.row = r)) = (fun p => p.row == r) := by
    funext p; by_cases h : p.row = r <;> simp [h]
  simp only [hpred]
  cases pub'.records.find? (fun p => p.row == r) <;> rfl

private theorem semanticPayload10_eq_semanticPayloadOf (pub' : PVSim.Causal.Publication)
    (tc : Reader40) (r : Nat) :
    semanticPayload10 ⟨pub', transcriptAnswersX tc⟩ r =
      semanticPayloadOf pub'.roots.2.1 pub'.records r := by
  unfold semanticPayload10 semanticPayloadOf
  have hpay := gamePub_payload10_eq pub' tc r
  by_cases h2 : r = 2
  · simp [h2]
  · by_cases h14 : r = 14
    · subst h14; simp [hpay, semanticWireTag]
    · by_cases h15 : 15 ≤ r ∧ r ≤ 24
      · simp [h2, h14, h15, show 14 ≤ r ∧ r ≤ 26 by omega, hpay, semanticWireTag]
      · by_cases h25 : r = 25
        · subst h25; simp [hpay, semanticWireTag]
        · by_cases h26 : r = 26
          · subst h26; simp [hpay, semanticWireTag]
          · simp [h2, h14, h15, h25, h26, show ¬ (14 ≤ r ∧ r ≤ 26) by omega]

private theorem semantic_absorb_addr_eq (x : AspisRR.Public) (st : Array U8 32#usize) (row : U8) (framed : Slice U8)
    (s : State) (hs : toState st = s) (r : Nat) (hr : row.val = r) (hr27 : r < 27)
    (sp : Fin 256 × Bytes) (hfr : framed.val.map Asm.sourceByte = framed4 sp.1 sp.2) :
    Asm.digestAddress (Array.to_slice (Array.make 3#usize
      [Array.to_slice st,
       Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]),
       framed])) =
    AspisRR.Repaired.frameAddress x (.semantic s r sp.1 sp.2) := by
  have hrow : Asm.sourceByte (U8.wrapping_add 160#u8 row) = ⟨(0xa0 + r) % 256, by omega⟩ := by
    apply Fin.ext
    change (U8.wrapping_add 160#u8 row).val % 256 = (160 + r) % 256
    simp only [U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits, BitVec.toNat_add]
    have h160 : (160#u8).bv.toNat = 160 := rfl
    rw [h160, show row.bv.toNat = r from hr]
    omega
  have hst : st.val.map Asm.sourceByte = bytes s := by
    rw [← hs, ← array32_map_sourceByte_eq_bytes]
  simp only [Asm.digestAddress, Array.to_slice, Array.make_val, Slice.from_val, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  rw [hst, hfr, hrow]
  simp [AspisRR.Repaired.frameAddress, AspisRR.Fixed.semanticAbsorbAddress,
    AspisR1.RawTranscriptFrameBytes.absorb, AspisR1.RawTranscriptFrameBytes.label,
    AspisR1.RawTranscriptFrameBytes.lengthBytes, framed4, PVSim.Prelude.le,
    List.range_succ, Asm.sourceByte, List.append_assoc]

private theorem semantic_new_addr_eq (val : U32) (public_bytes : Slice U8)
    (c1_root : Array U8 32#usize) (x : AspisRR.Public) (root : State)
    (hpb : public_bytes.val.map Asm.sourceByte = x.pubBytes)
    (hval : val.val = public_bytes.val.length)
    (hroot : toState c1_root = root) :
    Asm.digestAddress (Array.to_slice (Array.make 5#usize
      [r1_wire.DOMAIN,
       Array.to_slice (Array.make 1#usize [0#u8]),
       Array.to_slice (core.num.U32.to_le_bytes val),
       public_bytes,
       Array.to_slice c1_root])) =
    AspisRR.Repaired.frameAddress x (.start root) := by
  have hlen_x : x.pubBytes.length = val.val := by
    rw [← hpb, List.length_map, hval]
  have hdom : r1_wire.DOMAIN.val.map Asm.sourceByte =
      AspisR1.RawTranscriptFrameBytes.semanticDomain := by
    simp only [r1_wire.DOMAIN, Array.to_slice, Slice.from_val, Array.make_val,
      AspisR1.RawTranscriptFrameBytes.semanticDomain]
    decide
  have hle : (core.num.U32.to_le_bytes val).val.map Asm.sourceByte = PVSim.Prelude.le val.val 4 :=
    u32_le_bytes val
  have hle2 : PVSim.Prelude.le val.val 4 = AspisR1.RawTranscriptFrameBytes.lengthBytes val.val := by
    simp [PVSim.Prelude.le, AspisR1.RawTranscriptFrameBytes.lengthBytes, List.range_succ]
  have hc1 : c1_root.val.map Asm.sourceByte = bytes root := by
    rw [← hroot, array32_map_sourceByte_eq_bytes]
  simp only [Asm.digestAddress, Array.to_slice, Array.make_val, Slice.from_val, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  rw [hdom, hle, hle2, hpb, hc1]
  simp [AspisRR.Repaired.frameAddress, AspisRR.Fixed.semanticStartAddress,
    AspisR1.RawTranscriptFrameBytes.publicInit, hlen_x, Asm.sourceByte, List.append_assoc]

private theorem opening_new_addr_eq (semState : Array U8 32#usize) (s : State)
    (hs : toState semState = s) :
    Asm.digestAddress (transcriptNewParts 2#u8 semState) =
      (OpeningFrame5.start 2 s).address := by
  have h1 := stage8_transcript_new_queries_eq (fun _ => 0) s (fun _ => .done (ok ()))
  unfold transcriptNewProgram at h1
  have htag : transport.Variant.tag .S2 = ok 2#u8 := rfl
  rw [htag, result_program_ok] at h1
  simp only [eval, List.cons.injEq, Prod.mk.injEq] at h1
  have hval : (Asm.sourceState s).val = semState.val := by rw [← hs, sourceState_toState_val]
  have hparts : Asm.digestAddress (transcriptNewParts 2#u8 semState) =
      Asm.digestAddress (transcriptNewParts 2#u8 (Asm.sourceState s)) := by
    simp [Asm.digestAddress, transcriptNewParts, Array.to_slice, Slice.from_val, Array.make_val, hval]
  rw [hparts]
  exact h1.1.1

private theorem opening_absorb_addr_eq (st : Array U8 32#usize) (row : U8) (payload : Slice U8)
    (s : State) (hs : toState st = s) (hlen : payload.val.length < 2 ^ 32) :
    Asm.digestAddress (transcriptAbsorbParts st row payload) =
      (OpeningFrame5.absorb s row.val (payload.val.map Asm.sourceByte)).address := by
  have hcast : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length := by
    simp only [UScalar.cast, Slice.len, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hlen
  have hrow : Asm.sourceByte (U8.wrapping_add 160#u8 row) = ⟨(0xa0 + row.val) % 256, by omega⟩ := by
    apply Fin.ext
    change (U8.wrapping_add 160#u8 row).val % 256 = (160 + row.val) % 256
    simp only [U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits, BitVec.toNat_add]
    have h160 : (160#u8).bv.toNat = 160 := rfl
    rw [h160]; omega
  have hst : st.val.map Asm.sourceByte = bytes s := by
    rw [← hs, ← array32_map_sourceByte_eq_bytes]
  have hle : (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len payload))).val.map Asm.sourceByte =
      PVSim.Prelude.le payload.val.length 4 := by
    have h0 := u32_le_bytes (UScalar.cast .U32 (Slice.len payload))
    rw [hcast] at h0; exact h0
  simp only [Asm.digestAddress, transcriptAbsorbParts, Array.to_slice, Array.make_val, Slice.from_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  rw [hst, hrow, hle]
  simp [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address,
    Asm.sourceByte, List.length_map, List.append_assoc]

/-! ## 5. Tracked Squeeze/Advance Helpers -/

private theorem oracleTracked_bind_squeeze_dead {α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (st : Array U8 32#usize) (k : Array U8 32#usize → Hash → Result β₂)
    {B : Nat} (hB : 1 ≤ B)
    {Inv : Hash → List (Bytes × State) → Result α₂ → Prop}
    (hInv_prepend : ∀ H q a L r, DeadAddr NodeDec q →
      Inv H L r → Inv H ((q, a) :: L) r)
    (hk : ∀ a, OracleTracked lift2 (fun H => k a H) (B - 1)
      (fun H L r => a = Asm.sourceState (H (qChallengeInput (toState st))) → Inv H L r)) :
    OracleTracked lift2
      (fun H => do
        let s ← Aeneas.Std.lift (Array.to_slice st)
        let s1 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [1#u8]))
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s, s1]))
        let a ← Asm.oracleDigest.digest H s2
        k a H) B Inv := by
  simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok]
  simp only [← bind_tc_eq_local]
  let parts := Array.to_slice (Array.make 2#usize
    [Array.to_slice st, Array.to_slice (Array.make 1#usize [1#u8])])
  have hdig : OracleTracked (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H parts) 1
      (fun H L r => L = [(qChallengeInput (toState st), H (qChallengeInput (toState st)))] ∧
        r = ok (Asm.sourceState (H (qChallengeInput (toState st))))) :=
    oracleTracked_digest parts _ (fun H => by rw [squeeze_addr_eq]; exact ⟨rfl, rfl⟩)
  refine oracleTracked_mono (oracleTracked_bind hdig hk
    (fun _ _ _ h1 hne => False.elim (hne _ h1.2))
    (fun H _ a L2 r2 h1 h2 => by
      rcases h1 with ⟨rfl, hok⟩
      cases Result.ok_injective hok
      exact hInv_prepend H _ _ L2 r2 (qChallengeInput_dead (toState st)) (h2 rfl)))
    (by omega) (fun _ _ _ h => h)

private theorem oracleTracked_bind_advance_dead {α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    (st : Array U8 32#usize) (k : Array U8 32#usize → Hash → Result β₂)
    {B : Nat} (hB : 1 ≤ B)
    {Inv : Hash → List (Bytes × State) → Result α₂ → Prop}
    (hInv_prepend : ∀ H q a L r, DeadAddr NodeDec q →
      Inv H L r → Inv H ((q, a) :: L) r)
    (hk : ∀ a, OracleTracked lift2 (fun H => k a H) (B - 1)
      (fun H L r => a = Asm.sourceState (H (qAdvanceInput (toState st))) → Inv H L r)) :
    OracleTracked lift2
      (fun H => do
        let s ← Aeneas.Std.lift (Array.to_slice st)
        let s1 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [2#u8]))
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s, s1]))
        let a ← Asm.oracleDigest.digest H s2
        k a H) B Inv := by
  simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok]
  simp only [← bind_tc_eq_local]
  let parts := Array.to_slice (Array.make 2#usize
    [Array.to_slice st, Array.to_slice (Array.make 1#usize [2#u8])])
  have hdig : OracleTracked (idLift (Array U8 32#usize))
      (fun H => Asm.oracleDigest.digest H parts) 1
      (fun H L r => L = [(qAdvanceInput (toState st), H (qAdvanceInput (toState st)))] ∧
        r = ok (Asm.sourceState (H (qAdvanceInput (toState st))))) :=
    oracleTracked_digest parts _ (fun H => by rw [advance_addr_eq]; exact ⟨rfl, rfl⟩)
  refine oracleTracked_mono (oracleTracked_bind hdig hk
    (fun _ _ _ h1 hne => False.elim (hne _ h1.2))
    (fun H _ a L2 r2 h1 h2 => by
      rcases h1 with ⟨rfl, hok⟩
      cases Result.ok_injective hok
      exact hInv_prepend H _ _ L2 r2 (qAdvanceInput_dead (toState st)) (h2 rfl)))
    (by omega) (fun _ _ _ h => h)

/-! ## 6. Tracked Opening Transcript (`Transcript.*`) -/

/-- Invariant for one opening transcript block at `(st, row, payload)`. -/
def TrBlockInv (st : TrData) (row : U8) (payload : Slice U8) {α : Type}
    (H : Hash) (L : List (Bytes × State)) (res : Result (α × TrData)) : Prop :=
  (∀ S, freshNonDeadPairs S L ≤ 1) ∧
  (∀ (b : Block5) (S : Finset Bytes),
    toState st = b.before →
    row.val = b.row →
    payload.val.map Asm.sourceByte = b.payload →
    payload.val.length < 2 ^ 32 →
    (∀ qa ∈ b.reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
    freshNonDeadPairs S L = 0 ∧
      ∀ v st', res = ok (v, st') → toState st' = b.advanced)

private theorem transcript_absorb_tracked (st : TrData) (row : U8) (payload : Slice U8) :
    OracleTracked liftTr
      (fun H => transcript.Transcript.absorb Asm.oracleDigest (liftTr st H) row payload) 1
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        (∃ st1, res = ok st1) ∧
        ∀ (b : Block5) (S : Finset Bytes),
          toState st = b.before → row.val = b.row →
          payload.val.map Asm.sourceByte = b.payload → payload.val.length < 2 ^ 32 →
          (∀ qa ∈ b.reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
          freshNonDeadPairs S L = 0 ∧
            ∀ st1, res = ok st1 → toState st1 = b.absorbed) := by
  unfold transcript.Transcript.absorb liftTr
  dsimp only
  simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok]
  simp only [← bind_tc_eq_local]
  change OracleTracked liftTr
    (fun H => Asm.oracleDigest.digest H (transcriptAbsorbParts st row payload) >>= fun a1 =>
      ok (liftTr a1 H)) 1 _
  have hdig := oracleTracked_digest (transcriptAbsorbParts st row payload)
    (fun H L res =>
      L = [(Asm.digestAddress (transcriptAbsorbParts st row payload),
            H (Asm.digestAddress (transcriptAbsorbParts st row payload)))] ∧
      res = ok (Asm.sourceState (H (Asm.digestAddress (transcriptAbsorbParts st row payload)))))
    (fun _ => ⟨rfl, rfl⟩)
  refine oracleTracked_mono (oracleTracked_bind hdig
    (fun a1 => oracleTracked_ok_lift liftTr a1
      (fun _ L res => L = [] ∧ res = ok a1) (fun _ => ⟨rfl, rfl⟩))
    (fun _ _ _ h1 hne => False.elim (hne _ h1.2))
    (fun H L1 a1 L2 res h1 h2 => by
      rcases h1 with ⟨rfl, hok1⟩; cases Result.ok_injective hok1
      rcases h2 with ⟨rfl, rfl⟩
      rw [List.append_nil]
      refine ⟨fun S => freshNonDeadPairs_singleton_le_one S _ _, ⟨_, rfl⟩, ?_⟩
      intro b S hs hr hp hlen hag
      have haddr : Asm.digestAddress (transcriptAbsorbParts st row payload) =
          (OpeningFrame5.absorb b.before b.row b.payload).address := by
        rw [opening_absorb_addr_eq st row payload b.before hs hlen, hr, hp]
      have hmem : ((OpeningFrame5.absorb b.before b.row b.payload).address, b.absorbed) ∈ b.reads := by
        simp [Block5.reads]
      obtain ⟨hS, hH⟩ := hag _ hmem
      rw [haddr]
      refine ⟨freshNonDeadPairs_singleton_of_mem S _ _ hS, fun st1 hst1 => ?_⟩
      cases Result.ok_injective hst1
      rw [hH, toState_sourceState]))
    (by decide) (fun _ _ _ h => h)

theorem transcript_block_tracked (st : TrData) (row : U8) (payload : Slice U8) :
    OracleTracked (liftTrPair (Array U8 32#usize))
      (fun H => transcript.Transcript.block Asm.oracleDigest (liftTr st H) row payload) 3
      (TrBlockInv st row payload) := by
  unfold transcript.Transcript.block
  refine oracleTracked_mono (oracleTracked_bind (transcript_absorb_tracked st row payload)
    (Inv2 := fun st1 H L r => (∀ S, freshNonDeadPairs S L = 0) ∧
      ∀ (b : Block5) (S : Finset Bytes), toState st1 = b.absorbed → (∀ qa ∈ b.reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
        freshNonDeadPairs S L = 0 ∧ ∀ v st', r = ok (v, st') → toState st' = b.advanced)
    (fun st1 => by
      dsimp only [liftTr]
      refine oracleTracked_bind_squeeze_dead (B := 2) st1 _ (by decide)
        (fun H q a L r hd h => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd (h.1 S),
          fun b S hst1 hb => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd (h.2 b S hst1 hb).1, (h.2 b S hst1 hb).2⟩⟩)
        (fun blk =>
          oracleTracked_bind_advance_dead (B := 1) st1 _ (by decide)
            (fun H q a L r hd h hblk => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h hblk).1 S),
              fun b S hst1 hb => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h hblk).2 b S hst1 hb).1, ((h hblk).2 b S hst1 hb).2⟩⟩)
            (fun a =>
              oracleTracked_ok_lift (liftTrPair (Array U8 32#usize)) (blk, a) _
                (fun H ha _ => ⟨fun S => by simp [freshNonDeadPairs], fun b S hst1 hag => by
                  refine ⟨by simp [freshNonDeadPairs], fun v st' hres => ?_⟩
                  have hi := Result.ok_injective hres; cases hi
                  have hmem : (qAdvanceInput b.absorbed, b.advanced) ∈ b.reads := by
                    simp [Block5.reads, OpeningFrame5.address, qAdvanceInput, AspisV8R19.DuplexFrames.advance]
                  obtain ⟨_, hH⟩ := hag _ hmem
                  rw [ha, hst1, hH, toState_sourceState]⟩))))
    (fun _ _ _ h1 hne => False.elim (let ⟨st1, hok⟩ := h1.2.1; hne st1 hok))
    (fun H L1 st1 L2 r2 h1 h2 => by
      refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
        fun b S hs hr hp hlen hag => ?_⟩
      obtain ⟨hf1, hst1⟩ := h1.2.2 b S hs hr hp hlen hag
      obtain ⟨hf2, hst2⟩ := h2.2 b S (hst1 st1 rfl) hag
      exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hst2⟩))
    (by decide) (fun _ _ _ h => h)

theorem transcript_scalar_tracked (st : TrData) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    OracleTracked (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => transcript.Transcript.scalar Asm.oracleDigest (liftTr st H) row payload nonzero) 3
      (TrBlockInv st row payload) := by
  unfold transcript.Transcript.scalar
  refine oracleTracked_mono (oracleTracked_bind (transcript_block_tracked st row payload)
    (Inv2 := fun p _ L r => (∀ S, freshNonDeadPairs S L = 0) ∧ ∀ v st', r = ok (v, st') → st' = p.2)
    (fun p => by
      rcases p with ⟨blk, st1⟩; dsimp only [liftTrPair]
      refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ h => False.elim (hne _ h)⟩) fun out _ =>
        oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ h => False.elim (hne _ h)⟩) fun _ _ =>
        oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ h => False.elim (hne _ h)⟩) fun _ _ =>
        oracleTracked_ok_lift (liftTrPair aspis_core.field.wide_exact.WideExact) (out, st1) _
          (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun v st' h => by cases Result.ok_injective h; rfl⟩))
    (fun H L1 r1 h1 hne r2 hne2 => ⟨h1.1, fun b S hs hr hp hlen hag =>
      ⟨(h1.2 b S hs hr hp hlen hag).1, fun _ _ h => False.elim (hne2 _ h)⟩⟩)
    (fun H L1 p L2 r2 h1 h2 => by
      refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
        fun b S hs hr hp hlen hag => ?_⟩
      obtain ⟨hf1, hst1⟩ := h1.2 b S hs hr hp hlen hag
      refine ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by have := h2.1 S; omega)), ?_⟩
      intro v st' hres
      rw [h2.2 v st' hres]
      exact hst1 p.1 p.2 rfl))
    (by decide) (fun _ _ _ h => h)

theorem transcript_scalar_k_tracked (st : TrData) (row : U8) (payload : Slice U8) :
    OracleTracked (liftTrPair aspis_core.field.QM31)
      (fun H => transcript.Transcript.scalar_k Asm.oracleDigest (liftTr st H) row payload) 3
      (TrBlockInv st row payload) := by
  unfold transcript.Transcript.scalar_k
  refine oracleTracked_mono (oracleTracked_bind (transcript_block_tracked st row payload)
    (Inv2 := fun p _ L r => (∀ S, freshNonDeadPairs S L = 0) ∧ ∀ v st', r = ok (v, st') → st' = p.2)
    (fun p => by
      rcases p with ⟨blk, st1⟩; dsimp only [liftTrPair]
      refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ h => False.elim (hne _ h)⟩) fun out _ =>
        oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ h => False.elim (hne _ h)⟩) fun _ _ =>
        oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ h => False.elim (hne _ h)⟩) fun _ _ =>
        oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ h => False.elim (hne _ h)⟩) fun _ _ =>
        oracleTracked_ok_lift (liftTrPair aspis_core.field.QM31) (out, st1) _
          (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun v st' h => by cases Result.ok_injective h; rfl⟩))
    (fun H L1 r1 h1 hne r2 hne2 => ⟨h1.1, fun b S hs hr hp hlen hag =>
      ⟨(h1.2 b S hs hr hp hlen hag).1, fun _ _ h => False.elim (hne2 _ h)⟩⟩)
    (fun H L1 p L2 r2 h1 h2 => by
      refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
        fun b S hs hr hp hlen hag => ?_⟩
      obtain ⟨hf1, hst1⟩ := h1.2 b S hs hr hp hlen hag
      refine ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by have := h2.1 S; omega)), ?_⟩
      intro v st' hres
      rw [h2.2 v st' hres]
      exact hst1 p.1 p.2 rfl))
    (by decide) (fun _ _ _ h => h)

/-- Tracked `transcript.Transcript.new` (1 query). -/
theorem transcript_new_tracked (semState : Array U8 32#usize) (variant : transport.Variant) :
    OracleTracked liftTr
      (fun H => transcript.Transcript.new Asm.oracleDigest H semState variant) 1
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        ∀ (s0 s1 : State) (S : Finset Bytes),
          variant = .S2 → toState semState = s0 →
          (OpeningFrame5.start 2 s0).address ∈ S →
          H (OpeningFrame5.start 2 s0).address = s1 →
          freshNonDeadPairs S L = 0 ∧
            ∀ t0, res = ok t0 → toState t0 = s1) := by
  unfold transcript.Transcript.new
  simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok]
  simp only [← bind_tc_eq_local]
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun tag htag => ?_
  simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok]
  simp only [← bind_tc_eq_local]
  change OracleTracked liftTr
    (fun H => Asm.oracleDigest.digest H (transcriptNewParts tag semState) >>= fun a =>
      ok (liftTr a H)) 1 _
  have hdig := oracleTracked_digest (transcriptNewParts tag semState)
    (fun H L res =>
      L = [(Asm.digestAddress (transcriptNewParts tag semState),
            H (Asm.digestAddress (transcriptNewParts tag semState)))] ∧
      res = ok (Asm.sourceState (H (Asm.digestAddress (transcriptNewParts tag semState)))))
    (fun _ => ⟨rfl, rfl⟩)
  refine oracleTracked_mono (oracleTracked_bind hdig
    (fun a => oracleTracked_ok_lift liftTr a
      (fun _ L res => L = [] ∧ res = ok a) (fun _ => ⟨rfl, rfl⟩))
    (fun _ _ _ h1 hne => False.elim (hne _ h1.2))
    (fun H L1 a L2 res h1 h2 => by
      rcases h1 with ⟨rfl, hok1⟩; cases Result.ok_injective hok1
      rcases h2 with ⟨rfl, rfl⟩
      rw [List.append_nil]
      refine ⟨fun S => freshNonDeadPairs_singleton_le_one S _ _, ?_⟩
      intro s0 s1 S hvar hs0 hmem hH
      subst hvar
      have htag2 : tag = 2#u8 := by
        have h2 : transport.Variant.tag .S2 = ok 2#u8 := rfl
        rw [h2] at htag; exact (Result.ok_injective htag).symm
      subst htag2
      rw [opening_new_addr_eq semState s0 hs0]
      refine ⟨freshNonDeadPairs_singleton_of_mem S _ _ hmem, fun t0 ht0 => ?_⟩
      cases Result.ok_injective ht0
      rw [hH, toState_sourceState]))
    (by decide) (fun _ _ _ h => h)

private theorem extend_from_slice_u8_val (v : alloc.vec.Vec U8) (s : Slice U8) (v' : alloc.vec.Vec U8)
    (hfit : v.val.length + s.val.length ≤ Usize.max)
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v') :
    v'.val = v.val ++ s.val := by
  have hspec := PTOP.R2L.S8.vec_extend_from_slice_u8_spec v s hfit
  rcases hspec with ⟨w, hw, hval⟩
  rw [hw] at h
  cases Result.ok_injective h
  exact hval

/-- Tracked `verifier.second_alpha` (row 30, 3 queries). -/
theorem second_alpha_tracked (st : TrData) (v : verifier.View) :
    OracleTracked (liftTrPair aspis_core.field.wide_exact.WideExact)
      (fun H => verifier.second_alpha Asm.oracleDigest (liftTr st H) v) 3
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        ∀ (b : Block5) (S : Finset Bytes),
          v.variant = .S2 →
          toState st = b.before →
          b.row = 30 →
          (∃ fr, v.folded_root = some fr ∧
            fr.val.map Asm.sourceByte ++ v.round1.val.map Asm.sourceByte = b.payload ∧
            fr.val.length + v.round1.val.length < 2 ^ 32) →
          (∀ qa ∈ b.reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
          freshNonDeadPairs S L = 0 ∧
            ∀ val st', res = ok (val, st') → toState st' = b.advanced) := by
  unfold verifier.second_alpha
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun i hi => ?_
  refine oracleTracked_ite (fun hi2 => ?_) (fun hni2 => ?_)
  · refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun i1 _ =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun a ha =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun s hs =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun bytes1 hb1 =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun bytes2 hb2 => ?_
    refine oracleTracked_mono (transcript_scalar_tracked st 30#u8 (alloc.vec.Vec.deref bytes2) false)
      (le_refl _) (fun H L res h => ⟨h.1, fun b S hvar hst hrow hr1 hag => ?_⟩)
    rcases hr1 with ⟨fr, hfr, hpay, hlen⟩
    rw [hfr] at ha
    have ha_eq : a = fr := by
      simp [core.option.Option.unwrap] at ha; exact ha.symm
    subst ha_eq
    have hs_eq : s = Array.to_slice a := by
      simp [Aeneas.Std.lift] at hs; exact hs.symm
    subst hs_eq
    have humax : 2 ^ 32 - 1 ≤ Usize.max := PTOP.R2L.S8.usize_max_eq64 platformWord_holds
    have hb1_val : bytes1.val = a.val := by
      have hfit1 : (alloc.vec.Vec.with_capacity U8 i1).val.length + (Array.to_slice a).val.length ≤ Usize.max := by
        simp [alloc.vec.Vec.with_capacity, Array.to_slice, a.property]; omega
      have h1 := extend_from_slice_u8_val _ (Array.to_slice a) bytes1 hfit1 hb1
      simpa [alloc.vec.Vec.with_capacity, Array.to_slice] using h1
    have hb2_val : bytes2.val = a.val ++ v.round1.val := by
      have hfit2 : bytes1.val.length + v.round1.val.length ≤ Usize.max := by
        rw [hb1_val]; omega
      have h2 := extend_from_slice_u8_val bytes1 v.round1 bytes2 hfit2 hb2
      rw [hb1_val] at h2; exact h2
    have hderef : (alloc.vec.Vec.deref bytes2).val = a.val ++ v.round1.val := by
      simpa [alloc.vec.Vec.deref] using hb2_val
    have hmap : (alloc.vec.Vec.deref bytes2).val.map Asm.sourceByte = b.payload := by
      rw [hderef, List.map_append]; exact hpay
    have hlen' : (alloc.vec.Vec.deref bytes2).val.length < 2 ^ 32 := by
      rw [hderef, List.length_append]; exact hlen
    exact h.2 b S hst (by simpa using hrow.symm) hmap hlen' hag
  · refine oracleTracked_mono
      (oracleTracked_ok_lift (liftTrPair aspis_core.field.wide_exact.WideExact)
        (aspis_core.field.wide_exact.WideExact.ZERO, st)
        (fun _ L res => L = [] ∧ res = ok (aspis_core.field.wide_exact.WideExact.ZERO, st))
        (fun _ => ⟨rfl, rfl⟩))
      (by decide) (fun H L res h => by
        rcases h with ⟨rfl, rfl⟩
        refine ⟨fun S => by simp [freshNonDeadPairs], fun b S hvar _ _ _ _ => ?_⟩
        rw [hvar] at hi
        have h2 : transport.Variant.folds .S2 = ok 2#usize := by
          simp [transport.Variant.folds, transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
            bind_ok, transport.Variant.read_discriminant]
        rw [h2] at hi
        exact False.elim (hni2 (Result.ok_injective hi).symm))

private theorem array_index_update_same_8 {α : Type} [Inhabited α]
    (arr : Array α 8#usize) (k : Usize) (hk : k.val < 8) (v : α)
    (arr' : Array α 8#usize) (w : α)
    (hu : Array.update arr k v = ok arr') (hi : Array.index_usize arr' k = ok w) : w = v := by
  have h1 := PTOP.R2L.S8.array_update_pub arr k v (by simpa using hk)
  rcases h1 with ⟨a1, ha1, hval1⟩
  rw [ha1] at hu
  have ha1' : a1 = arr' := Result.ok_injective hu
  subst arr'
  have h2 := PTOP.R2L.S8.array_index_usize_pub a1 k (by simpa using hk)
  rw [hi] at h2
  have heq := Result.ok_injective h2
  rw [heq, hval1]
  have hlen : k.val < arr.val.length := by rw [arr.property]; exact hk
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]

private theorem array_index_mut_back_0_8 {α : Type} [Inhabited α]
    (arr : Array α 8#usize) (im : α × (α → Array α 8#usize)) (v w : α)
    (hm : Array.index_mut_usize arr 0#usize = ok im)
    (hi : Array.index_usize (im.2 v) 0#usize = ok w) : w = v := by
  have h0 : (0#usize).val < 8 := by decide
  have hm' : Array.index_mut_usize arr 0#usize = ok (arr.val[0]!, fun x => arr.set 0#usize x) := by
    simp [Array.index_mut_usize, Array.index_usize, Array.update]
  rw [hm'] at hm
  have hm'' := Result.ok_injective hm
  rw [← hm''] at hi
  dsimp only at hi
  have h2 := PTOP.R2L.S8.array_index_usize_pub (arr.set 0#usize v) 0#usize (by simpa using h0)
  rw [hi] at h2
  have heq := Result.ok_injective h2
  rw [heq]
  have hlen : (0#usize).val < arr.val.length := by rw [arr.property]; exact h0
  simp [Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]

private theorem scanner_sq_mem (g : GamePublication) (k : Nat) (hk : k < 8) :
    (qChallengeInput (g.answer10 (95 + 2 * k)), g.answer10 (96 + 2 * k)) ∈ (scanner10 g).reads := by
  change _ ∈ _ :: _
  refine List.mem_cons_of_mem _ ?_
  refine List.mem_flatMap.mpr ⟨scannerPair10 g k,
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
  simp [Pair5.reads, scannerPair10, OpeningFrame5.address, qChallengeInput]

private theorem scanner_adv_mem (g : GamePublication) (k : Nat) (hk : k < 8) :
    (qAdvanceInput (g.answer10 (95 + 2 * k)), g.answer10 (97 + 2 * k)) ∈ (scanner10 g).reads := by
  change _ ∈ _ :: _
  refine List.mem_cons_of_mem _ ?_
  refine List.mem_flatMap.mpr ⟨scannerPair10 g k,
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
  simp [Pair5.reads, scannerPair10, OpeningFrame5.address, qAdvanceInput]

private theorem array_update_val_8 {α : Type} (arr : Array α 8#usize) (k : Usize) (hk : k.val < 8)
    (v : α) (arr' : Array α 8#usize) (hu : Array.update arr k v = ok arr') :
    arr'.val = arr.val.set k.val v := by
  have h1 := PTOP.R2L.S8.array_update_pub arr k v (by simpa using hk)
  rcases h1 with ⟨a1, ha1, hval1⟩
  rw [ha1] at hu
  have ha1' := Result.ok_injective hu
  subst arr'; exact hval1

private theorem array_index_mut_back_0_val_8 {α : Type} [Inhabited α]
    (arr : Array α 8#usize) (im : α × (α → Array α 8#usize)) (v : α)
    (hm : Array.index_mut_usize arr 0#usize = ok im) :
    (im.2 v).val = arr.val.set 0 v := by
  have hm' : Array.index_mut_usize arr 0#usize = ok (arr.val[0]!, fun x => arr.set 0#usize x) := by
    simp [Array.index_mut_usize, Array.index_usize]
  rw [hm'] at hm
  have hm'' := Result.ok_injective hm
  rw [← hm'']; simp

private theorem resMapL_bind {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    resMapL f (Aeneas.Std.bind r k) = Aeneas.Std.bind r (fun a => resMapL f (k a)) := by
  cases r with
  | ret a => simp [bind_ok, resMapL]
  | vis i k' =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k'
    rw [he]; simp [bind_fail, resMapL]
  | div => simp [bind_div, resMapL]

private theorem queriesPostStep_lift (st1 : TrData) (H : Hash)
    (b15 b16 : Array (Array U8 32#usize) 8#usize) :
    queriesPostStep (liftTr st1 H) b15 b16 =
      resMapL (fun p => liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error) p H)
        (resMapL (fun p => (p.1, p.2.state)) (queriesPostStep (liftTr st1 (fun _ => 0)) b15 b16)) := by
  have hcomp : ∀ r : Result ((core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash),
      resMapL (fun p => liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error) p H)
        (resMapL (fun p => (p.1, p.2.state)) r) =
      resMapL (fun p => (p.1, { state := p.2.state, hash := H })) r := by
    intro r
    cases r with
    | ret a => simp [resMapL, liftTrPair, liftTr]
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      rw [he]; simp [resMapL]
    | div => simp [resMapL]
  rw [hcomp]
  unfold queriesPostStep liftTr
  simp only [resMapL_bind]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun cf => ?_))))
  cases cf with
  | Continue val =>
    rcases val with ⟨q, state7⟩
    simp [bind_tc_eq_local, resMapL_bind, resMapL_ok]
  | Break residual =>
    simp only [bind_tc_eq_local, resMapL_bind, resMapL_ok]

private theorem queryAnswers5_eq_scanner10 (H : Hash) (g : GamePublication)
    (hH : ∀ qa ∈ (scanner10 g).reads, H qa.1 = qa.2) :
    queryAnswers5 H (scanner10 g).before (scanner10 g).payload = scanner10 g := by
  have habs : H (OpeningFrame5.absorb (scanner10 g).before 31 (scanner10 g).payload).address = g.answer10 95 :=
    hH _ (List.mem_cons_self ..)
  have hpairs : pairsAnswers5 H 8 (g.answer10 95) = (List.range 8).map (scannerPair10 g) := by
    have hstep : ∀ k (hk : k ≤ 8),
        pairsAnswers5 H (8 - k) (g.answer10 (95 + 2 * k)) =
          (List.range' k (8 - k)).map (scannerPair10 g) := by
      intro k hk
      induction h : (8 - k) generalizing k with
      | zero => simp [pairsAnswers5]
      | succ m ih =>
        have hk8 : k < 8 := by omega
        have hsq := hH _ (scanner_sq_mem g k hk8)
        have hadv := hH _ (scanner_adv_mem g k hk8)
        simp only [pairsAnswers5, List.range'_succ, List.map_cons]
        have hsq' : H (OpeningFrame5.squeeze (g.answer10 (95 + 2 * k))).address = g.answer10 (96 + 2 * k) := by
          simpa [OpeningFrame5.address, qChallengeInput] using hsq
        have hadv' : H (OpeningFrame5.advance (g.answer10 (95 + 2 * k))).address = g.answer10 (97 + 2 * k) := by
          simpa [OpeningFrame5.address, qAdvanceInput] using hadv
        rw [hsq', hadv']
        have htail := ih (k + 1) (by omega) (by omega)
        rw [show 95 + 2 * (k + 1) = 97 + 2 * k by omega] at htail
        rw [htail]
        simp [scannerPair10]
    simpa [List.range_eq_range'] using hstep 0 (by omega)
  unfold queryAnswers5
  dsimp only [scanner10] at habs ⊢
  rw [habs, hpairs]

/-- Tracked `transcript.Transcript.queries` (row 31, 17 queries: 1 absorb + 8 dead pairs). -/
theorem transcript_queries_tracked (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (st : TrData) (row : U8) (payload : Slice U8) :
    OracleTracked (liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error))
      (fun H => transcript.Transcript.queries Asm.oracleDigest (liftTr st H) row payload) 17
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        ∀ (g : GamePublication) (S : Finset Bytes),
          row = 31#u8 →
          toState st = (scanner10 g).before →
          payload.val.map Asm.sourceByte = (scanner10 g).payload →
          payload.val.length < 2 ^ 32 →
          (∀ qa ∈ (scanner10 g).reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
          freshNonDeadPairs S L = 0 ∧
            ∀ qs st', res = ok (.Ok qs, st') → toState st' = (rhoRow10 g).before) := by
  refine oracleTracked_congr (fun H => transcript_queries_eq_body (liftTr st H) row payload) ?_
  simp only [← bind_tc_eq_local]
  have habs : OracleTracked liftTr
      (fun H => transcript.Transcript.absorb Asm.oracleDigest (liftTr st H) row payload) 1
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        (∃ st1, res = ok st1) ∧
        ∀ (g : GamePublication) (S : Finset Bytes),
          row = 31#u8 → toState st = (scanner10 g).before →
          payload.val.map Asm.sourceByte = (scanner10 g).payload →
          payload.val.length < 2 ^ 32 →
          (∀ qa ∈ (scanner10 g).reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
          freshNonDeadPairs S L = 0 ∧
            ∀ st1, res = ok st1 → toState st1 = g.answer10 95) := by
    refine oracleTracked_mono (transcript_absorb_tracked st row payload) (le_refl _) ?_
    intro H L res h
    refine ⟨h.1, h.2.1, fun g S hrow hst hpay hlen hag => ?_⟩
    let b1 : Block5 := {
      before := (scanner10 g).before
      row := 31
      payload := (scanner10 g).payload
      absorbed := g.answer10 95
      squeezed := g.answer10 96
      advanced := g.answer10 97
    }
    have hb1_reads : ∀ qa ∈ b1.reads, qa ∈ (scanner10 g).reads := by
      intro qa hqa
      simp only [Block5.reads, b1, List.mem_cons, List.not_mem_nil, or_false] at hqa
      change qa ∈ _ :: _
      rcases hqa with rfl | rfl | rfl
      · exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem _ ?_
        refine List.mem_flatMap.mpr ⟨scannerPair10 g 0,
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩, ?_⟩
        simp [Pair5.reads, scannerPair10, scanner10]
      · refine List.mem_cons_of_mem _ ?_
        refine List.mem_flatMap.mpr ⟨scannerPair10 g 0,
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩, ?_⟩
        simp [Pair5.reads, scannerPair10, scanner10]
    exact h.2.2 b1 S hst (by rw [hrow]; rfl) hpay hlen (fun qa hqa => hag qa (hb1_reads qa hqa))
  refine oracleTracked_mono (oracleTracked_bind habs
    (Inv2 := fun st1 H L r => (∀ S, freshNonDeadPairs S L = 0) ∧
      ∀ (g : GamePublication) (S : Finset Bytes), toState st1 = g.answer10 95 →
        (∀ qa ∈ (scanner10 g).reads, qa.1 ∈ S ∧ H qa.1 = qa.2) →
        freshNonDeadPairs S L = 0 ∧ ∀ qs st', r = ok (.Ok qs, st') → toState st' = (rhoRow10 g).before)
    (fun st1 => by
      dsimp only [liftTr]
      refine oracleTracked_bind_squeeze_dead (B := 16) st1 _ (by decide)
        (fun H q a L r hd h => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd (h.1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd (h.2 g S hst1 hag).1, (h.2 g S hst1 hag).2⟩⟩)
        fun a1 =>
      oracleTracked_bind_const (fun _ _ hne _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) (fun im0 him0 => by
      unfold queriesBody; dsimp only [liftTr]
      simp only [← bind_tc_eq_local]
      exact oracleTracked_bind_advance_dead (B := 15) st1 _ (by decide)
        (fun H q a L r hd h ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha1).2 g S hst1 hag).1, ((h ha1).2 g S hst1 hag).2⟩⟩)
        fun a2 =>
      oracleTracked_bind_const (fun _ _ hne _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state0 hst0 =>
      oracleTracked_bind_squeeze_dead (B := 14) state0 _ (by decide)
        (fun H q a L r hd h ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha2 ha1).2 g S hst1 hag).1, ((h ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a3 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b3 hb3 =>
      oracleTracked_bind_advance_dead (B := 13) state0 _ (by decide)
        (fun H q a L r hd h ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a4 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b4 hb4 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state1 hst1' =>
      oracleTracked_bind_squeeze_dead (B := 12) state1 _ (by decide)
        (fun H q a L r hd h ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a5 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b5 hb5 =>
      oracleTracked_bind_advance_dead (B := 11) state1 _ (by decide)
        (fun H q a L r hd h ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a6 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b6 hb6 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state2 hst2' =>
      oracleTracked_bind_squeeze_dead (B := 10) state2 _ (by decide)
        (fun H q a L r hd h ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a7 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b7 hb7 =>
      oracleTracked_bind_advance_dead (B := 9) state2 _ (by decide)
        (fun H q a L r hd h ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a8 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b8 hb8 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state3 hst3' =>
      oracleTracked_bind_squeeze_dead (B := 8) state3 _ (by decide)
        (fun H q a L r hd h ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a9 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b9 hb9 =>
      oracleTracked_bind_advance_dead (B := 7) state3 _ (by decide)
        (fun H q a L r hd h ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a10 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b10 hb10 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state4 hst4' =>
      oracleTracked_bind_squeeze_dead (B := 6) state4 _ (by decide)
        (fun H q a L r hd h ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a11 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b11 hb11 =>
      oracleTracked_bind_advance_dead (B := 5) state4 _ (by decide)
        (fun H q a L r hd h ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a12 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b12 hb12 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state5 hst5' =>
      oracleTracked_bind_squeeze_dead (B := 4) state5 _ (by decide)
        (fun H q a L r hd h ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a13 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b13 hb13 =>
      oracleTracked_bind_advance_dead (B := 3) state5 _ (by decide)
        (fun H q a L r hd h ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a14 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b14 hb14 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun state6 hst6' =>
      oracleTracked_bind_squeeze_dead (B := 2) state6 _ (by decide)
        (fun H q a L r hd h ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a15 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b15 hb15 =>
      oracleTracked_bind_advance_dead (B := 1) state6 _ (by decide)
        (fun H q a L r hd h ha15 ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha15 ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).1 S),
          fun g S hst1 hag => ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h ha15 ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).1, ((h ha15 ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1).2 g S hst1 hag).2⟩⟩)
        fun a16 =>
      oracleTracked_bind_const (fun _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun b16 hb16 =>
      oracleTracked_congr (fun H => queriesPostStep_lift st1 H b15 b16)
        (oracleTracked_const_lift (liftTrPair (core.result.Result (Array U32 22#usize) verifier.Error))
          (resMapL (fun (p : core.result.Result (Array U32 22#usize) verifier.Error × transcript.Transcript Hash) =>
            (p.1, p.2.state)) (queriesPostStep (liftTr st1 (fun _ => 0)) b15 b16)) _
          (fun H ha16 ha15 ha14 ha13 ha12 ha11 ha10 ha9 ha8 ha7 ha6 ha5 ha4 ha3 ha2 ha1 => by
            refine ⟨fun S => by simp [freshNonDeadPairs], fun g S hst1 hag => ?_⟩
            refine ⟨by simp [freshNonDeadPairs], fun qs st' hres => ?_⟩
            have e0 : state0 = a2 := array_index_mut_back_0_8 _ im0 a2 state0 him0 hst0
            have e1 : state1 = a4 := array_index_update_same_8 _ 1#usize (by decide) a4 b4 state1 hb4 hst1'
            have e2 : state2 = a6 := array_index_update_same_8 _ 2#usize (by decide) a6 b6 state2 hb6 hst2'
            have e3 : state3 = a8 := array_index_update_same_8 _ 3#usize (by decide) a8 b8 state3 hb8 hst3'
            have e4 : state4 = a10 := array_index_update_same_8 _ 4#usize (by decide) a10 b10 state4 hb10 hst4'
            have e5 : state5 = a12 := array_index_update_same_8 _ 5#usize (by decide) a12 b12 state5 hb12 hst5'
            have e6 : state6 = a14 := array_index_update_same_8 _ 6#usize (by decide) a14 b14 state6 hb14 hst6'
            have sq0 : a1 = Asm.sourceState (g.answer10 96) := by
              rw [ha1, hst1, (hag _ (scanner_sq_mem g 0 (by decide))).2]
            have adv0 : a2 = Asm.sourceState (g.answer10 97) := by
              rw [ha2, hst1, (hag _ (scanner_adv_mem g 0 (by decide))).2]
            have s0 : toState state0 = g.answer10 97 := by rw [e0, adv0, toState_sourceState]
            have sq1 : a3 = Asm.sourceState (g.answer10 98) := by
              rw [ha3, s0, (hag _ (scanner_sq_mem g 1 (by decide))).2]
            have adv1 : a4 = Asm.sourceState (g.answer10 99) := by
              rw [ha4, s0, (hag _ (scanner_adv_mem g 1 (by decide))).2]
            have s1 : toState state1 = g.answer10 99 := by rw [e1, adv1, toState_sourceState]
            have sq2 : a5 = Asm.sourceState (g.answer10 100) := by
              rw [ha5, s1, (hag _ (scanner_sq_mem g 2 (by decide))).2]
            have adv2 : a6 = Asm.sourceState (g.answer10 101) := by
              rw [ha6, s1, (hag _ (scanner_adv_mem g 2 (by decide))).2]
            have s2 : toState state2 = g.answer10 101 := by rw [e2, adv2, toState_sourceState]
            have sq3 : a7 = Asm.sourceState (g.answer10 102) := by
              rw [ha7, s2, (hag _ (scanner_sq_mem g 3 (by decide))).2]
            have adv3 : a8 = Asm.sourceState (g.answer10 103) := by
              rw [ha8, s2, (hag _ (scanner_adv_mem g 3 (by decide))).2]
            have s3 : toState state3 = g.answer10 103 := by rw [e3, adv3, toState_sourceState]
            have sq4 : a9 = Asm.sourceState (g.answer10 104) := by
              rw [ha9, s3, (hag _ (scanner_sq_mem g 4 (by decide))).2]
            have adv4 : a10 = Asm.sourceState (g.answer10 105) := by
              rw [ha10, s3, (hag _ (scanner_adv_mem g 4 (by decide))).2]
            have s4 : toState state4 = g.answer10 105 := by rw [e4, adv4, toState_sourceState]
            have sq5 : a11 = Asm.sourceState (g.answer10 106) := by
              rw [ha11, s4, (hag _ (scanner_sq_mem g 5 (by decide))).2]
            have adv5 : a12 = Asm.sourceState (g.answer10 107) := by
              rw [ha12, s4, (hag _ (scanner_adv_mem g 5 (by decide))).2]
            have s5 : toState state5 = g.answer10 107 := by rw [e5, adv5, toState_sourceState]
            have sq6 : a13 = Asm.sourceState (g.answer10 108) := by
              rw [ha13, s5, (hag _ (scanner_sq_mem g 6 (by decide))).2]
            have adv6 : a14 = Asm.sourceState (g.answer10 109) := by
              rw [ha14, s5, (hag _ (scanner_adv_mem g 6 (by decide))).2]
            have s6 : toState state6 = g.answer10 109 := by rw [e6, adv6, toState_sourceState]
            have sq7 : a15 = Asm.sourceState (g.answer10 110) := by
              rw [ha15, s6, (hag _ (scanner_sq_mem g 7 (by decide))).2]
            have adv7 : a16 = Asm.sourceState (g.answer10 111) := by
              rw [ha16, s6, (hag _ (scanner_adv_mem g 7 (by decide))).2]
            have hb15_val : b15.val = [a1, a3, a5, a7, a9, a11, a13, a15] := by
              rw [array_update_val_8 _ 7#usize (by decide) a15 b15 hb15,
                  array_update_val_8 _ 6#usize (by decide) a13 b13 hb13,
                  array_update_val_8 _ 5#usize (by decide) a11 b11 hb11,
                  array_update_val_8 _ 4#usize (by decide) a9 b9 hb9,
                  array_update_val_8 _ 3#usize (by decide) a7 b7 hb7,
                  array_update_val_8 _ 2#usize (by decide) a5 b5 hb5,
                  array_update_val_8 _ 1#usize (by decide) a3 b3 hb3,
                  array_index_mut_back_0_val_8 _ im0 a1 him0]
              rfl
            have hb16_val : b16.val = [a2, a4, a6, a8, a10, a12, a14, a16] := by
              rw [array_update_val_8 _ 7#usize (by decide) a16 b16 hb16,
                  array_update_val_8 _ 6#usize (by decide) a14 b14 hb14,
                  array_update_val_8 _ 5#usize (by decide) a12 b12 hb12,
                  array_update_val_8 _ 4#usize (by decide) a10 b10 hb10,
                  array_update_val_8 _ 3#usize (by decide) a8 b8 hb8,
                  array_update_val_8 _ 2#usize (by decide) a6 b6 hb6,
                  array_update_val_8 _ 1#usize (by decide) a4 b4 hb4,
                  array_index_mut_back_0_val_8 _ im0 a2 him0]
              rfl
            have hqeq : queryAnswers5 H (scanner10 g).before (scanner10 g).payload = scanner10 g :=
              queryAnswers5_eq_scanner10 H g (fun qa hqa => (hag qa hqa).2)
            letI : Inhabited Pair5 := ⟨⟨zero, zero, zero⟩⟩
            have h15 : ∀ j, j < 8 → b15.val[j]! =
                Asm.sourceState (queryAnswers5 H (scanner10 g).before (scanner10 g).payload).pairs[j]!.squeezed := by
              intro j hj; rw [hqeq, hb15_val]
              interval_cases j <;> simp [scanner10, scannerPair10, sq0, sq1, sq2, sq3, sq4, sq5, sq6, sq7]
            have h16 : ∀ j, j < 8 → b16.val[j]! =
                Asm.sourceState (queryAnswers5 H (scanner10 g).before (scanner10 g).payload).pairs[j]!.advanced := by
              intro j hj; rw [hqeq, hb16_val]
              interval_cases j <;> simp [scanner10, scannerPair10, adv0, adv1, adv2, adv3, adv4, adv5, adv6, adv7]
            have hmod := PTOP.R2L.Facts.queries_post_step_matches_model platformWord_holds hmapQ H
              (scanner10 g).before (scanner10 g).payload b15 b16 h15 h16
            rcases hmod with ⟨resM, trM, hqpsM, hmatch⟩
            have hst1_eq : st1 = Asm.sourceState (queryAnswers5 H (scanner10 g).before (scanner10 g).payload).absorbed := by
              have hval : st1.val = (Asm.sourceState (queryAnswers5 H (scanner10 g).before (scanner10 g).payload).absorbed).val := by
                rw [hqeq, show (scanner10 g).absorbed = g.answer10 95 from rfl, ← hst1, sourceState_toState_val]
              have listN_toList_inj : ∀ {n : Nat} {l1 l2 : Data.ListN.ListN U8 n},
                  l1.toList = l2.toList → l1 = l2 := by
                intro n
                induction n with
                | zero => intro l1 l2 _; cases l1; cases l2; rfl
                | succ n ih =>
                  intro l1 l2 h
                  cases l1 with
                  | cons a1 t1 =>
                    cases l2 with
                    | cons a2 t2 =>
                      have h' : a1 :: t1.toList = a2 :: t2.toList := h
                      injection h' with ha ht
                      rw [ha, ih ht]
              cases st1; cases hsrc : Asm.sourceState (queryAnswers5 H (scanner10 g).before (scanner10 g).payload).absorbed
              rw [hsrc] at hval
              exact congrArg Aeneas.Std.Array.mk (listN_toList_inj hval)
            have hqps0 : queriesPostStep (liftTr st1 H) b15 b16 = ok (resM, trM) := by
              rw [hst1_eq]; exact hqpsM
            have hqps_res : queriesPostStep (liftTr st1 H) b15 b16 = ok (.Ok qs, liftTr st' H) := by
              rw [queriesPostStep_lift, hres, resMapL_ok]; rfl
            rw [hqps0] at hqps_res
            have hpair := Result.ok_injective hqps_res
            have hres_eq : resM = .Ok qs := congrArg Prod.fst hpair
            have htr_eq : trM = liftTr st' H := congrArg Prod.snd hpair
            rw [hqeq] at hmatch
            cases hout : (scanner10 g).outcome with
            | exhausted _ =>
              rw [hout] at hmatch
              rcases hmatch with ⟨e, he⟩
              rw [hres_eq] at he; cases he
            | accepted pos sel =>
              rw [hout] at hmatch
              rcases hmatch with ⟨_, htr_sel⟩
              have hst'_eq : st' = Asm.sourceState sel := by
                have := congrArg transcript.Transcript.state (htr_eq.symm.trans htr_sel)
                exact this
              rw [hst'_eq, toState_sourceState]
              simp [rhoRow10, hout]))))
    (fun _ _ _ h1 hne => False.elim (let ⟨st1, hok⟩ := h1.2.1; hne st1 hok))
    (fun H L1 st1 L2 r2 h1 h2 => by
      refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
        fun g S hrow hst hpay hlen hag => ?_⟩
      obtain ⟨hf1, hst1⟩ := h1.2.2 g S hrow hst hpay hlen hag
      obtain ⟨hf2, hst2⟩ := h2.2 g S (hst1 st1 rfl) hag
      exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hst2⟩))
    (by decide) (fun _ _ _ h => h)

/-! ## 7. Tracked Semantic Transcript (`r1_wire.*`, `r1_semantic.*`) -/

/-- State match between `SemData` and `transcriptLogX`: `next_row ≤ 27` and
`toState state = g.answer10 (3 * next_row)`. -/
def SemStateMatch (pub' : PVSim.Causal.Publication) (tc : Reader40) (s : SemData) : Prop :=
  s.next_row.val ≤ 27 ∧
  toState s.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 (3 * s.next_row.val)

private theorem map_err_err_ne_ok {α ε ε' F : Type} (inst : core.ops.function.FnOnce F ε ε')
    (f : F) (e : ε) (r : core.result.Result α ε') (v : α)
    (h : core.result.Result.map_err inst (.Err e) f = ok r) : r ≠ .Ok v := by
  unfold core.result.Result.map_err at h
  simp only [bind_tc_eq_local] at h
  generalize inst.call_once f e = res at h
  cases res with
  | ret e' => rw [bind_ok] at h; intro heq; subst heq; cases Result.ok_injective h
  | vis i k' =>
    obtain ⟨err, herr⟩ := result_vis_eq_fail i k'
    rw [herr, bind_fail] at h
    exact False.elim (fail_ne_ok_local err r h)
  | div =>
    rw [bind_div] at h
    exact False.elim (div_ne_ok_local r h)

theorem sem_public_transcript_tracked
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1_root : Array U8 32#usize) :
    OracleTracked liftSemRes
      (fun H => r1_semantic.public_transcript Asm.oracleDigest pub H c1_root) 1
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          (∀ bvec, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bvec) →
            bvec.val.map Asm.sourceByte = x.pubBytes) →
          toState c1_root = pub'.roots.1 →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ s0, res = ok (.Ok s0) → SemStateMatch pub' tc s0) := by
  unfold r1_semantic.public_transcript
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun r hr =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun r1 hr1 =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf hcf => ?_
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never (α := r1_wire.SemanticTranscript Hash) residual
    refine oracleTracked_congr (fun _ => he) ?_
    refine oracleTracked_mono (oracleTracked_ok_lift liftSemRes (.Err e)
      (fun _ L res => L = [] ∧ res = ok (.Err e)) (fun _ => ⟨rfl, rfl⟩))
      (Nat.zero_le _) (fun H L res h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩)
  | Continue bvec =>
    have hpb_ok : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub =
        ok (.Ok bvec) := by
      cases r with
      | Ok bv =>
        simp only [core.result.Result.map_err, bind_ok] at hr1
        cases Result.ok_injective hr1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hcf
        cases Result.ok_injective hcf
        exact hr
      | Err _ =>
        have hr1_ok : r1 = .Ok bvec := by
          cases r1 with
          | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf; rfl
          | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf
        exact False.elim (map_err_err_ne_ok _ _ _ _ bvec hr1 hr1_ok)
    unfold r1_wire.SemanticTranscript.new
    refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun r2 hr2 =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun r3 hr3 =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf1 hcf1 => ?_
    cases cf1 with
    | Break residual =>
      obtain ⟨e, he⟩ := from_residual_never (α := r1_wire.SemanticTranscript Hash) residual
      refine oracleTracked_congr (fun _ => he) ?_
      refine oracleTracked_mono (oracleTracked_ok_lift liftSemRes (.Err e)
        (fun _ L res => L = [] ∧ res = ok (.Err e)) (fun _ => ⟨rfl, rfl⟩))
        (Nat.zero_le _) (fun H L res h => by
          rcases h with ⟨rfl, rfl⟩
          exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
            ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩)
    | Continue val =>
      have hval_len : val.val = (alloc.vec.Vec.deref bvec).val.length := by
        have htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
            (Slice.len (alloc.vec.Vec.deref bvec)) = ok (.Ok val) := by
          cases r2 with
          | Ok v2 =>
            simp only [core.result.Result.map_err, bind_ok] at hr3
            cases Result.ok_injective hr3
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hcf1
            cases Result.ok_injective hcf1
            exact hr2
          | Err _ =>
            have hr3_ok : r3 = .Ok val := by
              cases r3 with
              | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; cases Result.ok_injective hcf1; rfl
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; cases Result.ok_injective hcf1
            exact False.elim (map_err_err_ne_ok _ _ _ _ val hr3 hr3_ok)
        unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
          core.num.tryFromUScalar at htry
        split at htry
        · rename_i hle
          cases Result.ok_injective htry
          have hlt : (Slice.len (alloc.vec.Vec.deref bvec)).val < 2 ^ 32 := by
            have : (Slice.len (alloc.vec.Vec.deref bvec)).val ≤ UScalar.max .U32 := hle
            scalar_tac
          simp only [Slice.len, UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (by simpa [Slice.len] using hlt)
        · cases Result.ok_injective htry
      simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok]
      simp only [← bind_tc_eq_local]
      let parts := Array.to_slice (Array.make 5#usize
        [r1_wire.DOMAIN,
         Array.to_slice (Array.make 1#usize [0#u8]),
         Array.to_slice (core.num.U32.to_le_bytes val),
         alloc.vec.Vec.deref bvec,
         Array.to_slice c1_root])
      have hdig := oracleTracked_digest parts
        (fun H L res =>
          L = [(Asm.digestAddress parts, H (Asm.digestAddress parts))] ∧
          res = ok (Asm.sourceState (H (Asm.digestAddress parts))))
        (fun _ => ⟨rfl, rfl⟩)
      refine oracleTracked_mono (oracleTracked_bind hdig
        (fun a1 => oracleTracked_ok_lift liftSemRes (.Ok ⟨a1, 0#u8⟩)
          (fun _ L res => L = [] ∧ res = ok (.Ok ⟨a1, 0#u8⟩)) (fun _ => ⟨rfl, rfl⟩))
        (fun _ _ _ h1 hne => False.elim (hne _ h1.2))
        (fun H L1 a1 L2 res h1 h2 => by
          rcases h1 with ⟨rfl, hok1⟩; cases Result.ok_injective hok1
          rcases h2 with ⟨rfl, rfl⟩
          rw [List.append_nil]
          refine ⟨fun S => freshNonDeadPairs_singleton_le_one S _ _, ?_⟩
          intro x pub' tc S hpubB hc1 hag
          have hpb_eq : (alloc.vec.Vec.deref bvec).val.map Asm.sourceByte = x.pubBytes := by
            simpa [alloc.vec.Vec.deref] using hpubB bvec hpb_ok
          have haddr : Asm.digestAddress parts = AspisRR.Repaired.frameAddress x (.start pub'.roots.1) :=
            semantic_new_addr_eq val (alloc.vec.Vec.deref bvec) c1_root x pub'.roots.1
              hpb_eq hval_len hc1
          obtain ⟨hS, hH⟩ := hag _ (mem_transcriptLogX_start x pub' tc)
          refine ⟨by rw [haddr]; exact freshNonDeadPairs_singleton_of_mem S _ _ hS, fun s0 hs0 => ?_⟩
          have hs0_eq : s0 = ⟨Asm.sourceState (H (Asm.digestAddress parts)), 0#u8⟩ :=
            (core.result.Result.Ok.inj (Result.ok_injective hs0)).symm
          subst hs0_eq
          exact ⟨by show (0#u8).val ≤ 27; decide, by rw [haddr, hH, toState_sourceState]; rfl⟩))
        (by decide) (fun _ _ _ h => h)

private theorem sem_sample_block_tracked (s : SemData) (row : U8) (framed : Slice U8) :
    OracleTracked (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.sample_block_validated Asm.oracleDigest (liftSem s H) row framed) 3
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          row.val < 27 →
          SemStateMatch pub' tc s →
          framed.val.map Asm.sourceByte =
            (let sp := semanticPayloadOf pub'.roots.2.1 pub'.records row.val; framed4 sp.1 sp.2) →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ blk s', res = ok (.Ok blk, s') → SemStateMatch pub' tc s' ∧ s'.next_row.val = row.val + 1) := by
  unfold r1_wire.SemanticTranscript.sample_block_validated liftSem
  dsimp only
  refine oracleTracked_ite (fun hne => ?_) (fun heq => ?_)
  · refine oracleTracked_mono
      (oracleTracked_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
        (.Err (r1_wire.Error.RowOrder s.next_row row), s)
        (fun _ L res => L = [] ∧ res = ok (.Err (r1_wire.Error.RowOrder s.next_row row), s))
        (fun _ => ⟨rfl, rfl⟩))
      (by decide) (fun _ _ _ h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ _ h => by cases Result.ok_injective h⟩⟩)
  · have hrow_eq : row = s.next_row := by
      by_contra h; exact heq (by simp [h])
    let parts := Array.to_slice (Array.make 3#usize
      [Array.to_slice s.state,
       Array.to_slice (Array.make 2#usize [0#u8, U8.wrapping_add 160#u8 row]),
       framed])
    have hdig_eq : ∀ H, (do
        let s1 ← Aeneas.Std.lift (Array.to_slice s.state)
        let i ← Aeneas.Std.lift (U8.wrapping_add 160#u8 row)
        let s2 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [0#u8, i]))
        let s3 ← Aeneas.Std.lift (Array.to_slice (Array.make 3#usize [s1, s2, framed]))
        let absorbed ← Asm.oracleDigest.digest H s3
        let s4 ← Aeneas.Std.lift (Array.to_slice absorbed)
        let s5 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [1#u8]))
        let s6 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s4, s5]))
        let block ← Asm.oracleDigest.digest H s6
        let s7 ← Aeneas.Std.lift (Array.to_slice absorbed)
        let s8 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [2#u8]))
        let s9 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s7, s8]))
        let a ← Asm.oracleDigest.digest H s9
        let i1 ← Aeneas.Std.lift (U8.wrapping_add s.next_row 1#u8)
        ok (core.result.Result.Ok block, ({ state := a, next_row := i1, hash := H } : r1_wire.SemanticTranscript Hash))) =
      (Asm.oracleDigest.digest H parts >>= fun absorbed => do
        let s4 ← Aeneas.Std.lift (Array.to_slice absorbed)
        let s5 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [1#u8]))
        let s6 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s4, s5]))
        let block ← Asm.oracleDigest.digest H s6
        let s7 ← Aeneas.Std.lift (Array.to_slice absorbed)
        let s8 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [2#u8]))
        let s9 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s7, s8]))
        let a ← Asm.oracleDigest.digest H s9
        ok (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error)
          (.Ok block, ⟨a, U8.wrapping_add s.next_row 1#u8⟩) H)) := by
      intro H
      simp only [Aeneas.Std.lift, bind_tc_eq_local, bind_ok, parts, liftSemPair, liftSem]
    refine oracleTracked_congr hdig_eq ?_
    have hdig := oracleTracked_digest parts
      (fun H L res =>
        L = [(Asm.digestAddress parts, H (Asm.digestAddress parts))] ∧
        res = ok (Asm.sourceState (H (Asm.digestAddress parts))))
      (fun _ => ⟨rfl, rfl⟩)
    let InvBody (absorbed : Array U8 32#usize) (H : Hash) (L : List (Bytes × State))
        (res : Result (core.result.Result (Array U8 32#usize) r1_wire.Error × SemData)) : Prop :=
      (∀ S, freshNonDeadPairs S L = 0) ∧
      ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
        row.val < 27 → SemStateMatch pub' tc s →
        framed.val.map Asm.sourceByte =
          (let sp := semanticPayloadOf pub'.roots.2.1 pub'.records row.val; framed4 sp.1 sp.2) →
        AgreesWithTranscriptLog x pub' tc H S →
        toState absorbed = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 (1 + 3 * row.val) →
        freshNonDeadPairs S L = 0 ∧
          ∀ blk s', res = ok (.Ok blk, s') → SemStateMatch pub' tc s' ∧ s'.next_row.val = row.val + 1
    have hbody : ∀ absorbed : Array U8 32#usize,
        OracleTracked (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
          (fun H => do
            let s4 ← Aeneas.Std.lift (Array.to_slice absorbed)
            let s5 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [1#u8]))
            let s6 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s4, s5]))
            let block ← Asm.oracleDigest.digest H s6
            let s7 ← Aeneas.Std.lift (Array.to_slice absorbed)
            let s8 ← Aeneas.Std.lift (Array.to_slice (Array.make 1#usize [2#u8]))
            let s9 ← Aeneas.Std.lift (Array.to_slice (Array.make 2#usize [s7, s8]))
            let a ← Asm.oracleDigest.digest H s9
            ok (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error)
              (.Ok block, ⟨a, U8.wrapping_add s.next_row 1#u8⟩) H))
          2 (InvBody absorbed) := by
      intro absorbed
      refine oracleTracked_bind_squeeze_dead (B := 2) absorbed _ (by decide)
        (fun H q a L r hd h => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd (h.1 S),
          fun x pub' tc S hr hsm hfr hag habs =>
            ⟨freshNonDeadPairs_cons_dead_zero S q a L hd (h.2 x pub' tc S hr hsm hfr hag habs).1,
             (h.2 x pub' tc S hr hsm hfr hag habs).2⟩⟩)
        (fun blk =>
          oracleTracked_bind_advance_dead (B := 1) absorbed _ (by decide)
            (fun H q a L r hd h hblk => ⟨fun S => freshNonDeadPairs_cons_dead_zero S q a L hd ((h hblk).1 S),
              fun x pub' tc S hr hsm hfr hag habs =>
                ⟨freshNonDeadPairs_cons_dead_zero S q a L hd ((h hblk).2 x pub' tc S hr hsm hfr hag habs).1,
                 ((h hblk).2 x pub' tc S hr hsm hfr hag habs).2⟩⟩)
            (fun a =>
              oracleTracked_ok_lift (liftSemPair (core.result.Result (Array U8 32#usize) r1_wire.Error))
                (.Ok blk, ⟨a, U8.wrapping_add s.next_row 1#u8⟩) _
                (fun H ha _ => ⟨fun S => by simp [freshNonDeadPairs],
                  fun x pub' tc S hr27 hsm hfr hag habs => by
                    refine ⟨by simp [freshNonDeadPairs], fun blk' s' hres => ?_⟩
                    have hres' : (core.result.Result.Ok blk, (⟨a, U8.wrapping_add s.next_row 1#u8⟩ : SemData)) = (.Ok blk', s') :=
                      Result.ok_injective hres
                    have hs'_eq : (⟨a, U8.wrapping_add s.next_row 1#u8⟩ : SemData) = s' := congrArg Prod.snd hres'
                    subst hs'_eq
                    let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                    have hmem_adv : (qAdvanceInput (g.answer10 (1 + 3 * row.val)), g.answer10 (3 + 3 * row.val)) ∈
                        (semanticRow10 g row.val).reads x := by
                      simp [Row4.reads, semanticRow10, qAdvanceInput, AspisRR.Repaired.frameAddress,
                        AspisRR.Fixed.advanceInput]
                    obtain ⟨_, hHadv⟩ := hag _ (mem_transcriptLogX_sem x pub' tc row.val hr27 _ hmem_adv)
                    have hnr : (U8.wrapping_add s.next_row 1#u8).val = row.val + 1 := by
                      rw [← hrow_eq]
                      have hr27' : row.bv.toNat < 27 := hr27
                      change (row.bv.toNat + (1#u8).bv.toNat) % 2 ^ 8 = row.bv.toNat + 1
                      have h1 : (1#u8).bv.toNat = 1 := rfl
                      rw [h1]
                      exact Nat.mod_eq_of_lt (by omega)
                    refine ⟨⟨by rw [hnr]; omega, ?_⟩, hnr⟩
                    rw [hnr, ha, habs, hHadv, toState_sourceState]
                    exact congrArg g.answer10 (by omega)⟩)))
    refine oracleTracked_mono (oracleTracked_bind hdig (Inv2 := InvBody) hbody
      (fun _ _ _ h1 hne => False.elim (hne _ h1.2))
      (fun H L1 absorbed L2 res h1 h2 => by
        rcases h1 with ⟨rfl, hok1⟩; cases Result.ok_injective hok1
        refine ⟨fun S => (freshNonDeadPairs_append_le S _ L2).trans
          (by have := freshNonDeadPairs_singleton_le_one S (Asm.digestAddress parts) (H (Asm.digestAddress parts));
              have := h2.1 S; omega), ?_⟩
        intro x pub' tc S hr27 hsm hfr hag
        let g : GamePublication := ⟨pub', transcriptAnswersX tc⟩
        have hst_eq : toState s.state = g.answer10 (3 * row.val) := by
          rw [hrow_eq]; exact hsm.2
        have haddr : Asm.digestAddress parts =
            AspisRR.Repaired.frameAddress x (.semantic (g.answer10 (3 * row.val)) row.val
              (semanticPayload10 g row.val).1 (semanticPayload10 g row.val).2) := by
          rw [semanticPayload10_eq_semanticPayloadOf pub' tc row.val]
          exact semantic_absorb_addr_eq x s.state row framed (g.answer10 (3 * row.val)) hst_eq
            row.val rfl hr27 (semanticPayloadOf pub'.roots.2.1 pub'.records row.val) hfr
        have hmem_abs : (AspisRR.Repaired.frameAddress x (.semantic (g.answer10 (3 * row.val)) row.val
            (semanticPayload10 g row.val).1 (semanticPayload10 g row.val).2), g.answer10 (1 + 3 * row.val)) ∈
            (semanticRow10 g row.val).reads x := by
          simp [Row4.reads, semanticRow10]
        obtain ⟨hSabs, hHabs⟩ := hag _ (mem_transcriptLogX_sem x pub' tc row.val hr27 _ hmem_abs)
        have habs_st : toState (Asm.sourceState (H (Asm.digestAddress parts))) = g.answer10 (1 + 3 * row.val) := by
          rw [haddr, hHabs, toState_sourceState]
        obtain ⟨hf2, hpost⟩ := h2.2 x pub' tc S hr27 hsm hfr hag habs_st
        have hf1 : freshNonDeadPairs S [(Asm.digestAddress parts, H (Asm.digestAddress parts))] = 0 := by
          rw [haddr]; exact freshNonDeadPairs_singleton_of_mem S _ _ hSabs
        exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S _ L2).trans (by omega)), hpost⟩))
      (by decide) (fun _ _ _ h => h)

/-- Helper invariant for `sem_semantic_validated_tracked` and `sem_circle_validated_tracked`. -/
private def SemRecInv (pref : r1_wire.Prefix) (s : SemData) (rec : r1_wire.ValidatedRecord)
    (r : Nat) (hr : r < 27) {α : Type}
    (H : Hash) (L : List (Bytes × State)) (res : Result (core.result.Result α r1_wire.Error × SemData)) : Prop :=
  (∀ S, freshNonDeadPairs S L ≤ 1) ∧
  ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
    PrefixMatchesPub pub' pref →
    r1_wire.Prefix.validated_record pref (u8Of r hr) = ok (.Ok rec) →
    SemStateMatch pub' tc s →
    AgreesWithTranscriptLog x pub' tc H S →
    freshNonDeadPairs S L = 0 ∧
      ∀ v s', res = ok (.Ok v, s') → SemStateMatch pub' tc s' ∧ s'.next_row.val = r + 1

private theorem sem_semantic_validated_tracked (pref : r1_wire.Prefix) (s : SemData)
    (rec : r1_wire.ValidatedRecord) (r : Nat) (hr : r < 27) :
    OracleTracked (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.semantic_validated Asm.oracleDigest (liftSem s H) rec) 3
      (SemRecInv pref s rec r hr) := by
  unfold r1_wire.SemanticTranscript.semantic_validated
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun row hrow => ?_
  refine oracleTracked_ite (fun _ => ?_) (fun _ => ?_)
  · refine oracleTracked_mono
      (oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
        (.Err r1_wire.Error.InvalidRow, s)
        (fun _ L res => L = [] ∧ res = ok (.Err r1_wire.Error.InvalidRow, s))
        (fun _ => ⟨rfl, rfl⟩))
      (by decide) (fun _ _ _ h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ _ h => by cases Result.ok_injective h⟩⟩)
  · refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun framed hfr => ?_
    refine oracleTracked_mono (oracleTracked_bind (B2 := 0) (sem_sample_block_tracked s row framed)
      (Inv2 := fun p _ L r2 => (∀ S, freshNonDeadPairs S L = 0) ∧
        ∀ v s', r2 = ok (.Ok v, s') → ∃ b, p.1 = .Ok b ∧ s' = p.2)
      (fun p => by
        rcases p with ⟨rb, s1⟩; dsimp only [liftSemPair]
        refine oracleTracked_bind_const (B := 0)
          (lift2 := liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
          (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ h => False.elim (hne _ h)⟩) fun cf hcf => ?_
        cases cf with
        | Continue blk =>
          refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ h => False.elim (hne _ h)⟩) fun q _ =>
          oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
            (.Ok q, s1) _ (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ s' h => by
              cases Result.ok_injective h
              cases rb with
              | Ok b => exact ⟨b, rfl, rfl⟩
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf⟩)
        | Break residual =>
          refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ h => False.elim (hne _ h)⟩) fun r1 hr1 =>
          oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.field.QM31 r1_wire.Error))
            (r1, s1) _ (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ h => by
              cases Result.ok_injective h
              obtain ⟨e, he⟩ := from_residual_never (α := aspis_core.field.QM31) residual
              rw [he] at hr1; cases Result.ok_injective hr1⟩))
      (fun _ L1 _ h1 _ _ hne2 => ⟨h1.1, fun x pub' tc S hpm hvr hsm hag => by
        obtain ⟨hrow_eq, fr0, hfr0, hmap0⟩ := hpm.2 r hr rec hvr
        rw [hrow_eq] at hrow; cases Result.ok_injective hrow
        rw [hfr0] at hfr; cases Result.ok_injective hfr
        exact ⟨(h1.2 x pub' tc S (by simpa using hr) hsm (by simpa using hmap0) hag).1,
          fun _ _ h => False.elim (hne2 _ h)⟩⟩)
      (fun H L1 p L2 r2 h1 h2 => by
        refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
          fun x pub' tc S hpm hvr hsm hag => ?_⟩
        obtain ⟨hrow_eq, fr0, hfr0, hmap0⟩ := hpm.2 r hr rec hvr
        rw [hrow_eq] at hrow; cases Result.ok_injective hrow
        rw [hfr0] at hfr; cases Result.ok_injective hfr
        obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S (by simpa using hr) hsm (by simpa using hmap0) hag
        refine ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by have := h2.1 S; omega)),
          fun v s' hres => ?_⟩
        obtain ⟨b, hrb, hs'⟩ := h2.2 v s' hres
        subst hs'
        have h1' := hpost1 b p.2 (congrArg ok (Prod.ext hrb rfl))
        simpa using h1'))
      (by decide) (fun _ _ _ h => h)

private theorem sem_circle_validated_tracked (pref : r1_wire.Prefix) (s : SemData)
    (rec : r1_wire.ValidatedRecord) (r : Nat) (hr : r < 27) :
    OracleTracked (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
      (fun H => r1_wire.SemanticTranscript.circle_validated Asm.oracleDigest (liftSem s H) rec) 3
      (SemRecInv pref s rec r hr) := by
  unfold r1_wire.SemanticTranscript.circle_validated
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun row hrow => ?_
  by_cases h25 : row = 25#u8
  · subst h25
    refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun framed hfr => ?_
    refine oracleTracked_mono (oracleTracked_bind (B2 := 0) (sem_sample_block_tracked s 25#u8 framed)
      (Inv2 := fun (p : core.result.Result (Array U8 32#usize) r1_wire.Error × SemData) _ L r2 =>
        (∀ S, freshNonDeadPairs S L = 0) ∧
        ∀ v s', r2 = ok (.Ok v, s') → ∃ b, p.1 = .Ok b ∧ s' = p.2)
      (fun p => by
        rcases p with ⟨rb, s1⟩; dsimp only [liftSemPair]
        refine oracleTracked_bind_const (B := 0)
          (lift2 := liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
          (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ h => False.elim (hne _ h)⟩) fun cf hcf => ?_
        cases cf with
        | Continue blk =>
          refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ h => False.elim (hne _ h)⟩) fun scp _ =>
          oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
            (.Ok scp, s1) _ (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ s' h => by
              have hi := Result.ok_injective h; cases hi
              cases rb with
              | Ok b => exact ⟨b, rfl, rfl⟩
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf⟩)
        | Break residual =>
          refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ h => False.elim (hne _ h)⟩) fun r2 hr2 =>
          oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
            (r2, s1) _ (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ h => by
              have hi := Result.ok_injective h; cases hi
              obtain ⟨e, he⟩ := from_residual_never (α := aspis_core.circle.SecureCirclePoint) residual
              rw [he] at hr2; cases Result.ok_injective hr2⟩))
      (fun _ L1 _ h1 _ _ hne2 => ⟨h1.1, fun x pub' tc S hpm hvr hsm hag => by
        obtain ⟨hrow_eq, fr0, hfr0, hmap0⟩ := hpm.2 r hr rec hvr
        rw [hrow_eq] at hrow
        have hrc : (25#u8 : U8) = u8Of r hr := (Result.ok_injective hrow).symm
        have hr25 : r = 25 := by have := congrArg UScalar.val hrc; simpa using this.symm
        subst hr25
        rw [hfr0] at hfr; cases Result.ok_injective hfr
        exact ⟨(h1.2 x pub' tc S (by decide) hsm hmap0 hag).1,
          fun _ _ h => False.elim (hne2 _ h)⟩⟩)
      (fun H L1 p L2 r2 h1 h2 => by
        refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
          fun x pub' tc S hpm hvr hsm hag => ?_⟩
        obtain ⟨hrow_eq, fr0, hfr0, hmap0⟩ := hpm.2 r hr rec hvr
        rw [hrow_eq] at hrow
        have hrc : (25#u8 : U8) = u8Of r hr := (Result.ok_injective hrow).symm
        have hr25 : r = 25 := by have := congrArg UScalar.val hrc; simpa using this.symm
        subst hr25
        rw [hfr0] at hfr; cases Result.ok_injective hfr
        obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S (by decide) hsm hmap0 hag
        refine ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by have := h2.1 S; omega)),
          fun v s' hres => ?_⟩
        obtain ⟨b, hrb, hs'⟩ := h2.2 v s' hres
        subst hs'
        have h1' := hpost1 b p.2 (congrArg ok (Prod.ext hrb rfl))
        simpa using h1'))
      (by decide) (fun _ _ _ h => h)
  · by_cases h26 : row = 26#u8
    · subst h26
      refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun framed hfr => ?_
      refine oracleTracked_mono (oracleTracked_bind (B2 := 0) (sem_sample_block_tracked s 26#u8 framed)
        (Inv2 := fun (p : core.result.Result (Array U8 32#usize) r1_wire.Error × SemData) _ L r2 =>
          (∀ S, freshNonDeadPairs S L = 0) ∧
          ∀ v s', r2 = ok (.Ok v, s') → ∃ b, p.1 = .Ok b ∧ s' = p.2)
        (fun p => by
          rcases p with ⟨rb, s1⟩; dsimp only [liftSemPair]
          refine oracleTracked_bind_const (B := 0)
            (lift2 := liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
            (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
              fun _ _ h => False.elim (hne _ h)⟩) fun cf hcf => ?_
          cases cf with
          | Continue blk =>
            refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
              fun _ _ h => False.elim (hne _ h)⟩) fun scp _ =>
            oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
              (.Ok scp, s1) _ (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ s' h => by
                have hi := Result.ok_injective h; cases hi
                cases rb with
                | Ok b => exact ⟨b, rfl, rfl⟩
                | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf⟩)
          | Break residual =>
            refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
              fun _ _ h => False.elim (hne _ h)⟩) fun r2 hr2 =>
            oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
              (r2, s1) _ (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ h => by
                have hi := Result.ok_injective h; cases hi
                obtain ⟨e, he⟩ := from_residual_never (α := aspis_core.circle.SecureCirclePoint) residual
                rw [he] at hr2; cases Result.ok_injective hr2⟩))
        (fun _ L1 _ h1 _ _ hne2 => ⟨h1.1, fun x pub' tc S hpm hvr hsm hag => by
          obtain ⟨hrow_eq, fr0, hfr0, hmap0⟩ := hpm.2 r hr rec hvr
          rw [hrow_eq] at hrow
          have hrc : (26#u8 : U8) = u8Of r hr := (Result.ok_injective hrow).symm
          have hr26 : r = 26 := by have := congrArg UScalar.val hrc; simpa using this.symm
          subst hr26
          rw [hfr0] at hfr; cases Result.ok_injective hfr
          exact ⟨(h1.2 x pub' tc S (by decide) hsm hmap0 hag).1,
            fun _ _ h => False.elim (hne2 _ h)⟩⟩)
        (fun H L1 p L2 r2 h1 h2 => by
          refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans (by have := h1.1 S; have := h2.1 S; omega),
            fun x pub' tc S hpm hvr hsm hag => ?_⟩
          obtain ⟨hrow_eq, fr0, hfr0, hmap0⟩ := hpm.2 r hr rec hvr
          rw [hrow_eq] at hrow
          have hrc : (26#u8 : U8) = u8Of r hr := (Result.ok_injective hrow).symm
          have hr26 : r = 26 := by have := congrArg UScalar.val hrc; simpa using this.symm
          subst hr26
          rw [hfr0] at hfr; cases Result.ok_injective hfr
          obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S (by decide) hsm hmap0 hag
          refine ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by have := h2.1 S; omega)),
            fun v s' hres => ?_⟩
          obtain ⟨b, hrb, hs'⟩ := h2.2 v s' hres
          subst hs'
          have h1' := hpost1 b p.2 (congrArg ok (Prod.ext hrb rfl))
          simpa using h1'))
        (by decide) (fun _ _ _ h => h)
    · split
      · exact False.elim (h25 rfl)
      · exact False.elim (h26 rfl)
      · refine oracleTracked_mono
          (oracleTracked_ok_lift (liftSemPair (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error))
            (.Err r1_wire.Error.InvalidRow, s)
            (fun _ L res => L = [] ∧ res = ok (.Err r1_wire.Error.InvalidRow, s))
            (fun _ => ⟨rfl, rfl⟩))
          (by decide) (fun _ _ _ h => by
            rcases h with ⟨rfl, rfl⟩
            exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ _ =>
              ⟨by simp [freshNonDeadPairs], fun _ _ h => by cases Result.ok_injective h⟩⟩)

/-- Tracked `r1_wire.begin` (rows 0..14, 45 queries, ≤ 15 non-dead, 0 fresh under transcript match). -/
theorem r1_wire_begin_tracked (pref : r1_wire.Prefix) (s : SemData) :
    OracleTracked (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
      (fun H => r1_wire.begin Asm.oracleDigest pref (liftSem s H)) 45
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 15) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          PrefixMatchesPub pub' pref →
          SemStateMatch pub' tc s →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ ch s', res = ok (.Ok ch, s') → SemStateMatch pub' tc s') := by
  -- Helper: bind one validated_record + semantic_validated step (rows 0..14)
  have step : ∀ {B c : Nat} (r_u8 : U8) (hr : r_u8.val < 27) (s0 : SemData)
      (k : aspis_core.field.QM31 → r1_wire.SemanticTranscript Hash →
        Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error ×
          r1_wire.SemanticTranscript Hash)),
      (∀ q s1, OracleTracked
        (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
        (fun H => k q (liftSem s1 H)) B
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s1 →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧ ∀ ch s', res = ok (.Ok ch, s') → SemStateMatch pub' tc s')) →
      OracleTracked
        (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
        (fun H => do
          let rv ← r1_wire.Prefix.validated_record pref r_u8
          let cf ← core.result.Result.Insts.CoreOpsTry.branch rv
          match cf with
          | .Continue vr =>
            let (r1, st1) ← r1_wire.SemanticTranscript.semantic_validated Asm.oracleDigest (liftSem s0 H) vr
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val => k val st1
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame r1_wire.Error) residual
              ok (r2, st1)
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame r1_wire.Error) residual
            ok (r2, liftSem s0 H)) (3 + B)
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ 1 + c) ∧
          ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s0 →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧ ∀ ch s', res = ok (.Ok ch, s') → SemStateMatch pub' tc s') := by
    intro B c r_u8 hr s0 k hk
    have hu8 : r_u8 = u8Of r_u8.val hr := by
      apply UScalar.eq_of_val_eq; rfl
    refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun rv hrv =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun cf hcf => ?_
    cases cf with
    | Break residual =>
      obtain ⟨e, he⟩ := from_residual_never (α := aspis_core.state_only_prefix.r0.Challenges) residual
      refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun r2 hr2 => ?_
      rw [he] at hr2; cases Result.ok_injective hr2
      refine oracleTracked_mono (oracleTracked_ok_lift
        (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
        (.Err e, s0) (fun _ L res => L = [] ∧ res = ok (.Err e, s0)) (fun _ => ⟨rfl, rfl⟩))
        (Nat.zero_le _) (fun _ _ _ h => by
          rcases h with ⟨rfl, rfl⟩
          exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
            ⟨by simp [freshNonDeadPairs], fun _ _ h => by cases Result.ok_injective h⟩⟩)
    | Continue vr =>
      have hvr_ok : r1_wire.Prefix.validated_record pref (u8Of r_u8.val hr) = ok (.Ok vr) := by
        rw [← hu8]
        cases rv with
        | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf; exact hrv
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf
      refine oracleTracked_bind (sem_semantic_validated_tracked pref s0 vr r_u8.val hr)
        (Inv2 := fun p H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ (x : AspisRR.Public) (pub' : Publication) (tc : Reader40) (S : Finset Bytes),
            PrefixMatchesPub pub' pref →
            (∀ val, p.1 = .Ok val → SemStateMatch pub' tc p.2) →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧
              ∀ ch s', res = ok (.Ok ch, s') → SemStateMatch pub' tc s')
        (fun p => by
          rcases p with ⟨r1, s1⟩; dsimp only [liftSemPair]
          refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun cf1 hcf1 => ?_
          cases cf1 with
          | Break residual =>
            obtain ⟨e, he⟩ := from_residual_never (α := aspis_core.state_only_prefix.r0.Challenges) residual
            refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
              fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun r2 hr2 => ?_
            rw [he] at hr2; cases Result.ok_injective hr2
            refine oracleTracked_mono (oracleTracked_ok_lift
              (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
              (.Err e, s1) (fun _ L res => L = [] ∧ res = ok (.Err e, s1)) (fun _ => ⟨rfl, rfl⟩))
              (Nat.zero_le _) (fun _ _ _ h => by
                rcases h with ⟨rfl, rfl⟩
                exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                  ⟨by simp [freshNonDeadPairs], fun _ _ h => by cases Result.ok_injective h⟩⟩)
          | Continue val =>
            have hr1_ok : r1 = .Ok val := by
              cases r1 with
              | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; cases Result.ok_injective hcf1; rfl
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; cases Result.ok_injective hcf1
            refine oracleTracked_mono (hk val s1) (le_refl _) (fun H L res h =>
              ⟨h.1, fun x pub' tc S hpm hsm hag => h.2 x pub' tc S hpm (hsm val hr1_ok) hag⟩))
        (fun _ L1 _ h1 _ _ hne2 => ⟨fun S => (h1.1 S).trans (Nat.le_add_right 1 c),
          fun x pub' tc S hpm hsm hag =>
            ⟨(h1.2 x pub' tc S hpm hvr_ok hsm hag).1, fun _ _ h => False.elim (hne2 _ h)⟩⟩)
        (fun H L1 p L2 r2 h1 h2 => by
          refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
            (Nat.add_le_add (h1.1 S) (h2.1 S)),
            fun x pub' tc S hpm hsm hag => ?_⟩
          obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm hvr_ok hsm hag
          have hsm1 : ∀ val, p.1 = .Ok val → SemStateMatch pub' tc p.2 := fun val hval =>
            (hpost1 val p.2 (congrArg ok (Prod.ext hval rfl))).1
          obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
          exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩)
  have bindUpd : ∀ {B c : Nat} {α : Type} (r : Result α) (s0 : SemData)
      (k : α → Hash → Result (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error ×
        r1_wire.SemanticTranscript Hash)),
      (∀ a, OracleTracked
        (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
        (fun H => k a H) B
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s0 →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧ ∀ ch s', res = ok (.Ok ch, s') → SemStateMatch pub' tc s')) →
      OracleTracked
        (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
        (fun H => r >>= fun a => k a H) B
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s0 →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧ ∀ ch s', res = ok (.Ok ch, s') → SemStateMatch pub' tc s') := by
    intro B c α r s0 k hk
    exact oracleTracked_bind_const (B := B) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ h => False.elim (hne _ h)⟩⟩) fun a _ => hk a
  unfold r1_wire.begin
  refine step (B := 42) (c := 14) 0#u8 (by decide) s _ fun _ s1 => ?_
  refine step (B := 39) (c := 13) 1#u8 (by decide) s1 _ fun _ s2 => ?_
  refine step (B := 36) (c := 12) 2#u8 (by decide) s2 _ fun _ s3 => ?_
  refine step (B := 33) (c := 11) 3#u8 (by decide) s3 _ fun _ s4 => bindUpd _ s4 _ fun _ => ?_
  refine step (B := 30) (c := 10) 4#u8 (by decide) s4 _ fun _ s5 => bindUpd _ s5 _ fun _ => ?_
  refine step (B := 27) (c := 9) 5#u8 (by decide) s5 _ fun _ s6 => bindUpd _ s6 _ fun _ => ?_
  refine step (B := 24) (c := 8) 6#u8 (by decide) s6 _ fun _ s7 => bindUpd _ s7 _ fun _ => ?_
  refine step (B := 21) (c := 7) 7#u8 (by decide) s7 _ fun _ s8 => bindUpd _ s8 _ fun _ => ?_
  refine step (B := 18) (c := 6) 8#u8 (by decide) s8 _ fun _ s9 => bindUpd _ s9 _ fun _ => ?_
  refine step (B := 15) (c := 5) 9#u8 (by decide) s9 _ fun _ s10 => bindUpd _ s10 _ fun _ => ?_
  refine step (B := 12) (c := 4) 10#u8 (by decide) s10 _ fun _ s11 => bindUpd _ s11 _ fun _ => ?_
  refine step (B := 9) (c := 3) 11#u8 (by decide) s11 _ fun _ s12 => bindUpd _ s12 _ fun _ => ?_
  refine step (B := 6) (c := 2) 12#u8 (by decide) s12 _ fun _ s13 => bindUpd _ s13 _ fun _ => ?_
  refine step (B := 3) (c := 1) 13#u8 (by decide) s13 _ fun _ s14 => ?_
  refine step (B := 0) (c := 0) 14#u8 (by decide) s14 _ fun _ s15 => ?_
  exact oracleTracked_ok_lift
    (liftSemPair (core.result.Result aspis_core.state_only_prefix.r0.Challenges r1_wire.Error))
    (.Ok _, s15) _
    (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ hsm _ =>
      ⟨by simp [freshNonDeadPairs], fun _ s' h => by cases Result.ok_injective h; exact hsm⟩⟩)

/-- Tracked `r1_semantic.semantic_round` (1 row in 15..24, 3 queries). -/
theorem r1_semantic_round_tracked (pref : r1_wire.Prefix) (s : SemData)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : Usize) (hround : round.val < 10)
    (round_checks : Array (Array aspis_core.field.QM31 3#usize) 10#usize) :
    OracleTracked liftRoundsRes
      (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s H) alpha running round round_checks) 3
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 1) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          PrefixMatchesPub pub' pref →
          SemStateMatch pub' tc s →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s') := by
  unfold r1_semantic.semantic_round
  have hrow_eq : U8.wrapping_add 15#u8 (UScalar.cast .U8 round) =
      u8Of (15 + round.val) (by omega) := by
    apply UScalar.eq_of_val_eq
    have hround' : round.bv.toNat < 10 := hround
    simp only [U8.wrapping_add, UScalar.wrapping_add, UScalar.cast, u8Of, UScalar.ofNatCore_val_eq,
      UScalar.val, UScalarTy.numBits, BitVec.toNat_add, BitVec.toNat_setWidth]
    have h15 : (15#u8).bv.toNat = 15 := rfl
    rw [h15, Nat.mod_eq_of_lt (by omega : round.bv.toNat < 2 ^ 8)]
    exact Nat.mod_eq_of_lt (by omega)
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun i hi =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun row hrow =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun r hr =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun cf hcf => ?_
  have hi_eq : i = UScalar.cast .U8 round := by simp [Aeneas.Std.lift] at hi; exact hi.symm
  have hrow_eq' : row = u8Of (15 + round.val) (by omega) := by
    simp [Aeneas.Std.lift] at hrow; rw [← hrow, hi_eq, hrow_eq]
  cases cf with
  | Break residual =>
    obtain ⟨e, he⟩ := from_residual_never
      (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
        r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
      residual
    refine oracleTracked_congr (fun _ => he) ?_
    refine oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err e)
      (fun _ L res => L = [] ∧ res = ok (.Err e)) (fun _ => ⟨rfl, rfl⟩))
      (Nat.zero_le _) (fun _ _ _ h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
  | Continue vr =>
    refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun r1 _ =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun cf1 _ => ?_
    cases cf1 with
    | Break residual =>
      obtain ⟨e, he⟩ := from_residual_never
        (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
          r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
        residual
      refine oracleTracked_congr (fun _ => he) ?_
      refine oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err e)
        (fun _ L res => L = [] ∧ res = ok (.Err e)) (fun _ => ⟨rfl, rfl⟩))
        (Nat.zero_le _) (fun _ _ _ h => by
          rcases h with ⟨rfl, rfl⟩
          exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
            ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
    | Continue val =>
      refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun _ _ =>
      oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun b _ => ?_
      refine oracleTracked_ite (fun _ => ?_) (fun _ => ?_)
      · refine oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err (r1_wire.Error.Boundary round))
          (fun _ L res => L = [] ∧ res = ok (.Err (r1_wire.Error.Boundary round))) (fun _ => ⟨rfl, rfl⟩))
          (Nat.zero_le _) (fun _ _ _ h => by
            rcases h with ⟨rfl, rfl⟩
            exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
              ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
      · refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun cf2 hcf2 => ?_
        cases cf2 with
        | Break residual =>
          obtain ⟨e, he⟩ := from_residual_never
            (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
              r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
            residual
          refine oracleTracked_congr (fun _ => he) ?_
          refine oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err e)
            (fun _ L res => L = [] ∧ res = ok (.Err e)) (fun _ => ⟨rfl, rfl⟩))
            (Nat.zero_le _) (fun _ _ _ h => by
              rcases h with ⟨rfl, rfl⟩
              exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
        | Continue vr1 =>
          have hvr1_ok : r1_wire.Prefix.validated_record pref (u8Of (15 + round.val) (by omega)) = ok (.Ok vr1) := by
            rw [← hrow_eq']
            cases r with
            | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; cases Result.ok_injective hcf2; exact hr
            | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; cases Result.ok_injective hcf2
          refine oracleTracked_mono (oracleTracked_bind (B2 := 0)
            (sem_semantic_validated_tracked pref s vr1 (15 + round.val) (by omega))
            (Inv2 := fun p H L res =>
              (∀ S, freshNonDeadPairs S L = 0) ∧
              ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
                PrefixMatchesPub pub' pref →
                (∀ ch, p.1 = .Ok ch → SemStateMatch pub' tc p.2) →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧
                  ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s')
            (fun p => by
              rcases p with ⟨r2, s1⟩; dsimp only [liftSemPair]
              refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun cf3 hcf3 => ?_
              cases cf3 with
              | Break residual =>
                obtain ⟨e, he⟩ := from_residual_never
                  (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
                    r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
                  residual
                refine oracleTracked_congr (fun _ => he) ?_
                refine oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err e)
                  (fun _ L res => L = [] ∧ res = ok (.Err e)) (fun _ => ⟨rfl, rfl⟩))
                  (Nat.zero_le _) (fun _ _ _ h => by
                    rcases h with ⟨rfl, rfl⟩
                    exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                      ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
              | Continue ch =>
                have hr2_ok : r2 = .Ok ch := by
                  cases r2 with
                  | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; cases Result.ok_injective hcf3; rfl
                  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; cases Result.ok_injective hcf3
                refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                  fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun alpha1 _ =>
                oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                  fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun val_out _ =>
                oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                  fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun rc1 _ =>
                oracleTracked_ok_lift liftRoundsRes (.Ok (val_out, alpha1, s1, rc1)) _
                  (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ hsm _ =>
                    ⟨by simp [freshNonDeadPairs], fun _ _ s' _ h => by cases Result.ok_injective h; exact hsm ch hr2_ok⟩⟩))
            (fun _ L1 _ h1 _ _ hne2 => ⟨h1.1, fun x pub' tc S hpm hsm hag =>
              ⟨(h1.2 x pub' tc S hpm hvr1_ok hsm hag).1, fun _ _ _ _ h => False.elim (hne2 _ h)⟩⟩)
            (fun H L1 p L2 r2 h1 h2 => by
              refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                (by have := h1.1 S; have := h2.1 S; omega),
                fun x pub' tc S hpm hsm hag => ?_⟩
              obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm hvr1_ok hsm hag
              have hsm1 : ∀ ch, p.1 = .Ok ch → SemStateMatch pub' tc p.2 := fun ch hch =>
                (hpost1 ch p.2 (congrArg ok (Prod.ext hch rfl))).1
              obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
              exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
            (by decide) (fun _ _ _ h => h)

/-- Tracked `r1_semantic.semantic_rounds` (rows 15..24, 30 queries). -/
theorem r1_semantic_rounds_tracked (pref : r1_wire.Prefix) (s : SemData) :
    OracleTracked liftRoundsRes
      (fun H => r1_semantic.semantic_rounds Asm.oracleDigest pref (liftSem s H)) 30
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 10) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          PrefixMatchesPub pub' pref →
          SemStateMatch pub' tc s →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s') := by
  unfold r1_semantic.semantic_rounds
  have errClose : ∀ {B c : Nat} (e : r1_wire.Error),
      OracleTracked liftRoundsRes
        (fun H => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (core.convert.FromSame r1_wire.Error) (core.result.Result.Err e)) B
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧ ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s') := by
    intro B c e
    obtain ⟨e', he'⟩ := from_residual_never
      (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
        r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
      (core.result.Result.Err e)
    refine oracleTracked_congr (fun _ => he') ?_
    exact oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err e')
      (fun _ L res => L = [] ∧ res = ok (.Err e')) (fun _ => ⟨rfl, rfl⟩))
      (Nat.zero_le _) (fun _ _ _ h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun r _ =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun cf _ => ?_
  cases cf with
  | Break residual =>
    cases residual with
    | Ok n => cases n
    | Err e => exact errClose e
  | Continue vr =>
    refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun r1 _ =>
    oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun cf1 _ => ?_
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok n => cases n
      | Err e => exact errClose e
    | Continue val =>
      refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
        fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => False.elim (hne _ h)⟩⟩) fun running _ => ?_
      dsimp +zeta +zetaHave only
      have handle : ∀ {B c : Nat} (s0 : SemData)
          (al : Array aspis_core.field.QM31 10#usize)
          (rn : aspis_core.field.QM31) (rnd : Usize) (hrnd : rnd.val < 10)
          (rc : Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (k : Hash → core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
                r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error →
              Result (core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
                r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error)),
          (∀ tup, OracleTracked liftRoundsRes (fun H => k H (liftRoundsRes tup H)) B
            (fun H L res =>
              (∀ S, freshNonDeadPairs S L ≤ c) ∧
              ∀ x pub' tc S, PrefixMatchesPub pub' pref →
                (∀ a1 a2 s1 a4, tup = .Ok (a1, a2, s1, a4) → SemStateMatch pub' tc s1) →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧ ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s')) →
          OracleTracked liftRoundsRes
            (fun H => r1_semantic.semantic_round Asm.oracleDigest pref (liftSem s0 H) al rn rnd rc >>= fun r => k H r)
            (3 + B)
            (fun H L res =>
              (∀ S, freshNonDeadPairs S L ≤ 1 + c) ∧
              ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s0 →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧ ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s') := by
        intro B c s0 al rn rnd hrnd rc k hk
        refine oracleTracked_bind (B2 := B) (r1_semantic_round_tracked pref s0 al rn rnd hrnd rc) hk
          (fun _ L1 _ h1 _ _ hne2 => ⟨fun S => (h1.1 S).trans (Nat.le_add_right 1 c),
            fun x pub' tc S hpm hsm hag =>
              ⟨(h1.2 x pub' tc S hpm hsm hag).1, fun _ _ _ _ h => False.elim (hne2 _ h)⟩⟩)
          (fun H L1 tup L2 r2 h1 h2 => by
            refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
              (Nat.add_le_add (h1.1 S) (h2.1 S)),
              fun x pub' tc S hpm hsm hag => ?_⟩
            obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm hsm hag
            have hsm1 : ∀ a1 a2 s1 a4, tup = .Ok (a1, a2, s1, a4) → SemStateMatch pub' tc s1 :=
              fun a1 a2 s1 a4 htup => hpost1 a1 a2 s1 a4 (by rw [htup])
            obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
            exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩)
      have errClose' : ∀ {B c : Nat} (e : r1_wire.Error)
          (P : AspisRR.Public → PVSim.Causal.Publication → Reader40 → Prop),
          OracleTracked liftRoundsRes
            (fun H => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
                r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
              (core.convert.FromSame r1_wire.Error) (core.result.Result.Err e)) B
            (fun H L res =>
              (∀ S, freshNonDeadPairs S L ≤ c) ∧
              ∀ x pub' tc S, PrefixMatchesPub pub' pref → P x pub' tc →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧ ∀ a1 a2 s' a4, res = ok (.Ok (a1, a2, s', a4)) → SemStateMatch pub' tc s') := by
        intro B c e P
        obtain ⟨e', he'⟩ := from_residual_never
          (α := aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize)
          (core.result.Result.Err e)
        refine oracleTracked_congr (fun _ => he') ?_
        exact oracleTracked_mono (oracleTracked_ok_lift liftRoundsRes (.Err e')
          (fun _ L res => L = [] ∧ res = ok (.Err e')) (fun _ => ⟨rfl, rfl⟩))
          (Nat.zero_le _) (fun _ _ _ h => by
            rcases h with ⟨rfl, rfl⟩
            exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
              ⟨by simp [freshNonDeadPairs], fun _ _ _ _ h => by cases Result.ok_injective h⟩⟩)
      have weaken : ∀ {B c : Nat}
          {f : Hash → Result (core.result.Result (aspis_core.field.QM31 × Array aspis_core.field.QM31 10#usize ×
            r1_wire.SemanticTranscript Hash × Array (Array aspis_core.field.QM31 3#usize) 10#usize) r1_wire.Error)}
          {a1 : aspis_core.field.QM31} {a2 : Array aspis_core.field.QM31 10#usize}
          {s1 : SemData} {a4 : Array (Array aspis_core.field.QM31 3#usize) 10#usize},
          OracleTracked liftRoundsRes f B
            (fun H L res =>
              (∀ S, freshNonDeadPairs S L ≤ c) ∧
              ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s1 →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧ ∀ b1 b2 s' b4, res = ok (.Ok (b1, b2, s', b4)) → SemStateMatch pub' tc s') →
          OracleTracked liftRoundsRes f B
            (fun H L res =>
              (∀ S, freshNonDeadPairs S L ≤ c) ∧
              ∀ x pub' tc S, PrefixMatchesPub pub' pref →
                (∀ b1 b2 s2 b4, (core.result.Result.Ok (a1, a2, s1, a4) : core.result.Result _ r1_wire.Error) =
                  .Ok (b1, b2, s2, b4) →
                  SemStateMatch pub' tc s2) →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧ ∀ b1 b2 s' b4, res = ok (.Ok (b1, b2, s', b4)) → SemStateMatch pub' tc s') := by
        intro B c f a1 a2 s1 a4 h
        exact oracleTracked_mono h (le_refl _) (fun H L res hr =>
          ⟨hr.1, fun x pub' tc S hpm hsm hag => hr.2 x pub' tc S hpm (hsm a1 a2 s1 a4 rfl) hag⟩)
      refine handle (B := 27) (c := 9) s _ running 0#usize (by decide) _ _ fun r => ?_
      rcases r with ⟨rn1, al1, s1, rc1⟩ | e
      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
        refine weaken (handle (B := 24) (c := 8) s1 al1 rn1 1#usize (by decide) rc1 _ fun r => ?_)
        rcases r with ⟨rn2, al2, s2, rc2⟩ | e
        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
          refine weaken (handle (B := 21) (c := 7) s2 al2 rn2 2#usize (by decide) rc2 _ fun r => ?_)
          rcases r with ⟨rn3, al3, s3, rc3⟩ | e
          · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
            refine weaken (handle (B := 18) (c := 6) s3 al3 rn3 3#usize (by decide) rc3 _ fun r => ?_)
            rcases r with ⟨rn4, al4, s4, rc4⟩ | e
            · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
              refine weaken (handle (B := 15) (c := 5) s4 al4 rn4 4#usize (by decide) rc4 _ fun r => ?_)
              rcases r with ⟨rn5, al5, s5, rc5⟩ | e
              · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
                refine weaken (handle (B := 12) (c := 4) s5 al5 rn5 5#usize (by decide) rc5 _ fun r => ?_)
                rcases r with ⟨rn6, al6, s6, rc6⟩ | e
                · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
                  refine weaken (handle (B := 9) (c := 3) s6 al6 rn6 6#usize (by decide) rc6 _ fun r => ?_)
                  rcases r with ⟨rn7, al7, s7, rc7⟩ | e
                  · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
                    refine weaken (handle (B := 6) (c := 2) s7 al7 rn7 7#usize (by decide) rc7 _ fun r => ?_)
                    rcases r with ⟨rn8, al8, s8, rc8⟩ | e
                    · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
                      refine weaken (handle (B := 3) (c := 1) s8 al8 rn8 8#usize (by decide) rc8 _ fun r => ?_)
                      rcases r with ⟨rn9, al9, s9, rc9⟩ | e
                      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
                        refine weaken (handle (B := 0) (c := 0) s9 al9 rn9 9#usize (by decide) rc9 _ fun r => ?_)
                        rcases r with ⟨rn10, al10, s10, rc10⟩ | e
                        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
                          exact weaken (oracleTracked_ok_lift liftRoundsRes (.Ok (rn10, al10, s10, rc10)) _
                            (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ hsm _ =>
                              ⟨by simp [freshNonDeadPairs], fun _ _ s' _ h => by cases Result.ok_injective h; exact hsm⟩⟩))
                        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
                      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
                    · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
                  · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
                · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
              · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
            · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
          · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
        · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _
      · simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]; exact errClose' e _

/-- Tracked `r1_semantic.verify_finish_unobserved` (rows 15..26, 36 queries). -/
theorem r1_semantic_verify_finish_tracked
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pref : r1_wire.Prefix) (s : SemData)
    (ch : aspis_core.state_only_prefix.r0.Challenges) :
    OracleTracked liftVerRes
      (fun H => r1_semantic.verify_finish_unobserved Asm.oracleDigest pub pref (liftSem s H) ch) 36
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 12) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          PrefixMatchesPub pub' pref →
          SemStateMatch pub' tc s →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ v, res = ok (.Ok v) →
              toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81) := by
  unfold r1_semantic.verify_finish_unobserved
  have errClose : ∀ {B c : Nat} (e : r1_wire.Error)
      (P : AspisRR.Public → PVSim.Causal.Publication → Reader40 → Prop),
      OracleTracked liftVerRes
        (fun H => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (r1_semantic.Verified Hash) (core.convert.FromSame r1_wire.Error) (.Err e)) B
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ x pub' tc S, PrefixMatchesPub pub' pref → P x pub' tc →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧
              ∀ v, res = ok (.Ok v) →
                toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81) := by
    intro B c e P
    obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
    refine oracleTracked_congr (fun _ => he') ?_
    exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err e')
      (fun _ L res => L = [] ∧ res = ok (.Err e')) (fun _ => ⟨rfl, rfl⟩))
      (Nat.zero_le _) (fun _ _ _ h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩)
  refine oracleTracked_mono (oracleTracked_bind (B2 := 6) (r1_semantic_rounds_tracked pref s)
    (Inv2 := fun r H L res =>
      (∀ S, freshNonDeadPairs S L ≤ 2) ∧
      ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
        PrefixMatchesPub pub' pref →
        (∀ a1 a2 s1 a4, r = .Ok (a1, a2, s1, a4) → SemStateMatch pub' tc s1) →
        AgreesWithTranscriptLog x pub' tc H S →
        freshNonDeadPairs S L = 0 ∧
          ∀ v, res = ok (.Ok v) →
            toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)
    (fun r => by
      cases r with
      | Err e =>
        simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
        exact errClose e _
      | Ok tup =>
        rcases tup with ⟨running, alpha, st1, round_checks⟩
        simp only [liftRoundsRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
        simp only [← bind_tc_eq_local]
        -- Pure steps up to row 25 (`validated_record pref 25#u8`) and row 26 (`validated_record pref 26#u8`):
        have finish26 : ∀ (s25 : SemData)
            (k26 : aspis_core.circle.SecureCirclePoint → r1_wire.SemanticTranscript Hash →
              Result (core.result.Result (r1_semantic.Verified Hash) r1_wire.Error)),
            (∀ z1 s26, OracleTracked liftVerRes (fun H => k26 z1 (liftSem s26 H)) 0
              (fun H L res =>
                (∀ S, freshNonDeadPairs S L ≤ 0) ∧
                ∀ x pub' tc S, PrefixMatchesPub pub' pref →
                  (SemStateMatch pub' tc s26 ∧ s26.next_row.val = 27) →
                  AgreesWithTranscriptLog x pub' tc H S →
                  freshNonDeadPairs S L = 0 ∧
                    ∀ v, res = ok (.Ok v) →
                      toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)) →
            OracleTracked liftVerRes
              (fun H => do
                let r ← r1_wire.Prefix.validated_record pref 26#u8
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | .Continue vr =>
                  let (r1, t2) ← r1_wire.SemanticTranscript.circle_validated Asm.oracleDigest (liftSem s25 H) vr
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf1 with
                  | .Continue z1 => k26 z1 t2
                  | .Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      (r1_semantic.Verified Hash) (core.convert.FromSame r1_wire.Error) residual
                | .Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (r1_semantic.Verified Hash) (core.convert.FromSame r1_wire.Error) residual) 3
              (fun H L res =>
                (∀ S, freshNonDeadPairs S L ≤ 1) ∧
                ∀ x pub' tc S, PrefixMatchesPub pub' pref → SemStateMatch pub' tc s25 →
                  AgreesWithTranscriptLog x pub' tc H S →
                  freshNonDeadPairs S L = 0 ∧
                    ∀ v, res = ok (.Ok v) →
                      toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81) := by
          intro s25 k26 hk26
          refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun r26 hr26 =>
          oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf26 hcf26 => ?_
          cases cf26 with
          | Break residual =>
            cases residual with
            | Ok n => cases n
            | Err e => exact errClose e _
          | Continue vr26 =>
            have hvr26_ok : r1_wire.Prefix.validated_record pref (u8Of 26 (by decide)) = ok (.Ok vr26) := by
              cases r26 with
              | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26; cases Result.ok_injective hcf26; exact hr26
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26; cases Result.ok_injective hcf26
            refine oracleTracked_mono (oracleTracked_bind (B2 := 0) (sem_circle_validated_tracked pref s25 vr26 26 (by decide))
              (Inv2 := fun p H L res =>
                (∀ S, freshNonDeadPairs S L ≤ 0) ∧
                ∀ x pub' tc S, PrefixMatchesPub pub' pref →
                  (∀ z1, p.1 = .Ok z1 → SemStateMatch pub' tc p.2 ∧ p.2.next_row.val = 27) →
                  AgreesWithTranscriptLog x pub' tc H S →
                  freshNonDeadPairs S L = 0 ∧
                    ∀ v, res = ok (.Ok v) →
                      toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)
              (fun p => by
                rcases p with ⟨rc26, s26⟩; dsimp only [liftSemPair]
                refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                  fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf26' hcf26' => ?_
                cases cf26' with
                | Break residual =>
                  cases residual with
                  | Ok n => cases n
                  | Err e => exact errClose e _
                | Continue z1 =>
                  have hrc_ok : rc26 = .Ok z1 := by
                    cases rc26 with
                    | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26'; cases Result.ok_injective hcf26'; rfl
                    | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26'; cases Result.ok_injective hcf26'
                  exact oracleTracked_mono (hk26 z1 s26) (le_refl _) (fun H L res h =>
                    ⟨h.1, fun x pub' tc S hpm hsm hag => h.2 x pub' tc S hpm (hsm z1 hrc_ok) hag⟩))
              (fun _ L1 _ h1 _ _ hne2 => ⟨h1.1, fun x pub' tc S hpm hsm hag =>
                ⟨(h1.2 x pub' tc S hpm hvr26_ok hsm hag).1, fun _ h => False.elim (hne2 _ h)⟩⟩)
              (fun H L1 p L2 r2 h1 h2 => by
                refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                  (by have := h1.1 S; have := h2.1 S; omega),
                  fun x pub' tc S hpm hsm hag => ?_⟩
                obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm hvr26_ok hsm hag
                have hsm1 : ∀ z1, p.1 = .Ok z1 → SemStateMatch pub' tc p.2 ∧ p.2.next_row.val = 27 :=
                  fun z1 hz1 => hpost1 z1 p.2 (congrArg ok (Prod.ext hz1 rfl))
                obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
                exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
              (by decide) (fun _ _ _ h => h)
        -- Use pure bind_const until row 25, then sem_circle_validated_tracked 25, then finish26!
        repeat (
          first
          | (refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
              fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun _ _ => ?_)
          | (refine oracleTracked_ite (fun _ => ?_) (fun _ => ?_))
          | (cases ‹core.ops.control_flow.ControlFlow _ _› with
             | Break residual =>
               cases residual with
               | Ok n => cases n
               | Err e => exact errClose e _
             | Continue _ => ?_)
          | (exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err _)
              (fun _ L res => L = [] ∧ res = ok (.Err _)) (fun _ => ⟨rfl, rfl⟩))
              (Nat.zero_le _) (fun _ _ _ h => by
                rcases h with ⟨rfl, rfl⟩
                exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                  ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩))
        )
        -- We are now at `r1_wire.SemanticTranscript.impl.state` + `branch r4` + `circle_validated` row 25 + row 26
        simp only [r1_wire.SemanticTranscript.impl.state, liftSem, bind_tc_eq_local, bind_ok]
        simp only [← bind_tc_eq_local]
        -- Row 25: `r4` was already bound by `repeat` (`hr25 : r1_wire.Prefix.validated_record pref 25#u8 = ok r4`)
        refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf25 hcf25 => ?_
        cases cf25 with
        | Break residual =>
          cases residual with
          | Ok n => cases n
          | Err e => exact errClose e _
        | Continue vr25 =>
          have hvr25_ok : r1_wire.Prefix.validated_record pref (u8Of 25 (by decide)) = ok (.Ok vr25) := by
            obtain ⟨r25, hr25, hcf25'⟩ : ∃ r25,
                r1_wire.Prefix.validated_record pref 25#u8 = ok r25 ∧
                core.result.Result.Insts.CoreOpsTry.branch r25 = ok (.Continue vr25) :=
              ⟨_, by assumption, hcf25⟩
            cases r25 with
            | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf25'; cases Result.ok_injective hcf25'; exact hr25
            | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf25'; cases Result.ok_injective hcf25'
          refine oracleTracked_mono (oracleTracked_bind (B2 := 3) (sem_circle_validated_tracked pref st1 vr25 25 (by decide))
            (Inv2 := fun p H L res =>
              (∀ S, freshNonDeadPairs S L ≤ 1) ∧
              ∀ x pub' tc S, PrefixMatchesPub pub' pref →
                (∀ z0, p.1 = .Ok z0 → SemStateMatch pub' tc p.2) →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧
                  ∀ v, res = ok (.Ok v) →
                    toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)
            (fun p => by
              rcases p with ⟨rc25, s25⟩; dsimp only [liftSemPair]
              refine oracleTracked_bind_const (B := 3) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf25' hcf25' => ?_
              cases cf25' with
              | Break residual =>
                cases residual with
                | Ok n => cases n
                | Err e => exact errClose e _
              | Continue z0 =>
                have hrc25_ok : rc25 = .Ok z0 := by
                  cases rc25 with
                  | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf25'; cases Result.ok_injective hcf25'; rfl
                  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf25'; cases Result.ok_injective hcf25'
                simp only [r1_wire.SemanticTranscript.impl.state, liftSem, bind_tc_eq_local, bind_ok]
                simp only [← bind_tc_eq_local]
                repeat (
                  first
                  | (refine oracleTracked_bind_const (B := 3) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun _ _ => ?_)
                  | (refine oracleTracked_ite (fun _ => ?_) (fun _ => ?_))
                  | (cases ‹core.ops.control_flow.ControlFlow _ _› with
                     | Break residual =>
                       cases residual with
                       | Ok n => cases n
                       | Err e => exact errClose e _
                     | Continue _ => ?_)
                  | (exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err _)
                      (fun _ L res => L = [] ∧ res = ok (.Err _)) (fun _ => ⟨rfl, rfl⟩))
                      (Nat.zero_le _) (fun _ _ _ h => by
                        rcases h with ⟨rfl, rfl⟩
                        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                          ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩))
                )
                refine oracleTracked_mono (oracleTracked_bind (B2 := 0) (sem_circle_validated_tracked pref s25 _ 26 (by decide))
                  (Inv2 := fun p26 H L res =>
                    (∀ S, freshNonDeadPairs S L ≤ 0) ∧
                    ∀ x pub' tc S, PrefixMatchesPub pub' pref →
                      (∀ z1, p26.1 = .Ok z1 → SemStateMatch pub' tc p26.2 ∧ p26.2.next_row.val = 27) →
                      AgreesWithTranscriptLog x pub' tc H S →
                      freshNonDeadPairs S L = 0 ∧
                        ∀ v, res = ok (.Ok v) →
                          toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)
                  (fun p26 => by
                    rcases p26 with ⟨rc26, s26⟩; dsimp only [liftSemPair]
                    refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                      fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf26' hcf26' => ?_
                    cases cf26' with
                    | Break residual =>
                      cases residual with
                      | Ok n => cases n
                      | Err e => exact errClose e _
                    | Continue z1 =>
                      have hrc26_ok : rc26 = .Ok z1 := by
                        cases rc26 with
                        | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26'; cases Result.ok_injective hcf26'; rfl
                        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26'; cases Result.ok_injective hcf26'
                      repeat (
                        first
                        | (refine oracleTracked_bind_const (B := 0) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                            fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun _ _ => ?_)
                        | (refine oracleTracked_ite (fun _ => ?_) (fun _ => ?_))
                        | (cases ‹core.ops.control_flow.ControlFlow _ _› with
                           | Break residual =>
                             cases residual with
                             | Ok n => cases n
                             | Err e => exact errClose e _
                           | Continue _ => ?_)
                        | (exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err _)
                            (fun _ L res => L = [] ∧ res = ok (.Err _)) (fun _ => ⟨rfl, rfl⟩))
                            (Nat.zero_le _) (fun _ _ _ h => by
                              rcases h with ⟨rfl, rfl⟩
                              exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                                ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩))
                        | (exact oracleTracked_ok_lift liftVerRes (.Ok {
                              roots := _, challenges := _, alpha := _, claims := _, extra := _,
                              before_z1 := _, state_before_z0 := _, z := _,
                              transcript := { state := s26.state, hash := (), next_row := s26.next_row },
                              round_checks := _, terminal := _, masked_terminal := _ }) _
                            (fun _ => ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ hsm _ =>
                              ⟨by simp [freshNonDeadPairs], fun v hv => by
                                cases Result.ok_injective hv
                                have hsm26 := hsm z1 hrc26_ok
                                have h27 := hsm26.2
                                have hst := hsm26.1.2
                                rw [h27] at hst
                                exact hst⟩⟩))
                      ))
                  (fun _ L1 _ h1 _ _ hne2 => ⟨h1.1, fun x pub' tc S hpm hsm hag =>
                    ⟨(h1.2 x pub' tc S hpm (by
                      have hgen : ∀ vr26 r26,
                          r1_wire.Prefix.validated_record pref (u8Of 26 (by decide)) = ok r26 →
                          core.result.Result.Insts.CoreOpsTry.branch r26 = ok (.Continue vr26) →
                          r1_wire.Prefix.validated_record pref (u8Of 26 (by decide)) = ok (.Ok vr26) := by
                        intro vr26 r26 hr26 hcf26
                        cases r26 with
                        | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26; cases Result.ok_injective hcf26; exact hr26
                        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26; cases Result.ok_injective hcf26
                      exact hgen _ _ (by assumption) (by assumption))
                      (hsm z0 hrc25_ok) hag).1, fun _ h => False.elim (hne2 _ h)⟩⟩)
                  (fun H L1 p26 L2 r2 h1 h2 => by
                    refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                      (by have := h1.1 S; have := h2.1 S; omega),
                      fun x pub' tc S hpm hsm hag => ?_⟩
                    obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm (by
                      have hgen : ∀ vr26 r26,
                          r1_wire.Prefix.validated_record pref (u8Of 26 (by decide)) = ok r26 →
                          core.result.Result.Insts.CoreOpsTry.branch r26 = ok (.Continue vr26) →
                          r1_wire.Prefix.validated_record pref (u8Of 26 (by decide)) = ok (.Ok vr26) := by
                        intro vr26 r26 hr26 hcf26
                        cases r26 with
                        | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26; cases Result.ok_injective hcf26; exact hr26
                        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf26; cases Result.ok_injective hcf26
                      exact hgen _ _ (by assumption) (by assumption)) (hsm z0 hrc25_ok) hag
                    have hsm1 : ∀ z1, p26.1 = .Ok z1 → SemStateMatch pub' tc p26.2 ∧ p26.2.next_row.val = 27 :=
                      fun z1 hz1 => hpost1 z1 p26.2 (congrArg ok (Prod.ext hz1 rfl))
                    obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
                    exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
                  (by decide) (fun _ _ _ h => h))
            (fun _ L1 _ h1 _ _ hne2 => ⟨fun S => (h1.1 S).trans (by decide),
              fun x pub' tc S hpm hsm hag =>
                ⟨(h1.2 x pub' tc S hpm hvr25_ok (hsm running alpha st1 round_checks rfl) hag).1,
                  fun _ h => False.elim (hne2 _ h)⟩⟩)
            (fun H L1 p L2 r2 h1 h2 => by
              refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                (by have := h1.1 S; have := h2.1 S; omega),
                fun x pub' tc S hpm hsm hag => ?_⟩
              obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm hvr25_ok (hsm running alpha st1 round_checks rfl) hag
              have hsm1 : ∀ z0, p.1 = .Ok z0 → SemStateMatch pub' tc p.2 :=
                fun z0 hz0 => (hpost1 z0 p.2 (congrArg ok (Prod.ext hz0 rfl))).1
              obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
              exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
            (by decide) (fun _ _ _ h => h))
    (fun _ L1 _ h1 _ _ hne2 => ⟨fun S => (h1.1 S).trans (by decide),
      fun x pub' tc S hpm hsm hag =>
        ⟨(h1.2 x pub' tc S hpm hsm hag).1, fun _ h => False.elim (hne2 _ h)⟩⟩)
    (fun H L1 r L2 r2 h1 h2 => by
      refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
        (by have := h1.1 S; have := h2.1 S; omega),
        fun x pub' tc S hpm hsm hag => ?_⟩
      obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm hsm hag
      have hsm1 : ∀ a1 a2 s1 a4, r = .Ok (a1, a2, s1, a4) → SemStateMatch pub' tc s1 :=
        fun a1 a2 s1 a4 hr => hpost1 a1 a2 s1 a4 (by rw [hr])
      obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
      exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
    (by decide) (fun _ _ _ h => h)

/-- Tracked `r1_semantic.verify_unobserved` (82 queries, ≤ 28 non-dead, 0 fresh under transcript match). -/
theorem r1_semantic_verify_unobserved_tracked
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (semBytes : Slice U8) :
    OracleTracked liftVerRes
      (fun H => r1_semantic.verify_unobserved Asm.oracleDigest pub semBytes H) 82
      (fun H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 28) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          (∀ bvec, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bvec) →
            bvec.val.map Asm.sourceByte = x.pubBytes) →
          (∀ pref, r1_wire.Prefix.parse semBytes = ok (.Ok pref) → PrefixMatchesPub pub' pref) →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ v, res = ok (.Ok v) →
              toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81) := by
  unfold r1_semantic.verify_unobserved
  have errClose : ∀ {B c : Nat} (e : r1_wire.Error),
      OracleTracked liftVerRes
        (fun H => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (r1_semantic.Verified Hash) (core.convert.FromSame r1_wire.Error) (.Err e)) B
        (fun H L res =>
          (∀ S, freshNonDeadPairs S L ≤ c) ∧
          ∀ x pub' tc S,
            (∀ bvec, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = ok (.Ok bvec) →
              bvec.val.map Asm.sourceByte = x.pubBytes) →
            (∀ pref, r1_wire.Prefix.parse semBytes = ok (.Ok pref) → PrefixMatchesPub pub' pref) →
            AgreesWithTranscriptLog x pub' tc H S →
            freshNonDeadPairs S L = 0 ∧
              ∀ v, res = ok (.Ok v) →
                toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81) := by
    intro B c e
    obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
    refine oracleTracked_congr (fun _ => he') ?_
    exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err e')
      (fun _ L res => L = [] ∧ res = ok (.Err e')) (fun _ => ⟨rfl, rfl⟩))
      (Nat.zero_le _) (fun _ _ _ h => by
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
          ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩)
  refine oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun r hr =>
  oracleTracked_bind_const (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
    fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf hcf => ?_
  cases cf with
  | Break residual =>
    cases residual with
    | Ok n => cases n
    | Err e => exact errClose e
  | Continue pref =>
    have hpref_ok : r1_wire.Prefix.parse semBytes = ok (.Ok pref) := by
      cases r with
      | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf; exact hr
      | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf
    refine oracleTracked_mono (oracleTracked_bind (B2 := 81) (sem_public_transcript_tracked pub pref.c1_root)
      (Inv2 := fun r1 H L res =>
        (∀ S, freshNonDeadPairs S L ≤ 27) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          PrefixMatchesPub pub' pref →
          (∀ s0, r1 = .Ok s0 → SemStateMatch pub' tc s0) →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0 ∧
            ∀ v, res = ok (.Ok v) →
              toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)
      (fun r1 => by
        cases r1 with
        | Err e =>
          simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
          obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) (core.result.Result.Err e)
          refine oracleTracked_congr (fun _ => he') ?_
          exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err e')
            (fun _ L res => L = [] ∧ res = ok (.Err e')) (fun _ => ⟨rfl, rfl⟩))
            (Nat.zero_le _) (fun _ _ _ h => by
              rcases h with ⟨rfl, rfl⟩
              exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩)
        | Ok st0 =>
          simp only [liftSemRes, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
          simp only [← bind_tc_eq_local]
          refine oracleTracked_bind (B2 := 36) (r1_wire_begin_tracked pref st0)
            (Inv2 := fun p H L res =>
              (∀ S, freshNonDeadPairs S L ≤ 12) ∧
              ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
                PrefixMatchesPub pub' pref →
                (∀ ch, p.1 = .Ok ch → SemStateMatch pub' tc p.2) →
                AgreesWithTranscriptLog x pub' tc H S →
                freshNonDeadPairs S L = 0 ∧
                  ∀ v, res = ok (.Ok v) →
                    toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81)
            (fun p => by
              rcases p with ⟨r2, st1⟩; dsimp only [liftSemPair]
              refine oracleTracked_bind_const (B := 36) (fun _ _ hne => ⟨fun S => by simp [freshNonDeadPairs],
                fun _ _ _ _ _ _ _ => ⟨by simp [freshNonDeadPairs], fun _ h => False.elim (hne _ h)⟩⟩) fun cf2 hcf2 => ?_
              cases cf2 with
              | Break residual =>
                obtain ⟨e', he'⟩ := from_residual_never (α := r1_semantic.Verified Hash) residual
                refine oracleTracked_congr (fun _ => he') ?_
                exact oracleTracked_mono (oracleTracked_ok_lift liftVerRes (.Err e')
                  (fun _ L res => L = [] ∧ res = ok (.Err e')) (fun _ => ⟨rfl, rfl⟩))
                  (Nat.zero_le _) (fun _ _ _ h => by
                    rcases h with ⟨rfl, rfl⟩
                    exact ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ =>
                      ⟨by simp [freshNonDeadPairs], fun _ h => by cases Result.ok_injective h⟩⟩)
              | Continue ch =>
                have hr2_ok : r2 = .Ok ch := by
                  cases r2 with
                  | Ok v => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; cases Result.ok_injective hcf2; rfl
                  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; cases Result.ok_injective hcf2
                exact oracleTracked_mono (r1_semantic_verify_finish_tracked pub pref st1 ch) (le_refl _)
                  (fun H L res h => ⟨h.1, fun x pub' tc S hpm hsm hag =>
                    h.2 x pub' tc S hpm (hsm ch hr2_ok) hag⟩))
            (fun _ L1 _ h1 _ _ hne2 => ⟨fun S => (h1.1 S).trans (by decide),
              fun x pub' tc S hpm hsm hag =>
                ⟨(h1.2 x pub' tc S hpm (hsm st0 rfl) hag).1, fun _ h => False.elim (hne2 _ h)⟩⟩)
            (fun H L1 p L2 r2 h1 h2 => by
              refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                (by have := h1.1 S; have := h2.1 S; omega),
                fun x pub' tc S hpm hsm hag => ?_⟩
              obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpm (hsm st0 rfl) hag
              have hsm1 : ∀ ch, p.1 = .Ok ch → SemStateMatch pub' tc p.2 :=
                fun ch hch => hpost1 ch p.2 (congrArg ok (Prod.ext hch rfl))
              obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm hsm1 hag
              exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
      (fun _ L1 _ h1 _ _ hne2 => ⟨fun S => (h1.1 S).trans (by decide),
        fun x pub' tc S hpubB hpm hag =>
          ⟨(h1.2 x pub' tc S hpubB (hpm pref hpref_ok).1 hag).1, fun _ h => False.elim (hne2 _ h)⟩⟩)
      (fun H L1 r1 L2 r2 h1 h2 => by
        refine ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
          (by have := h1.1 S; have := h2.1 S; omega),
          fun x pub' tc S hpubB hpm hag => ?_⟩
        have hpm_pref := hpm pref hpref_ok
        obtain ⟨hf1, hpost1⟩ := h1.2 x pub' tc S hpubB hpm_pref.1 hag
        have hsm0 : ∀ s0, r1 = .Ok s0 → SemStateMatch pub' tc s0 :=
          fun s0 hs0 => hpost1 s0 (by rw [hs0])
        obtain ⟨hf2, hpost2⟩ := h2.2 x pub' tc S hpm_pref hsm0 hag
        exact ⟨Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega)), hpost2⟩))
      (by decide) (fun _ _ _ h => h)

/-! ## 8. Tracked `Prepared.new` & `preparePackedFromView` -/

theorem prepared_new_tracked (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (v : VerData) (vw : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleTracked (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => verifier.Prepared.new Asm.oracleDigest (liftVer v H) vw H g) 33
      (fun H L _ =>
        (∀ S, freshNonDeadPairs S L ≤ 7) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes)
          (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public),
          ViewMatchesPub x pub' pub vw →
          toState v.transcript.state = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81 →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0) := by
  unfold verifier.Prepared.new
  simp only [sem_state_liftVer, bind_tc_eq_local, bind_ok]
  simp only [← bind_tc_eq_local]
  let StInv (k idx : Nat) (st : TrData) : Hash → List (Bytes × State) →
      Result ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize) → Prop :=
    fun H L _ =>
      (∀ S, freshNonDeadPairs S L ≤ k) ∧
      ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes)
        (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public),
        ViewMatchesPub x pub' pub vw →
        toState st = (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 idx →
        AgreesWithTranscriptLog x pub' tc H S →
        freshNonDeadPairs S L = 0
  refine oracleTracked_mono (oracleTracked_bind (B2 := 32) (transcript_new_tracked v.transcript.state vw.variant)
    (Inv2 := fun t => StInv 6 82 t)
    (fun t =>
      oracleTracked_bind (B2 := 29) (transcript_scalar_tracked t 27#u8 vw.y1 true)
        (Inv2 := fun p1 => StInv 5 85 p1.2)
        (fun p1 => by
          rcases p1 with ⟨gamma, t1⟩; dsimp only [liftTrPair]
          refine oracleTracked_bind_const (B := 29) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun a1 ha1 =>
          oracleTracked_bind_const (B := 29) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
            fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun s hs =>
          oracleTracked_bind (B2 := 26) (transcript_scalar_tracked t1 28#u8 s false)
            (Inv2 := fun p2 => StInv 4 88 p2.2)
            (fun p2 => by
              rcases p2 with ⟨kappa, t2⟩; dsimp only [liftTrPair]
              exact oracleTracked_bind (B2 := 23) (transcript_scalar_tracked t2 29#u8 vw.round0 false)
                (Inv2 := fun p3 => StInv 3 91 p3.2)
                (fun p3 => by
                  rcases p3 with ⟨alpha0, t3⟩; dsimp only [liftTrPair]
                  exact oracleTracked_bind (B2 := 20) (second_alpha_tracked t3 vw)
                    (Inv2 := fun p4 => StInv 2 94 p4.2)
                    (fun p4 => by
                      rcases p4 with ⟨we, t4⟩; dsimp only [liftTrPair]
                      refine oracleTracked_bind_const (B := 20) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
                        fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun i hi =>
                      oracleTracked_ite (fun hi2 => by
                        refine oracleTracked_bind (B2 := 3) (transcript_queries_tracked hmapQ t4 31#u8 vw.final_message)
                          (Inv2 := fun p5 H L _ =>
                            (∀ S, freshNonDeadPairs S L ≤ 1) ∧
                            ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes)
                              (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public),
                              ViewMatchesPub x pub' pub vw →
                              (∀ qs, p5.1 = .Ok qs →
                                toState p5.2 = (rhoRow10 ⟨pub', transcriptAnswersX tc⟩).before) →
                              AgreesWithTranscriptLog x pub' tc H S →
                              freshNonDeadPairs S L = 0)
                          (fun p5 => by
                            rcases p5 with ⟨rq, t5⟩; dsimp only [liftTrPair]
                            refine oracleTracked_bind_const (B := 3) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
                              fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun cf hcf => ?_
                            cases cf with
                            | Break _ =>
                              exact oracleTracked_mono (oracleTracked_const _ _ (fun _ =>
                                ⟨fun S => by simp [freshNonDeadPairs],
                                 fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩))
                                (by decide) (fun _ _ _ h => h)
                            | Continue qs =>
                              have hrq_ok : rq = .Ok qs := by
                                cases rq with
                                | Ok q => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf; rfl
                                | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases Result.ok_injective hcf
                              refine oracleTracked_bind_const (B := 3) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
                                fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun i1 hi1 =>
                              oracleTracked_bind_const (B := 3) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
                                fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun s1 hs1 =>
                              oracleTracked_bind (B2 := 0) (transcript_scalar_k_tracked t5 i1 s1)
                                (Inv2 := fun _ H L _ =>
                                  (∀ S, freshNonDeadPairs S L = 0) ∧
                                  ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes)
                                    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public),
                                    ViewMatchesPub x pub' pub vw →
                                    (∀ qs, rq = .Ok qs → toState t5 = (rhoRow10 ⟨pub', transcriptAnswersX tc⟩).before) →
                                    AgreesWithTranscriptLog x pub' tc H S →
                                    freshNonDeadPairs S L = 0)
                                (fun p6 => by
                                  rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
                                  refine oracleTracked_bind_const (B := 0) (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
                                    fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun g1 _ => ?_
                                  have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
                                  have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
                                  have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
                                  have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
                                  refine oracleTracked_congr (fun H => by
                                    rw [prepared_claim_indep platformWord_holds v vw.y1 vw.inactive g1 kappa H,
                                      hr H, ha H, hz H, hs6 H]) ?_
                                  exact oracleTracked_const _ _ (fun _ =>
                                    ⟨fun S => by simp [freshNonDeadPairs],
                                     fun _ _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩))
                                (fun _ L1 _ h1 _ _ _ => ⟨h1.1, fun x pub' tc S pub hvm ht5 hag => by
                                  let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                                  have hi1_eq : i1 = 32#u8 := by simp [Aeneas.Std.lift] at hi1; exact hi1.symm
                                  have hs1_eq : s1 = Array.to_slice (Std.Array.empty U8) := by
                                    simp [Aeneas.Std.lift] at hs1; exact hs1.symm
                                  exact (h1.2 (rhoRow10 gP) S (ht5 qs hrq_ok) (by rw [hi1_eq]; rfl)
                                    (by rw [hs1_eq]; rfl) (by rw [hs1_eq]; decide)
                                    (fun qa hqa => hag qa (mem_transcriptLogX_rho x pub' tc qa hqa))).1⟩)
                                (fun _ L1 _ L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                                  (by have := h1.1 S; have := h2.1 S; omega),
                                  fun x pub' tc S pub hvm ht5 hag => by
                                    let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                                    have hi1_eq : i1 = 32#u8 := by simp [Aeneas.Std.lift] at hi1; exact hi1.symm
                                    have hs1_eq : s1 = Array.to_slice (Std.Array.empty U8) := by
                                      simp [Aeneas.Std.lift] at hs1; exact hs1.symm
                                    have hf1 := (h1.2 (rhoRow10 gP) S (ht5 qs hrq_ok) (by rw [hi1_eq]; rfl)
                                      (by rw [hs1_eq]; rfl) (by rw [hs1_eq]; decide)
                                      (fun qa hqa => hag qa (mem_transcriptLogX_rho x pub' tc qa hqa))).1
                                    have hf2 := h2.2 x pub' tc S pub hvm ht5 hag
                                    exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
                          (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
                            fun x pub' tc S pub hvm ht4 hag => by
                              let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                              exact (h1.2 gP S rfl ht4 (by rw [hvm.final_eq]; exact (gamePub_payload10_eq pub' tc 31).symm)
                                hvm.final_len (fun qa hqa => hag qa (mem_transcriptLogX_scanner x pub' tc qa hqa))).1⟩)
                          (fun _ L1 p5 L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                            (by have := h1.1 S; have := h2.1 S; omega),
                            fun x pub' tc S pub hvm ht4 hag => by
                              let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                              obtain ⟨hf1, ht5⟩ := h1.2 gP S rfl ht4
                                (by rw [hvm.final_eq]; exact (gamePub_payload10_eq pub' tc 31).symm)
                                hvm.final_len (fun qa hqa => hag qa (mem_transcriptLogX_scanner x pub' tc qa hqa))
                              have hf2 := h2.2 x pub' tc S pub hvm (fun qs hqs => ht5 qs p5.2 (congrArg ok (Prod.ext hqs rfl))) hag
                              exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
                        (fun hni2 => by
                          -- Unreachable when `vw.variant = .S2`! Still keep unconditional `≤ 2` bound.
                          refine oracleTracked_mono (oracleTracked_bind (B2 := 3) (transcript_queries_tracked hmapQ t4 30#u8 vw.final_message)
                            (Inv2 := fun _ _ L _ => ∀ S, freshNonDeadPairs S L ≤ 1)
                            (fun p5 => by
                              rcases p5 with ⟨rq, t5⟩; dsimp only [liftTrPair]
                              refine oracleTracked_bind_const (B := 3) (fun _ _ _ S => by simp [freshNonDeadPairs]) fun cf _ => ?_
                              cases cf with
                              | Break _ =>
                                exact oracleTracked_mono (oracleTracked_const _ _ (fun _ S => by simp [freshNonDeadPairs]))
                                  (by decide) (fun _ _ _ h => h)
                              | Continue _ =>
                                refine oracleTracked_bind_const (B := 3) (fun _ _ _ S => by simp [freshNonDeadPairs]) fun i1 _ =>
                                oracleTracked_bind_const (B := 3) (fun _ _ _ S => by simp [freshNonDeadPairs]) fun s1 _ =>
                                oracleTracked_bind (B2 := 0) (transcript_scalar_k_tracked t5 i1 s1)
                                  (Inv2 := fun _ _ L _ => ∀ S, freshNonDeadPairs S L = 0)
                                  (fun p6 => by
                                    rcases p6 with ⟨rho, t6⟩; dsimp only [liftTrPair]
                                    refine oracleTracked_bind_const (B := 0) (fun _ _ _ S => by simp [freshNonDeadPairs]) fun g1 _ => ?_
                                    have hr : ∀ H, (liftVer v H).roots = v.roots := fun _ => rfl
                                    have ha : ∀ H, (liftVer v H).alpha = v.alpha := fun _ => rfl
                                    have hz : ∀ H, (liftVer v H).z = v.z := fun _ => rfl
                                    have hs6 : ∀ H, (liftTr t6 H).state = t6 := fun _ => rfl
                                    refine oracleTracked_congr (fun H => by
                                      rw [prepared_claim_indep platformWord_holds v vw.y1 vw.inactive g1 kappa H,
                                        hr H, ha H, hz H, hs6 H]) ?_
                                    exact oracleTracked_const _ _ (fun _ S => by simp [freshNonDeadPairs]))
                                  (fun _ L1 _ h1 _ _ _ => h1.1)
                                  (fun _ L1 _ L2 _ h1 h2 S => (freshNonDeadPairs_append_le S L1 L2).trans
                                    (by have := h1.1 S; have := h2 S; omega)))
                            (fun _ L1 _ h1 _ _ _ S => (h1.1 S).trans (by decide))
                            (fun _ L1 _ L2 _ h1 h2 S => (freshNonDeadPairs_append_le S L1 L2).trans
                              (by have := h1.1 S; have := h2 S; omega)))
                            (by decide) (fun _ _ _ h => ⟨h, fun _ _ _ _ _ hvm _ _ => by
                              have h2 : transport.Variant.folds .S2 = ok 2#usize := by
                                simp [transport.Variant.folds, transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
                                  bind_ok, transport.Variant.read_discriminant]
                              rw [hvm.variant_eq, h2] at hi
                              exact False.elim (hni2 (Result.ok_injective hi).symm)⟩)))
                    (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
                      fun x pub' tc S pub hvm ht3 hag => by
                        let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                        exact (h1.2 (openingRow10 gP 30) S hvm.variant_eq ht3 rfl
                          (by rcases hvm.round1_eq with ⟨fr, h1, h2, h3⟩
                              exact ⟨fr, h1, by rw [h2]; exact (gamePub_payload10_eq pub' tc 30).symm, h3⟩)
                          (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 30 (by decide) (by decide) qa hqa))).1⟩)
                    (fun _ L1 p4 L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                      (by have := h1.1 S; have := h2.1 S; omega),
                      fun x pub' tc S pub hvm ht3 hag => by
                        let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                        obtain ⟨hf1, ht4⟩ := h1.2 (openingRow10 gP 30) S hvm.variant_eq ht3 rfl
                          (by rcases hvm.round1_eq with ⟨fr, h1, h2, h3⟩
                              exact ⟨fr, h1, by rw [h2]; exact (gamePub_payload10_eq pub' tc 30).symm, h3⟩)
                          (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 30 (by decide) (by decide) qa hqa))
                        have hf2 := h2.2 x pub' tc S pub hvm (ht4 p4.1 p4.2 rfl) hag
                        exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
                (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
                  fun x pub' tc S pub hvm ht2 hag => by
                    let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                    exact (h1.2 (openingRow10 gP 29) S ht2 rfl
                      (by rw [hvm.round0_eq]; exact (gamePub_payload10_eq pub' tc 29).symm) hvm.round0_len
                      (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 29 (by decide) (by decide) qa hqa))).1⟩)
                (fun _ L1 p3 L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
                  (by have := h1.1 S; have := h2.1 S; omega),
                  fun x pub' tc S pub hvm ht2 hag => by
                    let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                    obtain ⟨hf1, ht3⟩ := h1.2 (openingRow10 gP 29) S ht2 rfl
                      (by rw [hvm.round0_eq]; exact (gamePub_payload10_eq pub' tc 29).symm) hvm.round0_len
                      (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 29 (by decide) (by decide) qa hqa))
                    have hf2 := h2.2 x pub' tc S pub hvm (ht3 p3.1 p3.2 rfl) hag
                    exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
            (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
              fun x pub' tc S pub hvm ht1 hag => by
                let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                have hs_eq : s = Array.to_slice a1 := by simp [Aeneas.Std.lift] at hs; exact hs.symm
                have hs_map : s.val.map Asm.sourceByte = gP.payload10 28 := by
                  rw [hs_eq]; simpa [Array.to_slice] using (hvm.inactive_eq a1 ha1).trans (gamePub_payload10_eq pub' tc 28).symm
                have hs_len : s.val.length < 2 ^ 32 := by
                  rw [hs_eq]; simp [Array.to_slice, a1.property]
                exact (h1.2 (openingRow10 gP 28) S ht1 rfl hs_map hs_len
                  (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 28 (by decide) (by decide) qa hqa))).1⟩)
            (fun _ L1 p2 L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
              (by have := h1.1 S; have := h2.1 S; omega),
              fun x pub' tc S pub hvm ht1 hag => by
                let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
                have hs_eq : s = Array.to_slice a1 := by simp [Aeneas.Std.lift] at hs; exact hs.symm
                have hs_map : s.val.map Asm.sourceByte = gP.payload10 28 := by
                  rw [hs_eq]; simpa [Array.to_slice] using (hvm.inactive_eq a1 ha1).trans (gamePub_payload10_eq pub' tc 28).symm
                have hs_len : s.val.length < 2 ^ 32 := by
                  rw [hs_eq]; simp [Array.to_slice, a1.property]
                obtain ⟨hf1, ht2⟩ := h1.2 (openingRow10 gP 28) S ht1 rfl hs_map hs_len
                  (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 28 (by decide) (by decide) qa hqa))
                have hf2 := h2.2 x pub' tc S pub hvm (ht2 p2.1 p2.2 rfl) hag
                exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
        (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
          fun x pub' tc S pub hvm ht0 hag => by
            let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
            exact (h1.2 (openingRow10 gP 27) S ht0 rfl
              (by rw [hvm.y1_eq]; exact (gamePub_payload10_eq pub' tc 27).symm) hvm.y1_len
              (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 27 (by decide) (by decide) qa hqa))).1⟩)
        (fun _ L1 p1 L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
          (by have := h1.1 S; have := h2.1 S; omega),
          fun x pub' tc S pub hvm ht0 hag => by
            let gP : GamePublication := ⟨pub', transcriptAnswersX tc⟩
            obtain ⟨hf1, ht1⟩ := h1.2 (openingRow10 gP 27) S ht0 rfl
              (by rw [hvm.y1_eq]; exact (gamePub_payload10_eq pub' tc 27).symm) hvm.y1_len
              (fun qa hqa => hag qa (mem_transcriptLogX_open x pub' tc 27 (by decide) (by decide) qa hqa))
            have hf2 := h2.2 x pub' tc S pub hvm (ht1 p1.1 p1.2 rfl) hag
            exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
    (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
      fun x pub' tc S pub hvm h81 hag => by
        obtain ⟨hS, hH⟩ := hag _ (mem_transcriptLogX_open_start x pub' tc)
        exact (h1.2 _ _ S hvm.variant_eq h81 hS hH).1⟩)
    (fun _ L1 t L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
      (by have := h1.1 S; have := h2.1 S; omega),
      fun x pub' tc S pub hvm h81 hag => by
        obtain ⟨hS, hH⟩ := hag _ (mem_transcriptLogX_open_start x pub' tc)
        obtain ⟨hf1, ht0⟩ := h1.2 _ _ S hvm.variant_eq h81 hS hH
        have hf2 := h2.2 x pub' tc S pub hvm (ht0 t rfl) hag
        exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
    (by decide) (fun _ _ _ h => h)

/-- Combined tracked theorem for `preparePackedFromView`:
1. `≤ 115` total queries unconditionally.
2. `≤ 35` fresh non-dead reads unconditionally (for any `H`, `S`).
3. `0` fresh non-dead reads whenever `ViewMatchesPub x pub' pub v` and `AgreesWithTranscriptLog x pub' tc H S`. -/
theorem preparePackedFromView_tracked (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    OracleTracked (idLift ((core.result.Result verifier.Prepared verifier.Error) ×
        Array aspis_core.field.wide_exact.WideExact 29#usize))
      (fun H => preparePackedFromView pub v H hook g) 115
      (fun H L _ =>
        (∀ S, freshNonDeadPairs S L ≤ 35) ∧
        ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
          ViewMatchesPub x pub' pub v →
          AgreesWithTranscriptLog x pub' tc H S →
          freshNonDeadPairs S L = 0) := by
  unfold preparePackedFromView
  refine oracleTracked_mono (oracleTracked_bind (B2 := 33) (r1_semantic_verify_unobserved_tracked pub v.semantic)
    (Inv2 := fun r5 H L _ =>
      (∀ S, freshNonDeadPairs S L ≤ 7) ∧
      ∀ (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40) (S : Finset Bytes),
        ViewMatchesPub x pub' pub v →
        (∀ val2, r5 = .Ok val2 → toState val2.transcript.state =
          (⟨pub', transcriptAnswersX tc⟩ : GamePublication).answer10 81) →
        AgreesWithTranscriptLog x pub' tc H S →
        freshNonDeadPairs S L = 0)
    (fun r5 => by
      cases r5 with
      | Err e =>
        simp only [liftVerRes, core.result.Result.map_err,
          verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_tc_eq_local, bind_ok]
        exact oracleTracked_mono (oracleTracked_const _ _ (fun _ =>
          ⟨fun S => by simp [freshNonDeadPairs], fun _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩))
          (by decide) (fun _ _ _ h => h)
      | Ok val2 =>
        simp only [liftVerRes, core.result.Result.map_err,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq_local, bind_ok]
        simp only [← bind_tc_eq_local]
        refine oracleTracked_bind_const (fun _ _ _ => ⟨fun S => by simp [freshNonDeadPairs],
          fun _ _ _ _ _ _ _ => by simp [freshNonDeadPairs]⟩) fun _ _ =>
          oracleTracked_mono (prepared_new_tracked hmapQ val2 v g) (le_refl _) (fun H L res h =>
            ⟨h.1, fun x pub' tc S hvm h81 hag => h.2 x pub' tc S pub hvm (h81 val2 rfl) hag⟩))
    (fun _ L1 _ h1 _ _ _ => ⟨fun S => (h1.1 S).trans (by decide),
      fun x pub' tc S hvm hag => (h1.2 x pub' tc S hvm.pubBytes_eq hvm.prefix_match hag).1⟩)
    (fun _ L1 r5 L2 _ h1 h2 => ⟨fun S => (freshNonDeadPairs_append_le S L1 L2).trans
      (by have := h1.1 S; have := h2.1 S; omega),
      fun x pub' tc S hvm hag => by
        obtain ⟨hf1, h81⟩ := h1.2 x pub' tc S hvm.pubBytes_eq hvm.prefix_match hag
        have hf2 := h2.2 x pub' tc S hvm (fun val2 hval2 => h81 val2 (by rw [hval2])) hag
        exact Nat.eq_zero_of_le_zero ((freshNonDeadPairs_append_le S L1 L2).trans (by omega))⟩))
    (by decide) (fun _ _ _ h => h)

/-- Tracked `preparePackedFromView` program (`PrepProgFn`). -/
def prepareViewProgTracked (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8) : PrepProgFn := fun pub v hook g =>
  Classical.choose (preparePackedFromView_tracked hmapQ pub v hook g)

theorem evalProgram_prepareViewProgTracked (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (prepareViewProgTracked hmapQ pub v hook g) =
      preparePackedFromView pub v H hook g := by
  have h := (Classical.choose_spec (preparePackedFromView_tracked hmapQ pub v hook g)).1 H
  simpa [prepareViewProgTracked, idLift, resMapL_id] using h

theorem queries_prepareViewProgTracked_le (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) :
    ManySpend.FiniteTree.queries H (prepareViewProgTracked hmapQ pub v hook g) ≤ 115 :=
  (Classical.choose_spec (preparePackedFromView_tracked hmapQ pub v hook g)).2.1 H

theorem freshNonDeadPairs_prepareViewProgTracked_le_35 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) (S : Finset Bytes) :
    freshNonDeadPairs S (progReadPairs H (prepareViewProgTracked hmapQ pub v hook g)) ≤ 35 :=
  ((Classical.choose_spec (preparePackedFromView_tracked hmapQ pub v hook g)).2.2 H).1 S

theorem freshNonDeadPairs_prepareViewProgTracked_zero (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (v : verifier.View) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (H : Hash) (S : Finset Bytes)
    (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40)
    (hvm : ViewMatchesPub x pub' pub v)
    (hag : AgreesWithTranscriptLog x pub' tc H S) :
    freshNonDeadPairs S (progReadPairs H (prepareViewProgTracked hmapQ pub v hook g)) = 0 :=
  ((Classical.choose_spec (preparePackedFromView_tracked hmapQ pub v hook g)).2.2 H).2 x pub' tc S hvm hag

/-! ## 9. `walletPostProgTracked` (`kLive ≤ 7` under `ViewMatchesPub` + `AgreesWithTranscriptLog`) -/

/-- The post-retry program for `kLive = 7` (uses `prepareViewProgTracked`). -/
abbrev walletPostProg7 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) :
    HonestCall.Program Bytes State (HonestCall.Reply WireI) :=
  walletPostProg (prepareViewProgTracked hmapQ) payment compiled w

theorem evalProgram_walletPostProg7 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (walletPostProg7 hmapQ payment compiled w) =
      walletPostReply payment compiled w H :=
  evalProgram_walletPostProg (prepareViewProgTracked hmapQ) (evalProgram_prepareViewProgTracked hmapQ)
    payment compiled w H

theorem queries_walletPostProg7_le (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) :
    ManySpend.FiniteTree.queries H (walletPostProg7 hmapQ payment compiled w) ≤ pubFinishQueriesCore :=
  queries_walletPostProg_le (prepareViewProgTracked hmapQ) (queries_prepareViewProgTracked_le hmapQ)
    payment compiled w H

private theorem freshNonDeadPairs_progBindConstRes_le {α β : Type} (H : Hash) (S : Finset Bytes)
    (r : Result α) (f : α → HonestCall.Program Bytes State (Result β)) (k : Nat)
    (hf : ∀ a, r = ok a → freshNonDeadPairs S (progReadPairs H (f a)) ≤ k) :
    freshNonDeadPairs S (progReadPairs H (progBindConstRes r f)) ≤ k := by
  cases r with
  | ret a =>
    have heq : progReadPairs H (progBindConstRes (ok a) f) = progReadPairs H (f a) := by
      simp [progBindConstRes, progBindRes, progBind, progReadPairs, ManySpend.TraceFold.evalProgram]
    rw [heq]; exact hf a rfl
  | vis i k' => simp [progBindConstRes, progBindRes, progBind, progReadPairs, freshNonDeadPairs]
  | div => simp [progBindConstRes, progBindRes, progBind, progReadPairs, freshNonDeadPairs]

/-- Under `ViewMatchesPub` (for any parsed view `v` of `w.1.proofBytes`) and
`AgreesWithTranscriptLog x pub' tc H S`, `walletPackProg (prepareViewProgTracked hmapQ)` makes
at most `7` fresh non-dead reads (the 7 Class-D duplex frames of `final_sumcheck_rounds`). -/
theorem walletPackProg7_freshNonDead_le_7 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (rawSlice : Slice U8) (H : Hash) (S : Finset Bytes)
    (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40)
    (hvm : ∀ v, preparePackedParse rawSlice = ok (.Ok v) → ViewMatchesPub x pub' pub v)
    (hag : AgreesWithTranscriptLog x pub' tc H S) :
    freshNonDeadPairs S (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ) pub rawSlice)) ≤ 7 := by
  unfold walletPackProg
  refine freshNonDeadPairs_progBindConstRes_le H S _ _ 7 fun r _ =>
    freshNonDeadPairs_progBindConstRes_le H S _ _ 7 fun cf _ => ?_
  cases cf with
  | Break _ => simp [progReadPairs, freshNonDeadPairs]
  | Continue _ =>
    refine freshNonDeadPairs_progBindConstRes_le H S _ _ 7 fun r1 _ =>
      freshNonDeadPairs_progBindConstRes_le H S _ _ 7 fun cf1 _ => ?_
    cases cf1 with
    | Break _ => simp [progReadPairs, freshNonDeadPairs]
    | Continue _ =>
      have hprep0 : freshNonDeadPairs S (progReadPairs H
          (walletPreparePackedProg (prepareViewProgTracked hmapQ) pub rawSlice
            verifier.candidate.one_tx.Hook.NONE
            (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))) = 0 := by
        apply Nat.eq_zero_of_le_zero
        unfold walletPreparePackedProg
        refine freshNonDeadPairs_progBindConstRes_le H S _ _ 0 fun rv hrv => ?_
        cases rv with
        | Err _ => simp [progReadPairs, freshNonDeadPairs]
        | Ok v =>
          exact Nat.le_of_eq (freshNonDeadPairs_prepareViewProgTracked_zero hmapQ pub v _ _ H S x pub' tc
            (hvm v hrv) hag)
      unfold progBindRes
      rw [progReadPairs_progBind, freshNonDeadPairs_append, hprep0, Nat.zero_add]
      cases hpr : (ManySpend.TraceFold.evalProgram H
          (walletPreparePackedProg (prepareViewProgTracked hmapQ) pub rawSlice
            verifier.candidate.one_tx.Hook.NONE
            (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))).match with
      | vis _ _ => simp [progReadPairs, freshNonDeadPairs]
      | div => simp [progReadPairs, freshNonDeadPairs]
      | ok pr2 =>
        refine freshNonDeadPairs_progBindConstRes_le H _ _ _ 7 fun rvec _ =>
          freshNonDeadPairs_progBindConstRes_le H _ _ _ 7 fun cfvec _ => ?_
        cases cfvec with
        | Break _ => simp [progReadPairs, freshNonDeadPairs]
        | Continue val =>
          rcases val with ⟨p, claim, rhs2, f, relation, query⟩
          dsimp only
          rw [progReadPairs_progBind, freshNonDeadPairs_append]
          have hle := freshNonDeadPairs_le_count
            (S ∪ pairsAddrSet (progReadPairs H (walletPreparePackedProg (prepareViewProgTracked hmapQ)
              pub rawSlice verifier.candidate.one_tx.Hook.NONE
              (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO))))
            (progReadPairs H (finalSumcheckRoundsProg p claim rhs2 f
              (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query)))
          rw [← AspisRRPageOut3Call.progCountQueries_eq_filter_length] at hle
          have h7 := hle.trans (progCountQueries_finalSumcheckRoundsProg_nonDead_le
            p claim rhs2 f (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) H)
          cases (ManySpend.TraceFold.evalProgram H (finalSumcheckRoundsProg p claim rhs2 f
            (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query))).match <;>
            simpa [progReadPairs, freshNonDeadPairs] using h7

/-- **Master `kLive ≤ 7` Post-Program Bound**:
Whenever `ViewMatchesPub` holds for any view parsed from `w.1.proofBytes` and `(H, S)` agrees
with `transcriptLogX x pub' tc`, the entire post-retry program `walletPostProg7 hmapQ c w` makes
at most `7` fresh non-dead reads (`pack`'s 7 Class-D duplex frames; `prepare_packed` = `0`,
`verify` = `0`). -/
theorem walletPostProg7_freshNonDead_le_7 (hmapQ : PTOP.R2L.Facts.ArrayMapQueryWords8)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (w : WireI) (H : Hash) (S : Finset Bytes)
    (x : AspisRR.Public) (pub' : PVSim.Causal.Publication) (tc : Reader40)
    (hvm : ∀ rawSlice v, bytesToSlice w.1.proofBytes = some rawSlice →
      preparePackedParse rawSlice = ok (.Ok v) →
      ViewMatchesPub x pub' (WrapDCore.publicOfPayment payment compiled) v)
    (hag : AgreesWithTranscriptLog x pub' tc H S) :
    freshNonDeadPairs S (progReadPairs H (walletPostProg7 hmapQ payment compiled w)) ≤ 7 := by
  unfold walletPostProg7 walletPostProg
  cases hraw : bytesToSlice w.1.proofBytes with
  | none => simp [progReadPairs, freshNonDeadPairs]
  | some rawSlice =>
    dsimp only
    rw [progReadPairs_progBind, freshNonDeadPairs_append]
    have hpack7 : freshNonDeadPairs S
        (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ)
          (WrapDCore.publicOfPayment payment compiled) rawSlice)) ≤ 7 :=
      walletPackProg7_freshNonDead_le_7 hmapQ (WrapDCore.publicOfPayment payment compiled)
        rawSlice H S x pub' tc (fun v hv => hvm rawSlice v hraw hv) hag
    refine (Nat.add_le_add hpack7 (Nat.le_of_eq (m := 0) ?_)).trans (by decide)
    cases hpk : ManySpend.TraceFold.evalProgram H (walletPackProg (prepareViewProgTracked hmapQ)
        (WrapDCore.publicOfPayment payment compiled) rawSlice) with
    | vis i k =>
      cases i
      change freshNonDeadPairs _ (progReadPairs H (.done none)) = 0
      simp [progReadPairs, freshNonDeadPairs]
    | div =>
      change freshNonDeadPairs _ (progReadPairs H (.done none)) = 0
      simp [progReadPairs, freshNonDeadPairs]
    | ret r =>
      have hmatch : (ok r : Result (core.result.Result (alloc.vec.Vec U8) verifier.Error)).match = .ok r := rfl
      rw [hmatch]
      cases r with
      | Err _ => simp [progReadPairs, freshNonDeadPairs]
      | Ok packed =>
        rw [progReadPairs_progBind, freshNonDeadPairs_append]
        have hV0 : freshNonDeadPairs
            (S ∪ pairsAddrSet (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ)
              (WrapDCore.publicOfPayment payment compiled) rawSlice)))
            (progReadPairs H (walletVerifyProg (prepareViewProgTracked hmapQ)
              (WrapDCore.publicOfPayment payment compiled) (alloc.vec.Vec.deref packed))) = 0 := by
          have hpack_eq : verifier.candidate.one_tx.pack Asm.oracleDigest
              (WrapDCore.publicOfPayment payment compiled) rawSlice H =
              ok (core.result.Result.Ok packed) := by
            rw [← evalProgram_walletPackProg (prepareViewProgTracked hmapQ) (evalProgram_prepareViewProgTracked hmapQ)]; exact hpk
          obtain ⟨V_nm, M, hV, hpref, hMdead⟩ :=
            walletVerifyProg_reads_prefix_append_dead (prepareViewProgTracked hmapQ) (evalProgram_prepareViewProgTracked hmapQ)
              H (WrapDCore.publicOfPayment payment compiled) rawSlice packed hpack_eq
          rw [hV, freshNonDeadPairs_append]
          have hVnm0 : freshNonDeadPairs
              (S ∪ pairsAddrSet (progReadPairs H (walletPackProg (prepareViewProgTracked hmapQ)
                (WrapDCore.publicOfPayment payment compiled) rawSlice))) V_nm = 0 := by
            refine freshNonDeadPairs_eq_zero_of_subset _ _ fun pr hpr => ?_
            exact Finset.mem_union_right _
              ((mem_pairsAddrSet_iff pr.1 _).mpr ⟨pr.2, hpref.subset hpr⟩)
          rw [hVnm0, freshNonDeadPairs_eq_zero_of_dead _ _ hMdead]
        rw [hV0, Nat.zero_add]
        cases (ManySpend.TraceFold.evalProgram H
            (walletVerifyProg (prepareViewProgTracked hmapQ) (WrapDCore.publicOfPayment payment compiled)
              (alloc.vec.Vec.deref packed))).match with
        | ok r1 => cases r1 <;> rfl
        | vis _ _ => rfl
        | div => rfl

end AspisRRPageOut3PrepProg

#check @AspisRRPageOut3PrepProg.prepareViewProgTracked
#check @AspisRRPageOut3PrepProg.walletPostProg7_freshNonDead_le_7
#print axioms AspisRRPageOut3PrepProg.walletPostProg7_freshNonDead_le_7
end

