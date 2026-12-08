import RSupQClassBase
import RSupQClassGrammar
import RSupQClassPack
import RSupQClassVerify
import AspisRRRealNativeDead
import AspisRRPageOut2Parse

/-!
# AspisRRPageOut2QClass — Query-Class Deadness (`N`, `L`) & Counted Non-Dead Bounds (`ProverAspis`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut2QClass

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.Glue PTOP.R2L.FixQuick PTOP.R2L.Fix32Core
open AspisV8R19.SourceDuplexStep (State)
open AspisRR.RealNativeDead (DeadAddr LabelDead node_dead leaf_dead)
open AspisRR.RoundKSW4 (NodeDec)
open ManySpend.TraceFold (evalProgram)
open ManySpend.FiniteTree (queries)

abbrev QBytes := AspisV8R19.DuplexFrames.Bytes
abbrev Hash := QBytes → State

/-! ## 1. The 7 `rfl` Grammar Equalities -/

theorem qNodeAddress_eq (l r : State) :
    qNodeAddress l r = AspisRR.Fixed.nodeAddress l r := rfl

theorem qSaltedLeafAddress_eq (tag : QByte) (payload : QBytes) (salt : State) :
    qSaltedLeafAddress tag payload salt = AspisRR.Fixed.saltedLeafAddress tag payload salt := rfl

theorem qOpeningReseedAddress_eq (tag : QByte) (st : State) :
    qOpeningReseedAddress tag st = AspisR1.RawTranscriptFrameBytes.reseed tag st := rfl

theorem qSemanticAbsorbAddress_eq (st : State) (row : Nat) (framed : QBytes) :
    qSemanticAbsorbAddress st row framed =
      AspisR1.RawTranscriptFrameBytes.absorb st row framed := rfl

theorem qOpeningAbsorbAddress_eq (st : State) (row : Nat) (payload : QBytes) :
    qOpeningAbsorbAddress st row payload =
      AspisRR.Fixed.openingAbsorbAddress st row payload := rfl

theorem qChallengeInput_eq (st : State) :
    qChallengeInput st = AspisRR.Fixed.challengeInput st := rfl

theorem qAdvanceInput_eq (st : State) :
    qAdvanceInput st = AspisRR.Fixed.advanceInput st := rfl

/-! ## 2. Deadness of Class N (`qNodeAddress`) and Class L (`qSaltedLeafAddress`) -/

/-- Class `N` (`1,188` queries/call in `verify_unobserved`): unconditionally dead for `NodeDec`. -/
theorem qNodeAddress_dead (l r : State) :
    DeadAddr NodeDec (qNodeAddress l r) := fun T =>
  node_dead l r T

theorem isClassN_dead (q : QBytes) (h : isClassN q) : DeadAddr NodeDec q := by
  rcases h with ⟨l, r, rfl⟩
  exact qNodeAddress_dead l r

/-- Class `L` (`66` queries/call in `verify_unobserved`): dead for `NodeDec` whenever
`LabelDead payload` holds (`payload[31] < 160 ∨ 200 ≤ payload[31]`). -/
theorem qSaltedLeafAddress_dead (tag : QByte) (payload : QBytes) (salt : State)
    (h32 : 32 ≤ payload.length) (h480 : payload.length ≤ 480) (hlab : LabelDead payload) :
    DeadAddr NodeDec (qSaltedLeafAddress tag payload salt) := fun T =>
  leaf_dead tag payload salt h32 h480 hlab T

/-! ## 3. Counted-Bound Combinators (`OracleBoundedInCountRes`) -/

def isNonDead (q : QBytes) : Prop := ¬ DeadAddr NodeDec q

private theorem obicRes_congr {α β : Type} {liftVal : α → Hash → β}
    {f g : Hash → Result β} {B c : Nat} {P C : QBytes → Prop}
    (hfg : ∀ H, f H = g H) (hg : OracleBoundedInCountRes liftVal g B P C c) :
    OracleBoundedInCountRes liftVal f B P C c := by
  rcases hg with ⟨r, hr, heq⟩
  exact ⟨r, hr, fun H => (hfg H).trans (heq H)⟩

private theorem obiRes_to_obicRes_zero {α β : Type} {liftVal : α → Hash → β}
    {f : Hash → Result β} {B : Nat} {P C : QBytes → Prop}
    (hf : OracleBoundedInRes liftVal f B P) (hdisj : ∀ q, P q → ¬ C q) :
    OracleBoundedInCountRes liftVal f B P C 0 := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, obi_to_obic_zero hg hdisj, heq⟩

private theorem obiRes_to_obicRes_le {α β : Type} {liftVal : α → Hash → β}
    {f : Hash → Result β} {B : Nat} {P C : QBytes → Prop}
    (hf : OracleBoundedInRes liftVal f B P) :
    OracleBoundedInCountRes liftVal f B P C B := by
  rcases hf with ⟨g, hg, heq⟩
  exact ⟨g, obi_to_obic_le hg, heq⟩

private theorem obicRes_bind_const {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {r : Result α₁} {k : α₁ → Hash → Result β₂} {B c : Nat} {P C : QBytes → Prop}
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) B P C c) :
    OracleBoundedInCountRes lift2 (fun H => r >>= fun a => k a H) B P C c := by
  have h := obicRes_bind (lift1 := idLift α₁) (obicRes_const r P C) hk
  simpa only [Nat.zero_add] using h

private theorem obicRes_bind_id_sub {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂}
    {B1 B c1 c : Nat} {P C : QBytes → Prop}
    (hf : OracleBoundedInCountRes (idLift α₁) f B1 P C c1)
    (hB : B1 ≤ B) (hc : c1 ≤ c)
    (hk : ∀ a, OracleBoundedInCountRes lift2 (fun H => k a H) (B - B1) P C (c - c1)) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun a => k a H) B P C c := by
  have h := obicRes_bind hf hk
  rw [Nat.add_sub_cancel' hB, Nat.add_sub_cancel' hc] at h
  exact h

private theorem obicRes_bind_id_sub_post {α₁ α₂ β₂ : Type} {lift2 : α₂ → Hash → β₂}
    {f : Hash → Result α₁} {k : α₁ → Hash → Result β₂}
    {B1 B c1 c : Nat} {P C : QBytes → Prop} {Post : α₁ → Prop}
    (hf : OracleBoundedInCountRes (idLift α₁) f B1 P C c1)
    (hPost : ∀ H a, f H = ok a → Post a)
    (hB : B1 ≤ B) (hc : c1 ≤ c)
    (hk : ∀ a, Post a → OracleBoundedInCountRes lift2 (fun H => k a H) (B - B1) P C (c - c1)) :
    OracleBoundedInCountRes lift2 (fun H => f H >>= fun a => k a H) B P C c := by
  rcases hf with ⟨gf, ⟨pf, hfev, hfq, hfall, hfcnt⟩, hfeq⟩
  have hgf_eq : ∀ H, gf H = f H := fun H => by
    have := hfeq H; rw [resMap_id] at this; exact this.symm
  have hk_all : ∀ a, ∃ g : Hash → Result α₂,
      OracleBoundedInCount g (B - B1) P C (c - c1) ∧
      (Post a → ∀ H, k a H = resMap (fun x => lift2 x H) (g H)) := by
    intro a
    by_cases hpa : Post a
    · obtain ⟨g, hg, heq⟩ := hk a hpa
      exact ⟨g, hg, fun _ => heq⟩
    · exact ⟨fun _ => Result.div, obic_const Result.div P C |> fun h =>
        obic_mono h (Nat.zero_le _) (fun _ x => x) (fun _ x => x) (Nat.zero_le _),
        fun h => absurd h hpa⟩
  choose gk hgk hkeq using hk_all
  choose pk hkev hkq hkall hkcnt using hgk
  refine ⟨fun H => gf H >>= fun a => gk a H, ?_, ?_⟩
  · refine ⟨progBind pf (fun r => match r.match with
      | .ok a => pk a
      | .vis i _ => match i with | .fail e => .done (Result.fail e)
      | .div => .done Result.div), ?_, ?_, ?_, ?_⟩
    · intro H
      rw [evalProgram_progBind, hfev H]
      cases h : gf H with
      | ret a =>
        simp only [h, Result.match.ok, bind_tc_eq, bind_ok]
        exact hkev a H
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [h, he, Result.match.fail, evalProgram, bind_tc_eq, bind_fail]
      | div =>
        simp only [h, Result.match.div, evalProgram, bind_tc_eq, bind_div]
    · intro H
      rw [queries_progBind, hfev H]
      have h1 := hfq H
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]
        have h2 := hkq a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, queries]; omega
      | div =>
        simp only [Result.match.div, queries]; omega
    · intro H
      rw [progAllQueries_progBind, hfev H]
      refine ⟨hfall H, ?_⟩
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]
        exact hkall a H
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, progAllQueries]
      | div =>
        simp only [Result.match.div, progAllQueries]
    · intro H
      rw [progCountQueries_progBind, hfev H]
      have h1 := hfcnt H
      cases h : gf H with
      | ret a =>
        simp only [Result.match.ok]
        have h2 := hkcnt a H; omega
      | vis i k' =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k'
        rw [he]; simp only [Result.match.fail, progCountQueries]; omega
      | div =>
        simp only [Result.match.div, progCountQueries]; omega
  · intro H
    dsimp only
    rw [← hgf_eq H]
    cases h : gf H with
    | ret a =>
      have hfa : f H = ok a := (hgf_eq H).symm.trans h
      simp only [bind_tc_eq, bind_ok]
      exact hkeq a (hPost H a hfa) H
    | vis i k' =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k'
      rw [he]; simp only [bind_tc_eq, bind_fail, resMap]
    | div =>
      simp only [bind_tc_eq, bind_div, resMap]

private theorem obicRes_ite {α β : Type} {liftVal : α → Hash → β} {cond : Prop} [Decidable cond]
    {f g : Hash → Result β} {B c : Nat} {P C : QBytes → Prop}
    (hf : cond → OracleBoundedInCountRes liftVal f B P C c)
    (hg : ¬ cond → OracleBoundedInCountRes liftVal g B P C c) :
    OracleBoundedInCountRes liftVal (fun H => if cond then f H else g H) B P C c := by
  by_cases h : cond
  · simpa [if_pos h] using hf h
  · simpa [if_neg h] using hg h

/-! ## 4. Eliminating All 1,188 Class `N` Queries in `merged_merkle` -/

theorem merged_tree_loop_obic_nonDead (platform : I1.PlatformWord64)
    (proof : Slice U8) (root : Array U8 32#usize) (tree : Usize) :
    ∀ (rem : Nat) (iter : core.slice.iter.Iter U64)
      (idx : Array U32 22#usize) (val : Array (Array U8 32#usize) 22#usize) (d : Usize),
      iter.slice.len.val - iter.i ≤ rem →
      OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => verifier.candidate.one_tx.merged_tree_loop Asm.oracleDigest iter proof root tree H idx val d)
        (rem + 396) isMerkleQuery isNonDead rem := by
  intro rem
  induction rem with
  | zero =>
    intro iter idx val d hrem
    have hge : iter.slice.len.val ≤ iter.i := by omega
    have hbase : OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
        (fun H => do
          let i ← verifier.candidate.one_tx.format.slot_offset tree
          let i1 ← Aeneas.Std.lift (Std.Usize.wrapping_add tree 1#usize)
          let i2 ← verifier.candidate.one_tx.format.slot_offset i1
          let nodes ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
            { start := i, «end» := i2 }
          let cv ← multiproof.verify_counting_merged Asm.oracleDigest H root idx val d nodes
          verifier.candidate.merkle_verdict cv.1 nodes) 396 isMerkleQuery isNonDead 0 := by
      apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro _
      apply obicRes_bind_const; intro nodes
      refine obicRes_bind_id_sub
        (obicRes_mono
          (obiRes_to_obicRes_zero (verify_counting_merged_obi platform root idx val d nodes)
            (fun q hq hn => hn (isClassN_dead q hq)))
          (le_refl _) (fun _ h => Or.inr h) (fun _ h => h) (le_refl _))
        (by decide) (by decide) fun res => ?_
      exact obicRes_const _ _ _
    refine obicRes_congr (fun H => ?_) (obicRes_mono hbase (by omega) (fun _ h => h) (fun _ h => h) (le_refl _))
    unfold verifier.candidate.one_tx.merged_tree_loop
    rw [loop_step_4, merged_tree_loop_body_none Asm.oracleDigest proof root tree H iter hge idx val d]
    simp only [std_bind_assoc, bind_ok, res_bind_ok_right]
  | succ m ih =>
    intro iter idx val d hrem
    by_cases hlt : iter.i < iter.slice.len.val
    · obtain ⟨key, hnext⟩ := pv_slice_iter_next_lt iter hlt
      let iter1 : core.slice.iter.Iter U64 := { iter with i := iter.i + 1 }
      have hbody_ob :
          OracleBoundedInCountRes (idLift (ControlFlow (core.slice.iter.Iter U64 × Array U32 22#usize ×
              Array (Array U8 32#usize) 22#usize × Usize) (core.result.Result Unit verifier.Error)))
            (fun H => verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d)
            1 isMerkleQuery isNonDead 1 := by
        refine obicRes_congr (fun H => by
          unfold verifier.candidate.one_tx.merged_tree_loop.body
          rw [hnext, bind_ok]) ?_
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro s
        refine obicRes_bind_id_sub
          (obiRes_to_obicRes_le (obiRes_mono_P (batch_leaf_obi tree s) (fun _ h => Or.inl h)))
          (by decide) (by decide) fun leaf => ?_
        exact obicRes_const _ _ _
      have hbody_post : ∀ H cf,
          verifier.candidate.one_tx.merged_tree_loop.body Asm.oracleDigest proof root tree H iter idx val d = ok cf →
          match cf with
          | .done _ => True
          | .cont (iter', _, _, _) => iter' = iter1 := by
        intro H cf hbody
        unfold verifier.candidate.one_tx.merged_tree_loop.body at hbody
        rw [hnext, bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨index, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
        by_cases hd : d > 0#usize
        · rw [if_pos hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨i4, _, hbody⟩ := res_bind_eq_ok hbody
          by_cases heq : i4 = index
          · rw [if_pos heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨b, _, hbody⟩ := res_bind_eq_ok hbody
            cases b with
            | true => rw [if_pos rfl] at hbody; rw [(res_ok_inj hbody).symm]; trivial
            | false => rw [if_neg Bool.false_ne_true] at hbody; rw [(res_ok_inj hbody).symm]
          · rw [if_neg heq] at hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
            rw [(res_ok_inj hbody).symm]
        · rw [if_neg hd] at hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          obtain ⟨_, _, hbody⟩ := res_bind_eq_ok hbody
          rw [(res_ok_inj hbody).symm]
      refine obicRes_congr (fun H => by
        unfold verifier.candidate.one_tx.merged_tree_loop; rw [loop_step_4]) ?_
      refine obicRes_bind_id_sub_post hbody_ob hbody_post (by omega) (by omega) fun cf hcf => ?_
      cases cf with
      | done r =>
        exact obicRes_mono (obicRes_const (ok r) isMerkleQuery isNonDead)
          (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | cont tup =>
        rcases tup with ⟨iter', idx', val', d'⟩
        subst hcf
        exact obicRes_mono (ih iter1 idx' val' d' (by dsimp [iter1]; omega))
          (by omega) (fun _ h => h) (fun _ h => h) (by omega)
    · have hge : iter.slice.len.val ≤ iter.i := by omega
      exact obicRes_mono (ih iter idx val d (by omega))
        (by omega) (fun _ h => h) (fun _ h => h) (by omega)

theorem merged_tree_obic_nonDead (platform : I1.PlatformWord64)
    (proof : Slice U8) (keys : Array U64 22#usize) (root : Array U8 32#usize) (tree : Usize) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_tree Asm.oracleDigest proof keys root tree H)
      418 isMerkleQuery isNonDead 22 := by
  unfold verifier.candidate.one_tx.merged_tree
  dsimp +zeta +zetaHave only
  unfold SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  have hlen : (Slice.from keys.val (by scalar_tac)).len.val = 22 := by
    have hkv : keys.val.length = 22 := by simp
    simp [Slice.len, hkv]
  exact obicRes_mono (merged_tree_loop_obic_nonDead platform proof root tree 22
    ⟨Slice.from keys.val (by scalar_tac), 0⟩ _ _ 0#usize (by simp [hlen]))
    (by decide) (fun _ h => h) (fun _ h => h) (by decide)

theorem merged_merkle_obic_nonDead (platform : I1.PlatformWord64)
    (proof : Slice U8) (p : verifier.Prepared) (folded_root : Array U8 32#usize) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.merged_merkle Asm.oracleDigest proof p folded_root H)
      1254 isMerkleQuery isNonDead 66 := by
  unfold verifier.candidate.one_tx.merged_merkle
  apply obicRes_bind_const; intro keys
  apply obicRes_bind_const; intro a
  refine obicRes_bind_id_sub (merged_tree_obic_nonDead platform proof keys a 0#usize)
    (by decide) (by decide) fun r => ?_
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    apply obicRes_bind_const; intro a1
    refine obicRes_bind_id_sub (merged_tree_obic_nonDead platform proof keys a1 1#usize)
      (by decide) (by decide) fun r1 => ?_
    apply obicRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      apply obicRes_bind_const; intro keys1
      exact obicRes_mono (merged_tree_obic_nonDead platform proof keys1 folded_root 2#usize)
        (by decide) (fun _ h => h) (fun _ h => h) (by decide)

/-! ## 5. Unconditional Counted Non-Dead Bounds (`≤ 202` in verify, `≤ 338` in postBytes) -/

theorem verify_hooked_obic_nonDead (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hook : verifier.candidate.one_tx.Hook) :
    OracleBoundedInCountRes (idLift (core.result.Result Unit verifier.Error))
      (fun H => verifier.candidate.one_tx.verify_hooked Asm.oracleDigest pub proof H hook)
      1390 (PostQueryClass pub proof) isNonDead 202 := by
  unfold verifier.candidate.one_tx.verify_hooked
  apply obicRes_bind_const; intro r
  apply obicRes_bind_const; intro cf
  cases cf with
  | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
  | Continue _ =>
    apply obicRes_bind_const; intro r1
    apply obicRes_bind_const; intro cf1
    cases cf1 with
    | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
    | Continue _ =>
      apply obicRes_bind_const; intro _
      dsimp +zeta +zetaHave only
      refine obicRes_bind_id_sub
        (obiRes_to_obicRes_le (obiRes_mono_P (prepare_packed_obi platform pub proof hook _)
          (fun _ h => packQueryClass_to_postQueryClass h)))
        (by decide) (by decide) fun pr2 => ?_
      rcases pr2 with ⟨r2, g1⟩
      apply obicRes_bind_const; intro cf2
      cases cf2 with
      | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
      | Continue val =>
        apply obicRes_bind_const; intro _
        apply obicRes_bind_const; intro r3
        apply obicRes_bind_const; intro cf3
        cases cf3 with
        | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
        | Continue val1 =>
          apply obicRes_bind_const; intro _
          apply obicRes_bind_const; intro _
          apply obicRes_bind_const; intro openings
          apply obicRes_bind_const; intro r4
          apply obicRes_bind_const; intro cf4
          cases cf4 with
          | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
          | Continue val2 =>
            apply obicRes_bind_const; intro b
            apply obicRes_ite
            · intro _; exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
            · intro _
              apply obicRes_bind_const; intro r5
              apply obicRes_bind_const; intro cf5
              cases cf5 with
              | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
              | Continue v =>
                apply obicRes_bind_const; intro _
                apply obicRes_bind_const; intro r6
                apply obicRes_bind_const; intro cf6
                cases cf6 with
                | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                | Continue val3 =>
                  apply obicRes_bind_const; intro _
                  apply obicRes_bind_const; intro r7
                  apply obicRes_bind_const; intro cf7
                  cases cf7 with
                  | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                  | Continue val4 =>
                    apply obicRes_bind_const; intro _
                    apply obicRes_bind_const; intro _
                    apply obicRes_bind_const; intro s
                    refine obicRes_bind_id_sub
                      (obiRes_to_obicRes_le (obiRes_mono_P
                        (final_sumcheck_checks_obi platform val v.final_message val4 val2.rhs2 val1 s hook)
                        (fun _ h => packQueryClass_to_postQueryClass (isFinalSumcheckQuery_to_packClass h))))
                      (by decide) (by decide) fun r8 => ?_
                    apply obicRes_bind_const; intro cf8
                    cases cf8 with
                    | Break _ => exact obicRes_mono (obicRes_const _ _ _) (Nat.zero_le _) (fun _ h => h) (fun _ h => h) (Nat.zero_le _)
                    | Continue _ =>
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro _
                      apply obicRes_bind_const; intro folded_root
                      refine obicRes_bind_id_sub
                        (obicRes_mono (merged_merkle_obic_nonDead platform proof val folded_root)
                          (le_refl _) (fun _ h => isMerkleQuery_to_postClass h) (fun _ h => h) (le_refl _))
                        (by decide) (by decide) fun r10 => ?_
                      exact obicRes_const _ _ _

theorem one_tx_verify_unobserved_obic_nonDead
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) :
    OracleBoundedInCount
      (fun H => verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub proof H)
      1390 (PostQueryClass pub proof) isNonDead 202 := by
  rw [← obicRes_iff_obic]
  unfold ProverAspis.verifier.candidate.one_tx.verify_unobserved
  exact verify_hooked_obic_nonDead platformWord_holds pub proof
    ProverAspis.verifier.candidate.one_tx.Hook.NONE


end AspisRRPageOut2QClass

#check @AspisRRPageOut2QClass.qNodeAddress_dead
#check @AspisRRPageOut2QClass.qSaltedLeafAddress_dead
#check @AspisRRPageOut2QClass.one_tx_verify_unobserved_obic_nonDead
#print axioms AspisRRPageOut2QClass.qNodeAddress_dead
#print axioms AspisRRPageOut2QClass.qSaltedLeafAddress_dead
#print axioms AspisRRPageOut2QClass.one_tx_verify_unobserved_obic_nonDead
