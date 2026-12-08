import Pin3FoldTarget
import Pin3RedoCompose

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Con
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Pin3Redo

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Wrap an `FnMut` instance so every call ignores its state argument and invokes `inst.call_mut`
    on the fixed capture `compose`. -/
def constComposeInst {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F) :
    core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error) :=
  { FnOnceInst := { call_once := fun _ arg => inst.FnOnceInst.call_once compose arg }
    call_mut := fun _ arg => inst.call_mut compose arg }

theorem compose_spec_constCompose {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (h : ComposeSpecAt inst compose evalCompose) :
    ComposeSpec (constComposeInst inst compose) evalCompose := by
  intro _ claims pt cclaims cpt
  have cclaims' : ∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]! := by
    intro k hk l hl
    have hk' : k < claims.val.length := by rw [claims.property]; exact hk
    have hl' : l < (claims.val[k]'hk').val.length := by rw [(claims.val[k]'hk').property]; exact hl
    have hc := cclaims k hk l hl
    simp only [getElem!_def, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem?_eq_getElem hl'] at hc ⊢
    exact hc
  have cpt' : ∀ c < 10, CanonQM31 pt.val[c]! := by
    intro c hc
    have hc' : c < pt.val.length := by rw [pt.property]; exact hc
    have h1 := cpt c hc
    simp only [getElem!_def, List.getElem?_eq_getElem hc', Option.getD_some] at h1 ⊢
    exact h1
  obtain ⟨val, hcall, cval, eval⟩ := h claims pt cclaims' cpt'
  refine ⟨val, compose, hcall, cval, ?_⟩
  rw [eval]
  congr 1
  · funext k l
    have hk' : k.val < claims.val.length := by rw [claims.property]; exact k.isLt
    have hl' : l.val < (claims.val[k.val]'hk').val.length := by rw [(claims.val[k.val]'hk').property]; exact l.isLt
    simp only [getElem!_def, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem?_eq_getElem hl']
  · funext c
    have hc' : c.val < pt.val.length := by rw [pt.property]; exact c.isLt
    simp only [getElem!_def, List.getElem?_eq_getElem hc', Option.getD_some]

private lemma usize_wrapping_add_one_of_lt (a b : Usize) (hlt : a.val < b.val) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  have hb : b.val < 2 ^ UScalarTy.Usize.numBits := b.hBounds
  exact Nat.mod_eq_of_lt (by change a.val + 1 < 2 ^ UScalarTy.Usize.numBits; omega)

private lemma folded_sample_sum_loop_eq_const {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (round remaining : U32) (half flips : Usize) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize)
      (value : aspis_core.field.QM31) (assignment : Usize),
      half.val - assignment.val = n →
      ∀ res,
        host_sumcheck.folded_sample_sum_loop (constComposeInst inst compose)
          plain absorbed columns point round remaining half flips compose value assignment = ok res →
        host_sumcheck.folded_sample_sum_loop inst
          plain absorbed columns point round remaining half flips compose value assignment = ok res ∧
          res.2.2 = compose := by
  intro n
  induction n with
  | zero =>
    intro point value assignment hn res h
    have hge : ¬ assignment < half := by
      intro hlt; change assignment.val < half.val at hlt; omega
    unfold host_sumcheck.folded_sample_sum_loop at h ⊢
    unfold loop at h ⊢
    unfold host_sumcheck.folded_sample_sum_loop.body at h ⊢
    simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok] at h ⊢
    have he := Result.ok_injective h
    subst he
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro point value assignment hn res h
    have hlt : assignment < half := by
      change assignment.val < half.val; omega
    unfold host_sumcheck.folded_sample_sum_loop at h ⊢
    unfold loop at h
    obtain ⟨cf0, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold host_sumcheck.folded_sample_sum_loop.body at hbody
    simp only [hlt, ↓reduceIte, bind_tc_eq] at hbody
    obtain ⟨pt1, hpt1, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨claims, hclaims, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨⟨r, c1⟩, hcall, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hcall' : inst.call_mut compose (claims, pt1) = ok (r, c1) := hcall
    have hc1 : c1 = compose := hpres (claims, pt1) r c1 hcall'
    subst c1
    obtain ⟨cf, hcf, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hbody_inst : host_sumcheck.folded_sample_sum_loop.body inst plain absorbed columns
        round remaining half flips point compose value assignment = ok cf0 := by
      unfold host_sumcheck.folded_sample_sum_loop.body
      simp only [hlt, ↓reduceIte, bind_tc_eq, hpt1, hclaims, hcall', bind_ok]
      show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok cf0
      rw [hcf, bind_ok]
      exact hbody
    cases cf with
    | Continue val =>
      obtain ⟨v1, hv1, hbody⟩ := I1.bind_returns _ _ _ hbody
      simp only [lift, bind_ok] at hbody
      have he := Result.ok_injective hbody
      subst cf0
      have ha1 : (Usize.wrapping_add assignment 1#usize).val = assignment.val + 1 :=
        usize_wrapping_add_one_of_lt assignment half hlt
      obtain ⟨hrec, hres_c⟩ := ih pt1 v1 (Usize.wrapping_add assignment 1#usize) (by omega) res h
      exact ⟨loop_cont_step _ _ _ _ hbody_inst hrec, hres_c⟩
    | Break residual =>
      obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have he2 := Result.ok_injective h
      subst res
      exact ⟨loop_done_step _ _ _ hbody_inst, rfl⟩

private lemma folded_round_values_loop_eq_const {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (round remaining : U32) (half flips : Usize) (flip_sample : Bool) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize)
      (values : Array aspis_core.field.QM31 28#usize) (sample : U32),
      28 - sample.val = n →
      ∀ res,
        host_sumcheck.folded_round_values_loop (constComposeInst inst compose)
          tables columns point round compose remaining half flips flip_sample values sample = ok res →
        host_sumcheck.folded_round_values_loop inst
          tables columns point round compose remaining half flips flip_sample values sample = ok res ∧
          res.2.2 = compose := by
  intro n
  induction n with
  | zero =>
    intro point values sample hn res h
    have hge : ¬ sample < 28#u32 := by
      intro hlt; change sample.val < 28 at hlt; omega
    unfold host_sumcheck.folded_round_values_loop at h ⊢
    unfold loop at h ⊢
    unfold host_sumcheck.folded_round_values_loop.body at h ⊢
    simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok] at h ⊢
    have he := Result.ok_injective h
    subst he
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro point values sample hn res h
    have hlt : sample < 28#u32 := by
      change sample.val < 28; omega
    unfold host_sumcheck.folded_round_values_loop at h ⊢
    unfold loop at h
    obtain ⟨cf0, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold host_sumcheck.folded_round_values_loop.body at hbody
    simp only [hlt, ↓reduceIte, bind_tc_eq] at hbody
    obtain ⟨c, hc, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨q, hq, hbody⟩ := I1.bind_returns _ _ _ hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨pt1, hpt1, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨plain, hplain, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨absorbed, habs, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨⟨r, pt2, c1⟩, hsum, hbody⟩ := I1.bind_returns _ _ _ hbody
    have ⟨hsum', hc1⟩ := folded_sample_sum_loop_eq_const inst compose hpres
      (alloc.vec.Vec.deref plain) (alloc.vec.Vec.deref absorbed) columns round remaining half flips
      (half.val - (0#usize).val) pt1 aspis_core.field.QM31.ZERO 0#usize rfl (r, pt2, c1) hsum
    change c1 = compose at hc1
    subst c1
    obtain ⟨cf, hcf, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hbody_inst : host_sumcheck.folded_round_values_loop.body inst tables columns
        round remaining half flips flip_sample point compose values sample = ok cf0 := by
      unfold host_sumcheck.folded_round_values_loop.body
      simp only [hlt, ↓reduceIte, bind_tc_eq, hc, hq, lift, hpt1, hplain, habs, bind_ok]
      rw [show host_sumcheck.folded_sample_sum inst (alloc.vec.Vec.deref plain) (alloc.vec.Vec.deref absorbed)
          columns pt1 round remaining half flips compose = ok (r, pt2, compose) from hsum', bind_ok]
      show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok cf0
      rw [hcf, bind_ok]
      exact hbody
    cases cf with
    | Continue val =>
      simp only [lift, bind_ok] at hbody
      obtain ⟨a, ha, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have hs1 : (U32.wrapping_add sample 1#u32).val = sample.val + 1 :=
        u32_wrapping_add_val sample 1#u32 (by change sample.val + 1 < 4294967296; omega)
      obtain ⟨hrec, hres_c⟩ := ih pt2 a (U32.wrapping_add sample 1#u32) (by omega) res h
      exact ⟨loop_cont_step _ _ _ _ hbody_inst hrec, hres_c⟩
    | Break residual =>
      obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have he2 := Result.ok_injective h
      subst res
      exact ⟨loop_done_step _ _ _ hbody_inst, rfl⟩

private lemma prove_folded_round_eq_const {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32)
    (res : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      (r1_wire.SemanticTranscript H) × (alloc.vec.Vec U8) ×
      host_sumcheck.Folded × (Array aspis_core.field.QM31 10#usize) × F)
    (h : host_sumcheck.prove_folded_round digest (constComposeInst inst compose)
      transcript output tables columns point running round compose = ok res) :
    host_sumcheck.prove_folded_round digest inst
      transcript output tables columns point running round compose = ok res ∧
      res.2.2.2.2.2 = compose := by
  unfold host_sumcheck.prove_folded_round at h ⊢
  obtain ⟨⟨r, pt1, c1⟩, hrv, h⟩ := I1.bind_returns _ _ _ h
  have hrv_eq : host_sumcheck.folded_round_values inst tables columns point round compose = ok (r, pt1, c1) ∧
      c1 = compose := by
    unfold host_sumcheck.folded_round_values at hrv ⊢
    simp only [lift, bind_ok] at hrv ⊢
    obtain ⟨flips, hflips, hrv⟩ := I1.bind_returns _ _ _ hrv
    rw [hflips, bind_ok]
    obtain ⟨flips1, hflips1, hrv⟩ := I1.bind_returns _ _ _ hrv
    rw [hflips1, bind_ok]
    obtain ⟨flip_s, hfs, hrv⟩ := I1.bind_returns _ _ _ hrv
    rw [hfs, bind_ok]
    exact folded_round_values_loop_eq_const inst compose hpres tables columns round
      (U32.wrapping_sub 9#u32 round) (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round))
      flips1 flip_s (28 - (0#u32).val) point (Array.repeat 28#usize aspis_core.field.QM31.ZERO) 0#u32 rfl (r, pt1, c1) hrv
  rcases hrv_eq with ⟨hrv', hc1⟩
  subst c1
  rw [hrv', bind_ok]
  show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok res ∧ _
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rw [hcf, bind_ok]
  cases cf with
  | Continue val =>
    dsimp only at h ⊢
    obtain ⟨⟨r1, t1, o1, pt2⟩, hfin, h⟩ := I1.bind_returns _ _ _ h
    rw [hfin, bind_ok]
    show (do let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1; _) = ok res ∧ _
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rw [hcf1, bind_ok]
    cases cf1 with
    | Continue val1 =>
      dsimp only at h ⊢
      by_cases hr9 : round < 9#u32
      · simp only [hr9, ↓reduceIte, lift, bind_ok] at h ⊢
        obtain ⟨q, hq, h⟩ := I1.bind_returns _ _ _ h
        rw [hq, bind_ok]
        obtain ⟨tab1, htab1, h⟩ := I1.bind_returns _ _ _ h
        rw [htab1, bind_ok]
        have he := Result.ok_injective h
        subst res
        exact ⟨rfl, rfl⟩
      · simp only [hr9, ↓reduceIte] at h ⊢
        have he := Result.ok_injective h
        subst res
        exact ⟨rfl, rfl⟩
    | Break residual =>
      dsimp only at h ⊢
      obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      rw [hr2, bind_ok]
      have he := Result.ok_injective h
      subst res
      exact ⟨rfl, rfl⟩
  | Break residual =>
    dsimp only at h ⊢
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    rw [hr1, bind_ok]
    have he := Result.ok_injective h
    subst res
    exact ⟨rfl, rfl⟩

private lemma prove_sumcheck_folded_full_loop_eq_const {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    ∀ (n : Nat) (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
      (tables : host_sumcheck.Folded) (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31) (round : U32),
      10 - round.val = n →
      ∀ res,
        host_sumcheck.prove_sumcheck_folded_full_loop digest (constComposeInst inst compose)
          transcript output columns compose tables point running round = ok res →
        host_sumcheck.prove_sumcheck_folded_full_loop digest inst
          transcript output columns compose tables point running round = ok res := by
  intro n
  induction n with
  | zero =>
    intro transcript output tables point running round hn res h
    have hge : ¬ round < 10#u32 := by
      intro hlt; change round.val < 10 at hlt; omega
    unfold host_sumcheck.prove_sumcheck_folded_full_loop at h ⊢
    unfold loop at h
    obtain ⟨cf0, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hbody
    simp only [hge, ↓reduceIte, bind_tc_eq] at hbody
    obtain ⟨r, hr, hbody⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨cf, hcf, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hbody_inst : host_sumcheck.prove_sumcheck_folded_full_loop.body digest inst columns
        transcript output compose tables point running round = ok cf0 ∧ ∃ z, cf0 = .done z := by
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
      simp only [hge, ↓reduceIte, bind_tc_eq, hr, hcf, bind_ok]
      cases cf with
      | Continue val =>
        dsimp only at hbody ⊢
        obtain ⟨⟨r1, c1⟩, hcall, hbody⟩ := I1.bind_returns _ _ _ hbody
        have hcall' : inst.call_mut compose (val, point) = ok (r1, c1) := hcall
        rw [hcall', bind_ok]
        refine ⟨hbody, ?_⟩
        obtain ⟨cf1, hcf1, hbody⟩ := I1.bind_returns _ _ _ hbody
        cases cf1 with
        | Continue val1 =>
          obtain ⟨b, hb, hbody⟩ := I1.bind_returns _ _ _ hbody
          cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at hbody; exact ⟨_, (Result.ok_injective hbody).symm⟩)
        | Break residual =>
          obtain ⟨r2, hr2, hbody⟩ := I1.bind_returns _ _ _ hbody
          exact ⟨_, (Result.ok_injective hbody).symm⟩
      | Break residual =>
        dsimp only at hbody ⊢
        refine ⟨hbody, ?_⟩
        obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
        exact ⟨_, (Result.ok_injective hbody).symm⟩
    rcases hbody_inst with ⟨hbody_inst, z, rfl⟩
    have he := Result.ok_injective h
    subst res
    exact loop_done_step _ _ _ hbody_inst
  | succ m ih =>
    intro transcript output tables point running round hn res h
    have hlt : round < 10#u32 := by
      change round.val < 10; omega
    unfold host_sumcheck.prove_sumcheck_folded_full_loop at h ⊢
    unfold loop at h
    obtain ⟨cf0, hbody, h⟩ := I1.bind_returns _ _ _ h
    unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hbody
    simp only [hlt, ↓reduceIte, bind_tc_eq] at hbody
    obtain ⟨⟨r, t1, o1, tab1, pt1, c1⟩, hstep, hbody⟩ := I1.bind_returns _ _ _ hbody
    have ⟨hstep', hc1⟩ := prove_folded_round_eq_const digest inst compose hpres
      transcript output tables columns point running round (r, t1, o1, tab1, pt1, c1) hstep
    change c1 = compose at hc1
    subst c1
    obtain ⟨cf, hcf, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hbody_inst : host_sumcheck.prove_sumcheck_folded_full_loop.body digest inst columns
        transcript output compose tables point running round = ok cf0 := by
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
      simp only [hlt, ↓reduceIte, bind_tc_eq, hstep', bind_ok]
      show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) = ok cf0
      rw [hcf, bind_ok]
      exact hbody
    cases cf with
    | Continue val =>
      simp only [lift, bind_ok] at hbody
      have he := Result.ok_injective hbody
      subst cf0
      have hr1 : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
        u32_wrapping_add_val round 1#u32 (by change round.val + 1 < 4294967296; omega)
      exact loop_cont_step _ _ _ _ hbody_inst
        (ih t1 o1 tab1 pt1 val (U32.wrapping_add round 1#u32) (by omega) res h)
    | Break residual =>
      obtain ⟨r1, hr1, hbody⟩ := I1.bind_returns _ _ _ hbody
      have he := Result.ok_injective hbody
      subst cf0
      have he2 := Result.ok_injective h
      subst res
      exact loop_done_step _ _ _ hbody_inst

/-- `host_sumcheck.prove_sumcheck_folded` with `constComposeInst inst compose` returning `ok res`
    implies the real `inst` returns the exact same `ok res`, provided `inst.call_mut compose`
    always preserves `compose`. -/
theorem prove_sumcheck_folded_of_constCompose {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (res : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31) r1_wire.Error) ×
      (r1_wire.SemanticTranscript H) × (alloc.vec.Vec U8))
    (h : host_sumcheck.prove_sumcheck_folded digest (constComposeInst inst compose)
      transcript output initial_claim columns compose = ok res) :
    host_sumcheck.prove_sumcheck_folded digest inst
      transcript output initial_claim columns compose = ok res := by
  unfold host_sumcheck.prove_sumcheck_folded at h ⊢
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  rw [hb, bind_ok]
  cases b with
  | false =>
    simpa only [Bool.false_eq_true, ↓reduceIte] using h
  | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨fullRes, hfull, h⟩ := I1.bind_returns _ _ _ h
    have hfull' : host_sumcheck.prove_sumcheck_folded_full digest inst
        transcript output initial_claim columns compose = ok fullRes := by
      unfold host_sumcheck.prove_sumcheck_folded_full at hfull ⊢
      obtain ⟨tables, htables, hfull⟩ := I1.bind_returns _ _ _ hfull
      rw [htables, bind_ok]
      exact prove_sumcheck_folded_full_loop_eq_const digest inst compose hpres columns
        10 transcript output tables (Array.repeat 10#usize aspis_core.field.QM31.ZERO)
        initial_claim 0#u32 rfl fullRes hfull
    rw [hfull', bind_ok]
    exact h

/-- `Pin3Fold.prove_sumcheck_folded_complete` stated directly for fixed-capture `ComposeSpecAt`
    instead of universal `ComposeSpec`. -/
theorem prove_sumcheck_folded_complete_at
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (compose : F)
    (hpres : ∀ arg r f', inst.call_mut compose arg = ok (r, f') → f' = compose)
    (hcompose : ComposeSpecAt inst compose evalCompose)
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hpc : PointClaimsSpec columns)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) (cclaim : CanonQM31 initial_claim)
    (eclaim : absQM31 initial_claim =
      (roundPoly (fun _ => 0) 0).eval 0 + (roundPoly (fun _ => 0) 0).eval 1)
    (hhon : FoldedSumcheckHonest digest roundPoly 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0)) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded digest inst transcript output initial_claim columns compose =
        ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧
      CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i < 10, (if i < 9 then base i else absQM31 pointF.val[9]!) = absQM31 pointF.val[i]!) ∧
        absQM31 runningF = (roundPoly base 9).eval (absQM31 pointF.val[9]!) := by
  have ccols' : ∀ l < 29, ∀ x ∈ (@getElem! (List (alloc.vec.Vec aspis_core.field.QM31)) Nat _ _ _ _ columns.val l).val, CanonQM31 x := by
    intro l hl
    have hl' : l < columns.val.length := by rw [columns.property]; exact hl
    have h1 := ccols l hl
    simp only [getElem!_def, List.getElem?_eq_getElem hl', Option.getD_some] at h1 ⊢
    exact h1
  obtain ⟨pF, rF, tF, oF, hres, cpF, crF, base, hbase, heval⟩ :=
    Pin3Fold.prove_sumcheck_folded_complete digest (constComposeInst inst compose)
      evalCompose (compose_spec_constCompose inst compose evalCompose hcompose)
      hpoly columns hcols ccols' hpc roundPoly hrp
      transcript output initial_claim cclaim compose eclaim hhon
  refine ⟨pF, rF, tF, oF,
    prove_sumcheck_folded_of_constCompose digest inst compose hpres
      transcript output initial_claim columns (.Ok (pF, rF), tF, oF) hres,
    cpF, crF, base, ?_, ?_⟩
  · intro i hi
    have h9 : 9 < pF.val.length := by have h := pF.property; change pF.val.length = 10 at h; omega
    have hi' : i < pF.val.length := by have h := pF.property; change pF.val.length = 10 at h; omega
    have h1 := hbase i hi
    simp only [getElem!_def, List.getElem?_eq_getElem h9, List.getElem?_eq_getElem hi', Option.getD_some] at h1 ⊢
    exact h1
  · have h9 : 9 < pF.val.length := by have h := pF.property; change pF.val.length = 10 at h; omega
    simp only [getElem!_def, List.getElem?_eq_getElem h9, Option.getD_some] at heval ⊢
    exact heval

/-- The real host `closure_3` always preserves its captured 4-tuple `(self, c, eta, coefficients)`
    on any returning `call_mut` (both `Ok` and `Err`). -/
theorem host_closure_3_preserves_capture
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (capture : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (arg : (Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
    (r : core.result.Result aspis_core.field.QM31 r1_wire.Error)
    (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (h : (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit).call_mut
      capture arg = ok (r, captureOut)) :
    captureOut = capture := by
  rcases capture with ⟨self, c, eta, coefficients⟩
  rcases arg with ⟨claims, point⟩
  cases r with
  | Ok out =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ecap⟩ :=
      I3.host_oracle_calls digest fn commit self c eta coefficients claims point out captureOut h
    exact ecap
  | Err e =>
    unfold host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error at h
    dsimp only at h
    unfold host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut at h
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    cases r1 with
    | Err e1 =>
      simp only [core.result.Result.map_err,
        host_semantic.build_with_helper_mode.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    | Ok terminal =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_eq, bind_ok] at h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h

#print axioms compose_spec_constCompose
#print axioms prove_sumcheck_folded_of_constCompose
#print axioms prove_sumcheck_folded_complete_at
#print axioms host_closure_3_preserves_capture
end Pin3Con
