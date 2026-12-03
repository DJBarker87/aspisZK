import Pin3FoldProveFull
import Pin3RedoPolyOps
import Pin3RedoPointClaims
import Pin3RedoCompose
import Pin3RedoRoundPoly
import CompilerRowWire27cm

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

noncomputable section
open scoped BigOperators
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Loop state of `host_sumcheck.prove_sumcheck_folded_full_loop`. -/
abbrev FoldLoopState (H F : Type) : Type :=
  (r1_wire.SemanticTranscript H) × (alloc.vec.Vec U8) × F × host_sumcheck.Folded ×
    (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31 × U32

/-- One `cont` step of `host_sumcheck.prove_sumcheck_folded_full_loop.body`. -/
def FoldStep {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (x y : FoldLoopState H F) : Prop :=
  host_sumcheck.prove_sumcheck_folded_full_loop.body digest inst columns
    x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = ok (.cont y)

/-- Check-site non-firing property at a folded sumcheck loop state `x`:
    for `round < 10`, `Boundary round` does not fire; for `¬ round < 10`, `Terminal` does not fire. -/
def FoldNoFire {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (x : FoldLoopState H F) : Prop :=
  (x.2.2.2.2.2.2.val < 10 →
    ∀ (values : Array aspis_core.field.QM31 28#usize)
      (pointOut : Array aspis_core.field.QM31 10#usize)
      (composeOut : F)
      (poly : Array aspis_core.field.QM31 28#usize) (q : aspis_core.field.QM31),
      host_sumcheck.folded_round_values inst x.2.2.2.1 columns x.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 =
        ok (.Ok values, pointOut, composeOut) →
      host_sumcheck.interpolate values = ok poly →
      aspis_core.state_only_sumcheck.state_only_boundary_sum poly = ok q →
      q = x.2.2.2.2.2.1 ∧
        core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q x.2.2.2.2.2.1 = ok false) ∧
  (¬ x.2.2.2.2.2.2.val < 10 →
    ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
      (out : aspis_core.field.QM31) (composeOut : F),
      host_semantic.point_claims columns x.2.2.2.2.1 = ok (.Ok claims) →
      inst.call_mut x.2.2.1 (claims, x.2.2.2.2.1) = ok (.Ok out, composeOut) →
      host_sumcheck.prove_sumcheck_folded_full_loop.body digest inst columns
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 =
        ok (.done (.Ok (x.2.2.2.2.1, x.2.2.2.2.2.1), x.1, x.2.1, composeOut)))

section FoldNoFireInternal
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private lemma loop_inv_nf {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : loop body x = ok y) :
    (∃ x', body x = ok (.cont x') ∧ loop body x' = ok y) ∨ body x = ok (.done y) := by
  unfold loop at h
  obtain ⟨cf, hb, h⟩ := I1.bind_returns _ _ _ h
  cases cf with
  | cont x' =>
    simp only [bind_tc_eq, bind_ok] at h
    exact Or.inl ⟨x', hb, h⟩
  | done b =>
    simp only [bind_tc_eq, bind_ok] at h
    have e := Result.ok_injective h
    subst e
    exact Or.inr hb

private lemma u32_cast_usize_val_nf (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, ← UScalar.size_def]
  have hs := usize_size_ge
  have hx : x.val < 4294967296 := x.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private lemma array_update_spec_nf {n : Usize} (a : Array aspis_core.field.QM31 n) (i : Usize)
    (v : aspis_core.field.QM31) (a' : Array aspis_core.field.QM31 n)
    (hi : i.val < n.val) (hupd : Array.update a i v = ok a') :
    ∀ j < n.val, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hspec : ∃ b, Array.update a i v = ok b ∧ b.val = a.val.set i.val v := by
    simp [Array.update, List.getElem?_eq_getElem hlen]
  obtain ⟨b, hb, hval⟩ := hspec
  rw [hb] at hupd
  have e := Result.ok_injective hupd
  subst e
  intro j hj
  have hj' : j < a.val.length := by rw [a.property]; exact hj
  rw [hval]
  by_cases hji : j = i.val
  · subst hji
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
      List.getElem?_eq_getElem hj', hji]

private lemma array_index_val_nf {n : Usize} (a : Array aspis_core.field.QM31 n) (i : Usize)
    (x : aspis_core.field.QM31) (hi : i.val < n.val) (hidx : Array.index_usize a i = ok x) :
    x = a.val[i.val]! := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hspec : Array.index_usize a i = ok a.val[i.val]! := by
    simp [Array.index_usize, List.getElem?_eq_getElem hlen, List.getElem!_eq_getElem?_getD]
  rw [hspec] at hidx
  exact (Result.ok_injective hidx).symm

private lemma qm31_ne_canon_false_nf (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (heq : absQM31 a = absQM31 b) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let eqb ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok !eqb) = ok false
  rw [qm31_eq_canon_spec a b ca cb, decide_eq_true heq]
  simp only [bind_ok, Bool.not_true]

private lemma qm31_from_m31_nf (s : U32) (hs : CanonM31 s) :
    ∃ c q, aspis_core.field.CM31.from_m31 s = ok c ∧
      aspis_core.field.QM31.from_cm31 c = ok q ∧
      CanonQM31 q ∧ absQM31 q = (s.val : QM31Exact) := by
  refine ⟨{ a := s, b := aspis_core.field.M31.ZERO },
    { c0 := { a := s, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO },
    by unfold aspis_core.field.CM31.from_m31; rfl,
    by unfold aspis_core.field.QM31.from_cm31; rfl, ?_, ?_⟩
  · have hz : CanonM31 aspis_core.field.M31.ZERO := by
      unfold CanonM31 M31P aspis_core.field.M31.ZERO; decide
    have hzc : CanonCM31 aspis_core.field.CM31.ZERO := by
      unfold aspis_core.field.CM31.ZERO CanonCM31 CanonM31 M31P; decide
    exact ⟨⟨hs, hz⟩, hzc⟩
  · have hcm : (s.val : CM31Exact) = ⟨absM31 s, 0⟩ := by ext <;> simp [absM31]
    have h0m : absM31 aspis_core.field.M31.ZERO = 0 := by unfold absM31 aspis_core.field.M31.ZERO; rfl
    have h0c : absCM31 aspis_core.field.CM31.ZERO = 0 := by unfold aspis_core.field.CM31.ZERO; ext <;> rfl
    have hq_nat : (s.val : QM31Exact) = ⟨(s.val : CM31Exact), 0⟩ := by ext <;> simp
    rw [hq_nat, hcm]
    ext
    · rfl
    · exact h0m
    · exact congrArg QuadraticAlgebra.re h0c
    · exact congrArg QuadraticAlgebra.im h0c

private lemma evalF_ext_nf
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (z1 z2 : Nat → QM31Exact) (hz : ∀ k < 10, z1 k = z2 k) :
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z1 k))
      (fun idx => z1 idx.val) =
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z2 k))
      (fun idx => z2 idx.val) := by
  have hcarry : ∀ d ≤ 10, succCarry 10 z1 d = succCarry 10 z2 d := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih => intro hd; unfold succCarry; rw [hz (10 - 1 - d) (by omega), ih (by omega)]
  refine congrArg₂ evalCompose ?_ ?_
  · funext k l
    apply mle_congr
    intro m hm
    unfold stmtPoint
    fin_cases k
    · exact hz m hm
    · unfold succPoint; simp only [hm, ↓reduceIte, hz m hm, hcarry (10 - 1 - m) (by omega)]
    · unfold absorbedPoint
      by_cases h67 : m = 6 ∨ m = 7 <;> simp only [h67, ↓reduceIte, hz m hm]
  · funext idx; exact hz idx.val idx.isLt

private lemma roundPoly_step_boundary_nf
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact}
    {roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact}
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (cs : Nat → QM31Exact) (r : Nat) (hr : r < 9) (c : QM31Exact) :
    (roundPoly (Function.update cs r c) (r + 1)).eval 0 +
      (roundPoly (Function.update cs r c) (r + 1)).eval 1 =
      (roundPoly cs r).eval c := by
  let F : (Nat → QM31Exact) → QM31Exact := fun z =>
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z k))
      (fun idx => z idx.val)
  have hF_ext : ∀ z1 z2 : Nat → QM31Exact, (∀ k < 10, z1 k = z2 k) → F z1 = F z2 :=
    evalF_ext_nf columns evalCompose
  rw [hrp.eval_eq _ _ 0 (by omega), hrp.eval_eq _ _ 1 (by omega), hrp.eval_eq _ _ c (by omega)]
  have h1 := roundCubeSum_step_boundary F (Function.update cs r c) r hr hF_ext
  have hupd_r : Function.update cs r c r = c := by simp [Function.update]
  rw [hupd_r] at h1
  have h2 : roundCubeSum F (Function.update cs r c) r c = roundCubeSum F cs r c := by
    unfold roundCubeSum
    apply Finset.sum_congr rfl
    intro a _
    apply hF_ext
    intro k hk
    unfold samplePoint
    split_ifs with hlt <;> try rfl
    simp [Function.update, Nat.ne_of_lt hlt]
  exact h1.trans h2

private lemma roundPoly_terminal_nf
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact}
    {roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact}
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (cs : Nat → QM31Exact) (z : Nat → QM31Exact)
    (hpref : ∀ c < 9, cs c = z c) :
    (roundPoly cs 9).eval (z 9) =
      evalCompose
        (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint z k))
        (fun idx => z idx.val) := by
  let F : (Nat → QM31Exact) → QM31Exact := fun w =>
    evalCompose
      (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!) (stmtPoint w k))
      (fun idx => w idx.val)
  have hF_ext : ∀ z1 z2 : Nat → QM31Exact, (∀ k < 10, z1 k = z2 k) → F z1 = F z2 :=
    evalF_ext_nf columns evalCompose
  rw [hrp.eval_eq cs 9 (z 9) (by omega)]
  have h1 := roundCubeSum_terminal F z hF_ext
  have hsp : ∀ a < 2 ^ (9 - 9), F (samplePoint 10 cs 9 (z 9) a) = F (samplePoint 10 z 9 (z 9) a) := by
    intro a _
    apply hF_ext
    intro k hk
    unfold samplePoint
    split_ifs with hlt <;> try rfl
    exact hpref k hlt
  have h2 : roundCubeSum F cs 9 (z 9) = roundCubeSum F z 9 (z 9) := by
    unfold roundCubeSum
    apply Finset.sum_congr rfl
    intro a ha
    exact hsp a (Finset.mem_range.mp ha)
  exact h2.trans h1

private lemma folded_sample_sum_loop_of_ok
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (pt : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31) (capOut : F),
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, CanonQM31 pt.val[j]!) →
      inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) →
      capOut = compose0 ∧ CanonQM31 out ∧
      absQM31 out = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun j => absQM31 pt.val[j.val]!))
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (round remaining : U32) (hr : round.val < 10) (hrr : round.val + 1 + remaining.val = 10)
    (half flips : Usize) (hhalf : half.val = 2 ^ (9 - round.val))
    (hflips : flips.val = absorbedFlips round.val)
    (cs : Nat → QM31Exact) (s : QM31Exact)
    (hplen : plain.val.length = 29 * half.val)
    (cplain : ∀ i < 29 * half.val, CanonQM31 plain.val[i]!)
    (hplain : ∀ l < 29, ∀ idx < half.val,
      absQM31 plain.val[l * half.val + idx]! =
        lineStep s false half.val (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) cs round.val) idx)
    (halen : absorbed.val.length = 29 * half.val)
    (cabs : ∀ i < 29 * half.val, CanonQM31 absorbed.val[i]!)
    (habs : ∀ l < 29, ∀ idx < half.val,
      absQM31 absorbed.val[l * half.val + idx]! =
        lineStep s (decide (round.val = 6 ∨ round.val = 7)) half.val
          (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint cs) round.val) idx) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize) (acc : aspis_core.field.QM31)
      (assignment : Usize) (val : aspis_core.field.QM31)
      (point' : Array aspis_core.field.QM31 10#usize) (compose' : F),
      half.val - assignment.val = n →
      assignment.val ≤ half.val →
      (∀ c < 10, CanonQM31 point.val[c]!) →
      (∀ c < round.val, absQM31 point.val[c]! = cs c) →
      absQM31 point.val[round.val]! = s →
      CanonQM31 acc →
      absQM31 acc = ∑ a ∈ Finset.range assignment.val,
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val s a) k))
          (fun j => samplePoint 10 cs round.val s a j.val) →
      host_sumcheck.folded_sample_sum_loop inst plain absorbed columns point round remaining half flips
        compose0 acc assignment = ok (.Ok val, point', compose') →
      compose' = compose0 ∧ CanonQM31 val ∧
      absQM31 val = ∑ a ∈ Finset.range half.val,
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val s a) k))
          (fun j => samplePoint 10 cs round.val s a j.val) ∧
      (∀ c < 10, CanonQM31 point'.val[c]!) ∧
      (∀ c ≤ round.val, point'.val[c]! = point.val[c]!) := by
  intro n
  induction n with
  | zero =>
    intro point acc assignment val point' compose' hdiff hle cpoint hpref hcur cacc eacc hloop
    have heq : assignment.val = half.val := by omega
    have hge : ¬ (assignment < half) := by intro hlt; have : assignment.val < half.val := hlt; omega
    unfold host_sumcheck.folded_sample_sum_loop at hloop
    rcases loop_inv_nf _ _ _ hloop with ⟨x', hb, _⟩ | hb
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_neg hge, Result.ok.injEq, reduceCtorEq] at hb
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_neg hge, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      exact ⟨rfl, cacc, heq ▸ eacc, cpoint, fun _ _ => rfl⟩
  | succ k ih =>
    intro point acc assignment val point' compose' hdiff hle cpoint hpref hcur cacc eacc hloop
    have hlt_nat : assignment.val < half.val := by omega
    have hlt : assignment < half := hlt_nat
    unfold host_sumcheck.folded_sample_sum_loop at hloop
    rcases loop_inv_nf _ _ _ hloop with ⟨x', hb, hrest⟩ | hb
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_pos hlt] at hb
      obtain ⟨point1, hss, cpoint1, hpref1, hpt1⟩ :=
        set_suffix_spec point round remaining assignment hrr cpoint cs s hpref hcur
      rw [hss, bind_ok] at hb
      obtain ⟨claims, hfc, cclaims, ec0, ec1, ec2⟩ :=
        folded_claims_spec plain absorbed columns hcols ccols point1 cpoint1 round.val hr cs s
          half flips assignment hhalf hflips hlt_nat hpt1 hplen cplain hplain halen cabs habs
      rw [hfc, bind_ok] at hb
      obtain ⟨pcall, hcall, hb1⟩ := I1.bind_returns _ _ _ hb
      rcases pcall with ⟨r, compose1⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hb1
      | Ok v =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hb1
        obtain ⟨ec_eq, cv, ev⟩ := hcompose claims point1 v compose1 cclaims cpoint1 hcall
        subst ec_eq
        obtain ⟨acc1, hadd, cacc1, eacc1⟩ := qm31_add_spec acc v cacc cv
        rw [hadd, bind_ok] at hb1
        obtain ⟨ass1, hass1_eq, hb2⟩ := I1.bind_returns _ _ _ hb1
        have ex := ControlFlow.cont.inj (Result.ok_injective hb2)
        subst ex
        have eass : ass1 = Usize.wrapping_add assignment 1#usize :=
          (by simpa [lift] using hass1_eq : Usize.wrapping_add assignment 1#usize = ass1).symm
        subst eass
        have hhalf_le : half.val ≤ 512 := by
          rw [hhalf]
          exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 - round.val ≤ 9)
        have h1u : (1#usize).val = 1 := rfl
        have hass1_val : (Usize.wrapping_add assignment 1#usize).val = assignment.val + 1 :=
          usize_wrapping_add_val assignment 1#usize (by omega)
        have ev' : absQM31 v = evalCompose
            (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (samplePoint 10 cs round.val s assignment.val) k))
            (fun j => samplePoint 10 cs round.val s assignment.val j.val) := by
          rw [ev]
          refine congrArg₂ evalCompose ?_ ?_
          · funext k l
            fin_cases k
            · exact ec0 l.val l.isLt
            · exact ec1 l.val l.isLt
            · exact ec2 l.val l.isLt
          · funext j; exact hpt1 j.val j.isLt
        have eacc1' : absQM31 acc1 = ∑ a ∈ Finset.range (Usize.wrapping_add assignment 1#usize).val,
            evalCompose
              (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
                (stmtPoint (samplePoint 10 cs round.val s a) k))
              (fun j => samplePoint 10 cs round.val s a j.val) := by
          rw [hass1_val, Finset.sum_range_succ, eacc1, eacc, ev']
        have hpref1' : ∀ c < round.val, absQM31 point1.val[c]! = cs c := by
          intro c hc; rw [hpref1 c (by omega)]; exact hpref c hc
        have hcur1 : absQM31 point1.val[round.val]! = s := by
          rw [hpref1 round.val (le_refl _)]; exact hcur
        obtain ⟨ecF, cvF, evF, cpF, hprefF⟩ := ih point1 acc1 (Usize.wrapping_add assignment 1#usize)
          val point' compose' (by omega) (by omega) cpoint1 hpref1' hcur1 cacc1 eacc1' hrest
        exact ⟨ecF, cvF, evF, cpF, fun c hc => (hprefF c hc).trans (hpref1 c hc)⟩
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_pos hlt] at hb
      obtain ⟨point1, hss, _, _, _⟩ :=
        set_suffix_spec point round remaining assignment hrr cpoint cs s hpref hcur
      rw [hss, bind_ok] at hb
      obtain ⟨claims, _, hb1⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨pcall, _, hb2⟩ := I1.bind_returns _ _ _ hb1
      rcases pcall with ⟨r, compose1⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hb2
      | Ok v =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hb2
        obtain ⟨_, _, hb3⟩ := I1.bind_returns _ _ _ hb2
        obtain ⟨_, _, hb4⟩ := I1.bind_returns _ _ _ hb3
        simp only [Result.ok.injEq, reduceCtorEq] at hb4

private lemma folded_round_values_of_ok
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hcompose : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (pt : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31) (capOut : F),
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, CanonQM31 pt.val[j]!) →
      inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) →
      capOut = compose0 ∧ CanonQM31 out ∧
      absQM31 out = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun j => absQM31 pt.val[j.val]!))
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (tables : host_sumcheck.Folded) (cs : Nat → QM31Exact)
    (round : U32) (hr : round.val < 10) (htab : FoldedInv columns cs round.val tables)
    (point point' : Array aspis_core.field.QM31 10#usize)
    (vals : Array aspis_core.field.QM31 28#usize) (compose' : F)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (hrv : host_sumcheck.folded_round_values inst tables columns point round compose0 =
      ok (.Ok vals, point', compose')) :
    compose' = compose0 ∧
    (∀ j < 28, CanonQM31 vals.val[j]! ∧ absQM31 vals.val[j]! = (roundPoly cs round.val).eval (j : QM31Exact)) ∧
    (∀ c < 10, CanonQM31 point'.val[c]!) ∧
    (∀ c < round.val, point'.val[c]! = point.val[c]!) := by
  unfold host_sumcheck.folded_round_values at hrv
  obtain ⟨rem, hrem_eq, hrv1⟩ := I1.bind_returns _ _ _ hrv
  obtain ⟨hlf, hhlf_eq, hrv2⟩ := I1.bind_returns _ _ _ hrv1
  obtain ⟨flips, hfl_eq, hrv3⟩ := I1.bind_returns _ _ _ hrv2
  obtain ⟨flips1, hfl1_eq, hrv4⟩ := I1.bind_returns _ _ _ hrv3
  obtain ⟨fs, hfs_eq, hrv5⟩ := I1.bind_returns _ _ _ hrv4
  have erem : rem = U32.wrapping_sub 9#u32 round := (by simpa [lift] using hrem_eq : U32.wrapping_sub 9#u32 round = rem).symm
  have ehlf : hlf = Usize.wrapping_shl 1#usize rem := (by simpa [lift] using hhlf_eq : Usize.wrapping_shl 1#usize rem = hlf).symm
  subst erem; subst ehlf
  have h9u32 : (9#u32).val = 9 := rfl
  have hrem_val : (U32.wrapping_sub 9#u32 round).val = 9 - round.val := u32_wrapping_sub_val 9#u32 round (by omega)
  have hrr : round.val + 1 + (U32.wrapping_sub 9#u32 round).val = 10 := by omega
  have h1u : (1#usize).val = 1 := rfl
  have hpow_le : 2 ^ (9 - round.val) ≤ 512 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 - round.val ≤ 9)
  have hhalf_val : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val = 2 ^ (9 - round.val) := by
    have h := usize_wrapping_shl_val 1#usize (U32.wrapping_sub 9#u32 round) (by rw [hrem_val]; omega) (by rw [h1u, hrem_val]; omega)
    rw [h1u, Nat.one_mul, hrem_val] at h; exact h
  have hflips_val : flips1.val = absorbedFlips round.val := by
    unfold absorbedFlips
    by_cases h6 : round < 6#u32
    · have h6n : round.val < 6 := h6
      have h7 : round < 7#u32 := by change round.val < 7; omega
      simp only [if_pos h6, Result.ok.injEq] at hfl_eq
      subst hfl_eq
      simp only [if_pos h7, Result.ok.injEq] at hfl1_eq
      subst hfl1_eq
      simp [h6n, show round.val < 7 by omega]
    · have h6n : ¬ round.val < 6 := h6
      simp only [if_neg h6, Result.ok.injEq] at hfl_eq
      subst hfl_eq
      by_cases h7 : round < 7#u32
      · have h7n : round.val < 7 := h7
        simp only [if_pos h7, Result.ok.injEq] at hfl1_eq
        subst hfl1_eq
        simp [h6n, h7n]
      · have h7n : ¬ round.val < 7 := h7
        simp only [if_neg h7, Result.ok.injEq] at hfl1_eq
        subst hfl1_eq
        simp [h6n, h7n]
  have hfs_val : fs = decide (round.val = 6 ∨ round.val = 7) := by
    by_cases h6 : round = 6#u32
    · subst h6; simp at hfs_eq; subst hfs_eq; decide
    · by_cases h7 : round = 7#u32
      · subst h7; simp at hfs_eq; subst hfs_eq; decide
      · simp [h6, h7] at hfs_eq; subst hfs_eq
        have h6' : round.val ≠ 6 := fun he => h6 (by apply UScalar.eq_of_val_eq; exact he)
        have h7' : round.val ≠ 7 := fun he => h7 (by apply UScalar.eq_of_val_eq; exact he)
        simp [h6', h7']
  subst hfs_val
  obtain ⟨htsz, htplen, htpcan, htpeq, htalen, htacan, htaeq⟩ := htab
  have hsize_eq : tables.size.val = 2 * 2 ^ (9 - round.val) := by
    rw [htsz]; have : 10 - round.val = (9 - round.val) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hloop : ∀ (n : Nat) (pt : Array aspis_core.field.QM31 10#usize)
      (vs : Array aspis_core.field.QM31 28#usize) (sample : U32),
      28 - sample.val = n →
      sample.val ≤ 28 →
      (∀ c < 10, CanonQM31 pt.val[c]!) →
      (∀ c < round.val, absQM31 pt.val[c]! = cs c) →
      (∀ c < round.val, pt.val[c]! = point.val[c]!) →
      (∀ j < sample.val, CanonQM31 vs.val[j]! ∧ absQM31 vs.val[j]! = (roundPoly cs round.val).eval (j : QM31Exact)) →
      host_sumcheck.folded_round_values_loop inst tables columns pt round compose0
        (U32.wrapping_sub 9#u32 round) (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round))
        flips1 (decide (round.val = 6 ∨ round.val = 7)) vs sample = ok (.Ok vals, point', compose') →
      compose' = compose0 ∧
      (∀ j < 28, CanonQM31 vals.val[j]! ∧ absQM31 vals.val[j]! = (roundPoly cs round.val).eval (j : QM31Exact)) ∧
      (∀ c < 10, CanonQM31 point'.val[c]!) ∧
      (∀ c < round.val, point'.val[c]! = point.val[c]!) := by
    intro n
    induction n with
    | zero =>
      intro pt vs sample hdiff hle cpt hpr hpeq hvs hlp
      have hge : ¬ (sample < 28#u32) := by intro hlt; have : sample.val < 28 := hlt; omega
      unfold host_sumcheck.folded_round_values_loop at hlp
      rcases loop_inv_nf _ _ _ hlp with ⟨x', hb, _⟩ | hb
      · unfold host_sumcheck.folded_round_values_loop.body at hb
        simp only [if_neg hge, Result.ok.injEq, reduceCtorEq] at hb
      · unfold host_sumcheck.folded_round_values_loop.body at hb
        simp only [if_neg hge, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
          core.result.Result.Ok.injEq] at hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        exact ⟨rfl, fun j hj => hvs j (by omega), cpt, hpeq⟩
    | succ k ih =>
      intro pt vs sample hdiff hle cpt hpr hpeq hvs hlp
      have hlt_nat : sample.val < 28 := by omega
      have hlt : sample < 28#u32 := hlt_nat
      unfold host_sumcheck.folded_round_values_loop at hlp
      rcases loop_inv_nf _ _ _ hlp with ⟨x', hb, hrest⟩ | hb
      · unfold host_sumcheck.folded_round_values_loop.body at hb
        simp only [if_pos hlt] at hb
        have hsamp_can : CanonM31 sample := by unfold CanonM31 M31P; omega
        obtain ⟨c0, q0, hc0, hq0, cq0, eq0⟩ := qm31_from_m31_nf sample hsamp_can
        rw [hc0, bind_ok, hq0, bind_ok] at hb
        obtain ⟨i0, hi0_eq, hb1⟩ := I1.bind_returns _ _ _ hb
        have ei0 : i0 = UScalar.cast .Usize round := (by simpa [lift] using hi0_eq : UScalar.cast .Usize round = i0).symm
        subst ei0
        obtain ⟨pt1, hupd, hb2⟩ := I1.bind_returns _ _ _ hb1
        have hi0_val : (UScalar.cast .Usize round).val = round.val := u32_cast_usize_val_nf round
        have hpt1_spec := array_update_spec_nf pt (UScalar.cast .Usize round) q0 pt1 (by rw [hi0_val]; exact hr) hupd
        have cpt1 : ∀ c < 10, CanonQM31 pt1.val[c]! := by
          intro c hc; rw [hpt1_spec c hc]; split_ifs; exact cq0; exact cpt c hc
        have hpr1 : ∀ c < round.val, absQM31 pt1.val[c]! = cs c := by
          intro c hc
          have h10u : (10#usize).val = 10 := rfl
          rw [hpt1_spec c (by omega), if_neg (by rw [hi0_val]; omega)]; exact hpr c hc
        have hcur1 : absQM31 pt1.val[round.val]! = (sample.val : QM31Exact) := by
          have h10u : (10#usize).val = 10 := rfl
          rw [hpt1_spec round.val (by omega), if_pos hi0_val.symm]; exact eq0
        have hpeq1 : ∀ c < round.val, pt1.val[c]! = point.val[c]! := by
          intro c hc
          have h10u : (10#usize).val = 10 := rfl
          rw [hpt1_spec c (by omega), if_neg (by rw [hi0_val]; omega)]; exact hpeq c hc
        have hderef : ∀ v : alloc.vec.Vec aspis_core.field.QM31, (alloc.vec.Vec.deref v).val = v.val := by
          intro v; simp [alloc.vec.Vec.deref]
        have htpc : ∀ i < 29 * tables.size.val, CanonQM31 (alloc.vec.Vec.deref tables.plain).val[i]! := by
          intro i hi
          rw [hderef]
          have hi' : i < tables.plain.val.length := by rw [htplen, ← htsz]; exact hi
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          exact htpcan _ (List.getElem_mem hi')
        have htac : ∀ i < 29 * tables.size.val, CanonQM31 (alloc.vec.Vec.deref tables.absorbed).val[i]! := by
          intro i hi
          rw [hderef]
          have hi' : i < tables.absorbed.val.length := by rw [htalen, ← htsz]; exact hi
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          exact htacan _ (List.getElem_mem hi')
        obtain ⟨pl, hpl, hpl_len, hpl_can, hpl_eq⟩ := line_values_spec (alloc.vec.Vec.deref tables.plain)
          tables.size sample false hsamp_can (2 ^ (9 - round.val)) hsize_eq hpow_le
          (by rw [hderef, htplen, htsz]) htpc
        obtain ⟨ab, hab, hab_len, hab_can, hab_eq⟩ := line_values_spec (alloc.vec.Vec.deref tables.absorbed)
          tables.size sample (decide (round.val = 6 ∨ round.val = 7)) hsamp_can (2 ^ (9 - round.val)) hsize_eq hpow_le
          (by rw [hderef, htalen, htsz]) htac
        rw [hpl, bind_ok, hab, bind_ok] at hb2
        obtain ⟨pss, hss, hb3⟩ := I1.bind_returns _ _ _ hb2
        rcases pss with ⟨r, pt2, comp1⟩
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb3
        | Ok v =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hb3
          unfold host_sumcheck.folded_sample_sum at hss
          have hpl_can' : ∀ i < 29 * (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val,
              CanonQM31 (alloc.vec.Vec.deref pl).val[i]! := by
            intro i hi
            rw [hderef]
            have hi' : i < pl.val.length := by rw [hpl_len, ← hhalf_val]; exact hi
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            exact hpl_can _ (List.getElem_mem hi')
          have hab_can' : ∀ i < 29 * (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val,
              CanonQM31 (alloc.vec.Vec.deref ab).val[i]! := by
            intro i hi
            rw [hderef]
            have hi' : i < ab.val.length := by rw [hab_len, ← hhalf_val]; exact hi
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            exact hab_can _ (List.getElem_mem hi')
          obtain ⟨ec1, cv, ev, cpt2, hpref2⟩ := folded_sample_sum_loop_of_ok inst compose0 evalCompose
            hcompose (alloc.vec.Vec.deref pl) (alloc.vec.Vec.deref ab) columns hcols ccols round
            (U32.wrapping_sub 9#u32 round) hr hrr (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round))
            flips1 hhalf_val hflips_val cs (sample.val : QM31Exact)
            (by rw [hderef, hhalf_val]; exact hpl_len) hpl_can'
            (fun l hl idx hidx => by
              rw [hderef, hhalf_val]
              rw [hhalf_val] at hidx
              rw [hpl_eq l hl idx hidx]
              unfold lineStep; simp only [hderef, htsz]
              rw [htpeq l hl idx (by omega), htpeq l hl (2 ^ (9 - round.val) + idx) (by omega)])
            (by rw [hderef, hhalf_val]; exact hab_len) hab_can'
            (fun l hl idx hidx => by
              rw [hderef, hhalf_val]
              rw [hhalf_val] at hidx
              rw [hab_eq l hl idx hidx]
              unfold lineStep; simp only [hderef, htsz]
              split_ifs <;> rw [htaeq l hl idx (by omega), htaeq l hl (2 ^ (9 - round.val) + idx) (by omega)])
            (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val pt1 aspis_core.field.QM31.ZERO
            0#usize v pt2 comp1 (by simp) (Nat.zero_le _) cpt1 hpr1 hcur1 qm31_zero_canon
            (by simp [qm31_zero_abs]) hss
          subst ec1
          obtain ⟨i1, hi1_eq, hb4⟩ := I1.bind_returns _ _ _ hb3
          have ei1 : i1 = UScalar.cast .Usize sample := (by simpa [lift] using hi1_eq : UScalar.cast .Usize sample = i1).symm
          subst ei1
          obtain ⟨vs1, hupd_v, hb5⟩ := I1.bind_returns _ _ _ hb4
          obtain ⟨s1, hs1_eq, hb6⟩ := I1.bind_returns _ _ _ hb5
          have ex := ControlFlow.cont.inj (Result.ok_injective hb6)
          subst ex
          have es1 : s1 = U32.wrapping_add sample 1#u32 := (by simpa [lift] using hs1_eq : U32.wrapping_add sample 1#u32 = s1).symm
          subst es1
          have hi1_val : (UScalar.cast .Usize sample).val = sample.val := u32_cast_usize_val_nf sample
          have hvs1_spec := array_update_spec_nf vs (UScalar.cast .Usize sample) v vs1 (by rw [hi1_val]; exact hlt_nat) hupd_v
          have h1u32 : (1#u32).val = 1 := rfl
          have hs1_val : (U32.wrapping_add sample 1#u32).val = sample.val + 1 := u32_wrapping_add_val sample 1#u32 (by omega)
          have ev_rp : absQM31 v = (roundPoly cs round.val).eval (sample.val : QM31Exact) := by
            rw [hrp.eval_eq cs round.val (sample.val : QM31Exact) hr, ← hhalf_val]; exact ev
          have hvs1 : ∀ j < (U32.wrapping_add sample 1#u32).val,
              CanonQM31 vs1.val[j]! ∧ absQM31 vs1.val[j]! = (roundPoly cs round.val).eval (j : QM31Exact) := by
            intro j hj
            have h28u : (28#usize).val = 28 := rfl
            rw [hvs1_spec j (by omega), hi1_val]
            by_cases hjs : j = sample.val
            · subst hjs; rw [if_pos rfl]; exact ⟨cv, ev_rp⟩
            · rw [if_neg hjs]; exact hvs j (by omega)
          have hpr2 : ∀ c < round.val, absQM31 pt2.val[c]! = cs c := by
            intro c hc; rw [hpref2 c (by omega)]; exact hpr1 c hc
          have hpeq2 : ∀ c < round.val, pt2.val[c]! = point.val[c]! := by
            intro c hc; rw [hpref2 c (by omega)]; exact hpeq1 c hc
          exact ih pt2 vs1 (U32.wrapping_add sample 1#u32) (by omega) (by omega) cpt2 hpr2 hpeq2 hvs1 hrest
      · unfold host_sumcheck.folded_round_values_loop.body at hb
        simp only [if_pos hlt] at hb
        obtain ⟨_, _, hb1⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨_, _, hb2⟩ := I1.bind_returns _ _ _ hb1
        obtain ⟨_, _, hb3⟩ := I1.bind_returns _ _ _ hb2
        obtain ⟨_, _, hb4⟩ := I1.bind_returns _ _ _ hb3
        obtain ⟨_, _, hb5⟩ := I1.bind_returns _ _ _ hb4
        obtain ⟨_, _, hb6⟩ := I1.bind_returns _ _ _ hb5
        obtain ⟨pss, _, hb7⟩ := I1.bind_returns _ _ _ hb6
        rcases pss with ⟨r, _, _⟩
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hb7
        | Ok v =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hb7
          obtain ⟨_, _, hb8⟩ := I1.bind_returns _ _ _ hb7
          obtain ⟨_, _, hb9⟩ := I1.bind_returns _ _ _ hb8
          obtain ⟨_, _, hb10⟩ := I1.bind_returns _ _ _ hb9
          simp only [Result.ok.injEq, reduceCtorEq] at hb10
  exact hloop 28 point (Array.repeat 28#usize aspis_core.field.QM31.ZERO) 0#u32 (by simp) (by decide)
    cpoint hpref (fun _ _ => rfl) (fun j hj => by have h0 : (0#u32).val = 0 := rfl; omega) hrv5

private def FoldLoopInv {H F : Type}
    (compose0 : F)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (x : FoldLoopState H F) : Prop :=
  x.2.2.1 = compose0 ∧
  x.2.2.2.2.2.2.val ≤ 10 ∧
  (∀ c < 10, CanonQM31 x.2.2.2.2.1.val[c]!) ∧
  CanonQM31 x.2.2.2.2.2.1 ∧
  ∃ cs : Nat → QM31Exact,
    (∀ c < x.2.2.2.2.2.2.val, absQM31 x.2.2.2.2.1.val[c]! = cs c) ∧
    (x.2.2.2.2.2.2.val < 10 → FoldedInv columns cs x.2.2.2.2.2.2.val x.2.2.2.1) ∧
    (x.2.2.2.2.2.2.val < 10 → absQM31 x.2.2.2.2.2.1 = (roundPoly cs x.2.2.2.2.2.2.val).eval 0 + (roundPoly cs x.2.2.2.2.2.2.val).eval 1) ∧
    (x.2.2.2.2.2.2.val = 10 → absQM31 x.2.2.2.2.2.1 = (roundPoly cs 9).eval (cs 9))

private lemma fold_step_preserves_inv
    {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hcompose : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (pt : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31) (capOut : F),
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, CanonQM31 pt.val[j]!) →
      inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) →
      capOut = compose0 ∧ CanonQM31 out ∧
      absQM31 out = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun j => absQM31 pt.val[j.val]!))
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (x y : FoldLoopState H F)
    (hinv : FoldLoopInv compose0 columns roundPoly x)
    (hstep : FoldStep digest inst columns x y) :
    FoldLoopInv compose0 columns roundPoly y := by
  rcases x with ⟨tr, out, comp, tab, pt, run, rnd⟩
  obtain ⟨hcomp_eq, hrle, cpt, crun, cs, hpref, htab_fn, hrun_lt, hrun_eq⟩ := hinv
  change comp = compose0 at hcomp_eq
  subst comp
  unfold FoldStep host_sumcheck.prove_sumcheck_folded_full_loop.body at hstep
  by_cases hr : rnd < 10#u32
  · have hrn : rnd.val < 10 := hr
    simp only [if_pos hr] at hstep
    obtain ⟨ppr, hpr, hs1⟩ := I1.bind_returns _ _ _ hstep
    rcases ppr with ⟨r, tr1, out1, tab1, pt1, comp1⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hs1
    | Ok run1 =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hs1
      obtain ⟨rnd1, hrnd1_eq, hs2⟩ := I1.bind_returns _ _ _ hs1
      have ey := ControlFlow.cont.inj (Result.ok_injective hs2)
      subst ey
      have ernd1 : rnd1 = U32.wrapping_add rnd 1#u32 :=
        (by simpa [lift] using hrnd1_eq : U32.wrapping_add rnd 1#u32 = rnd1).symm
      subst ernd1
      have h1u32 : (1#u32).val = 1 := rfl
      have hrnd1_val : (U32.wrapping_add rnd 1#u32).val = rnd.val + 1 := u32_wrapping_add_val rnd 1#u32 (by omega)
      -- Unfold prove_folded_round
      unfold host_sumcheck.prove_folded_round at hpr
      obtain ⟨prv, hrv, hpr1⟩ := I1.bind_returns _ _ _ hpr
      rcases prv with ⟨rrv, pt_rv, comp_rv⟩
      cases rrv with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hpr1
      | Ok vals =>
        obtain ⟨cf, hcf, hpr2⟩ := I1.bind_returns _ _ _ hpr1
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        subst hcf; dsimp only at hpr2
        obtain ⟨pfin, hfin, hpr3⟩ := I1.bind_returns _ _ _ hpr2
        rcases pfin with ⟨rfin, tr_f, out_f, pt_f⟩
        cases rfin with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hpr3
        | Ok run_f =>
          obtain ⟨cf1, hcf1, hpr4⟩ := I1.bind_returns _ _ _ hpr3
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          subst hcf1; dsimp only at hpr4
          obtain ⟨ec_rv, hvals, cpt_rv, hpref_rv⟩ := folded_round_values_of_ok inst compose0 evalCompose roundPoly
            hcompose columns hcols ccols hrp tab cs rnd hrn (htab_fn hrn) pt pt_rv vals comp_rv cpt hpref hrv
          subst ec_rv
          -- Unfold finish_round to extract challenge & evaluation
          unfold host_sumcheck.finish_round at hfin
          obtain ⟨coeffs, hinterp, hfin1⟩ := I1.bind_returns _ _ _ hfin
          obtain ⟨q_b, hbnd, hfin2⟩ := I1.bind_returns _ _ _ hfin1
          obtain ⟨bne, hbne, hfin3⟩ := I1.bind_returns _ _ _ hfin2
          cases bne with
          | true =>
            simp only [↓reduceIte, lift, bind_tc_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq,
              reduceCtorEq, false_and] at hfin3
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok] at hfin3
            obtain ⟨_, _, hfin4⟩ := I1.bind_returns _ _ _ hfin3
            obtain ⟨_, _, hfin5⟩ := I1.bind_returns _ _ _ hfin4
            obtain ⟨rrec, _, hfin6⟩ := I1.bind_returns _ _ _ hfin5
            cases rrec with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hfin6
            | Ok wire =>
              simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin6
              obtain ⟨psem, hsem, hfin7⟩ := I1.bind_returns _ _ _ hfin6
              rcases psem with ⟨rsem, tsem⟩
              cases rsem with
              | Err e =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame] at hfin7
              | Ok chal =>
                simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin7
                obtain ⟨pt_u, hupd_u, hfin8⟩ := I1.bind_returns _ _ _ hfin7
                obtain ⟨rmask, _, hfin9⟩ := I1.bind_returns _ _ _ hfin8
                cases rmask with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame] at hfin9
                | Ok u =>
                  cases u
                  simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin9
                  obtain ⟨_, _, hfin10⟩ := I1.bind_returns _ _ _ hfin9
                  obtain ⟨q_pt, hq_pt, hfin11⟩ := I1.bind_returns _ _ _ hfin10
                  obtain ⟨q_ev, hq_ev, hfin12⟩ := I1.bind_returns _ _ _ hfin11
                  have hef := Result.ok_injective hfin12
                  have hrunf : q_ev = run_f := core.result.Result.Ok.inj (congrArg Prod.fst hef)
                  have hptf : pt_u = pt_f := congrArg (fun p => p.2.2.2) hef
                  subst hrunf; subst hptf
                  have cchal : CanonQM31 chal := I3.semantic_ok_canon27 digest tr _ _ chal tsem hsem
                  have hi_val : (UScalar.cast .Usize rnd).val = rnd.val := u32_cast_usize_val_nf rnd
                  have hpt_u_spec := array_update_spec_nf pt_rv (UScalar.cast .Usize rnd) chal pt_u (by rw [hi_val]; exact hrn) hupd_u
                  have cpt_u : ∀ c < 10, CanonQM31 pt_u.val[c]! := by
                    intro c hc; rw [hpt_u_spec c hc]; split_ifs; exact cchal; exact cpt_rv c hc
                  have hq_pt_eq : q_pt = chal := by
                    rw [array_index_val_nf pt_u (UScalar.cast .Usize rnd) q_pt (by rw [hi_val]; exact hrn) hq_pt,
                      hi_val, hpt_u_spec rnd.val hrn, if_pos hi_val.symm]
                  subst q_pt
                  -- Polynomial interpolation + eval specs
                  obtain ⟨coeffs', _, hinterp', _, _, _, _, heval_fn⟩ := hpoly.interp_boundary_eval vals
                    (roundPoly cs rnd.val) (hrp.deg cs rnd.val hrn)
                    (fun j hj => (hvals j hj).1) (fun j hj => (hvals j hj).2)
                  rw [hinterp'] at hinterp
                  have hce := Result.ok_injective hinterp
                  subst hce
                  obtain ⟨q_ev', hq_ev', cq_ev', eq_ev'⟩ := heval_fn chal cchal
                  rw [hq_ev'] at hq_ev
                  have hqe := Result.ok_injective hq_ev
                  subst hqe
                  let cs' := Function.update cs rnd.val (absQM31 chal)
                  have hpref_new : ∀ c < (U32.wrapping_add rnd 1#u32).val, absQM31 pt_u.val[c]! = cs' c := by
                    intro c hc
                    have h10u : (10#usize).val = 10 := rfl
                    rw [hrnd1_val] at hc
                    rw [hpt_u_spec c (by omega), hi_val]
                    by_cases hcr : c = rnd.val
                    · subst hcr; simp [cs', Function.update]
                    · have hclt : c < rnd.val := by omega
                      rw [if_neg hcr, hpref_rv c hclt]
                      rw [show cs' c = cs c by simp [cs', Function.update, hcr]]
                      exact hpref c hclt
                  by_cases hr9 : rnd < 9#u32
                  · have hr9n : rnd.val < 9 := hr9
                    simp only [if_pos hr9] at hpr4
                    obtain ⟨i9, hi9_eq, hpr5⟩ := I1.bind_returns _ _ _ hpr4
                    have ei9 : i9 = UScalar.cast .Usize rnd := (by simpa [lift] using hi9_eq : UScalar.cast .Usize rnd = i9).symm
                    subst ei9
                    obtain ⟨q9, hq9, hpr6⟩ := I1.bind_returns _ _ _ hpr5
                    have hq9_eq : q9 = chal := by
                      rw [array_index_val_nf pt_u (UScalar.cast .Usize rnd) q9 (by rw [hi_val]; exact hrn) hq9,
                        hi_val, hpt_u_spec rnd.val hrn, if_pos hi_val.symm]
                    subst q9
                    obtain ⟨tab_f, hfold_eq, hpr7⟩ := I1.bind_returns _ _ _ hpr6
                    have he7 := Result.ok_injective hpr7
                    have hrun1_eq : q_ev' = run1 := core.result.Result.Ok.inj (congrArg Prod.fst he7)
                    have htab1_eq : tab_f = tab1 := congrArg (fun p => p.2.2.2.1) he7
                    have hpt1_eq : pt_u = pt1 := congrArg (fun p => p.2.2.2.2.1) he7
                    have hcomp1_eq : comp_rv = comp1 := congrArg (fun p => p.2.2.2.2.2) he7
                    subst hrun1_eq; subst htab1_eq; subst hpt1_eq; subst hcomp1_eq
                    have hfp_congr : ∀ (f : Nat → QM31Exact) (c1 c2 : Nat → QM31Exact) (k : Nat),
                        (∀ c < k, c1 c = c2 c) → ∀ i, foldPrefix 10 f c1 k i = foldPrefix 10 f c2 k i := by
                      intro f c1 c2 k
                      induction k with
                      | zero => intro _ _; rfl
                      | succ k ih =>
                        intro hc i
                        unfold foldPrefix foldStep
                        rw [hc k (by omega), ih (fun c hck => hc c (by omega)), ih (fun c hck => hc c (by omega))]
                    have htab_cs' : FoldedInv columns cs' rnd.val tab := by
                      obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := htab_fn hrn
                      refine ⟨s1, s2, s3, ?_, s5, s6, ?_⟩
                      · intro l hl i hi
                        rw [s4 l hl i hi]
                        exact hfp_congr _ cs cs' rnd.val (fun c hc => by simp [cs', Function.update, Nat.ne_of_lt hc]) i
                      · intro l hl i hi
                        rw [s7 l hl i hi]
                        exact hfp_congr _ (absorbedPoint cs) (absorbedPoint cs') rnd.val (fun c hc => by
                          unfold absorbedPoint
                          by_cases h67 : c = 6 ∨ c = 7 <;> simp [h67, cs', Function.update, Nat.ne_of_lt hc]) i
                    obtain ⟨tab_f', hfold_eq', htab_next⟩ := folded_fold_spec columns cs' rnd hrn tab htab_cs' chal cchal (by simp [cs', Function.update])
                    rw [hfold_eq'] at hfold_eq
                    have hte := Result.ok_injective hfold_eq
                    subst hte
                    refine ⟨rfl, by rw [hrnd1_val]; omega, cpt_u, cq_ev', cs', hpref_new, ?_, ?_, ?_⟩
                    · intro _; rw [hrnd1_val]; exact htab_next
                    · intro _; rw [hrnd1_val, roundPoly_step_boundary_nf hrp cs rnd.val hr9n (absQM31 chal)]; exact eq_ev'
                    · intro h10; rw [hrnd1_val] at h10; omega
                  · have hr9n : rnd.val = 9 := by have : ¬ rnd.val < 9 := hr9; omega
                    simp only [if_neg hr9] at hpr4
                    have he4 := Result.ok_injective hpr4
                    have hrun1_eq : q_ev' = run1 := core.result.Result.Ok.inj (congrArg Prod.fst he4)
                    have hpt1_eq : pt_u = pt1 := congrArg (fun p => p.2.2.2.2.1) he4
                    have hcomp1_eq : comp_rv = comp1 := congrArg (fun p => p.2.2.2.2.2) he4
                    subst hrun1_eq; subst hpt1_eq; subst hcomp1_eq
                    refine ⟨rfl, by rw [hrnd1_val]; omega, cpt_u, cq_ev', cs', hpref_new, ?_, ?_, ?_⟩
                    · intro hlt; rw [hrnd1_val] at hlt; omega
                    · intro hlt; rw [hrnd1_val] at hlt; omega
                    · intro _
                      have hcs'9 : cs' 9 = absQM31 chal := by simp [cs', hr9n, Function.update]
                      rw [hcs'9, eq_ev', hr9n]
                      rw [hrp.eval_eq cs 9 (absQM31 chal) (by omega), hrp.eval_eq cs' 9 (absQM31 chal) (by omega)]
                      apply Finset.sum_congr rfl
                      intro a _
                      apply evalF_ext_nf columns evalCompose
                      intro k hk
                      unfold samplePoint
                      split_ifs with hlt <;> try rfl
                      simp [cs', hr9n, Function.update, Nat.ne_of_lt hlt]
  · simp only [if_neg hr] at hstep
    obtain ⟨r, _, hs1⟩ := I1.bind_returns _ _ _ hstep
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hs1
    | Ok claims =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hs1
      obtain ⟨pc1, _, hs2⟩ := I1.bind_returns _ _ _ hs1
      rcases pc1 with ⟨r1, comp1⟩
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hs2
      | Ok val1 =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hs2
        obtain ⟨bne, _, hs3⟩ := I1.bind_returns _ _ _ hs2
        cases bne <;> simp at hs3

private lemma fold_inv_implies_nofire
    {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hcompose : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (pt : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31) (capOut : F),
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, CanonQM31 pt.val[j]!) →
      inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) →
      capOut = compose0 ∧ CanonQM31 out ∧
      absQM31 out = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun j => absQM31 pt.val[j.val]!))
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hpc : PointClaimsSpec columns)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (x : FoldLoopState H F)
    (hinv : FoldLoopInv compose0 columns roundPoly x) :
    FoldNoFire digest inst columns x := by
  rcases x with ⟨tr, out, comp, tab, pt, run, rnd⟩
  obtain ⟨hcomp_eq, hrle, cpt, crun, cs, hpref, htab_fn, hrun_lt, hrun_eq⟩ := hinv
  change comp = compose0 at hcomp_eq
  subst comp
  refine ⟨?_, ?_⟩
  · intro hrn values pointOut composeOut poly q hrv hinterp hbnd
    obtain ⟨_, hvals, _, _⟩ := folded_round_values_of_ok inst compose0 evalCompose roundPoly
      hcompose columns hcols ccols hrp tab cs rnd hrn (htab_fn hrn) pt pointOut values composeOut cpt hpref hrv
    obtain ⟨poly', q', hinterp', _, hbnd', cq', eq', _⟩ := hpoly.interp_boundary_eval values
      (roundPoly cs rnd.val) (hrp.deg cs rnd.val hrn)
      (fun j hj => (hvals j hj).1) (fun j hj => (hvals j hj).2)
    rw [hinterp'] at hinterp
    have hpe := Result.ok_injective hinterp
    subst hpe
    rw [hbnd'] at hbnd
    have hqe := Result.ok_injective hbnd
    subst hqe
    have habs : absQM31 q' = absQM31 run := eq'.trans (hrun_lt hrn).symm
    have hq_eq : q' = run := qm31_decode_injective q' run cq' crun habs
    exact ⟨hq_eq, qm31_ne_canon_false_nf q' run cq' crun habs⟩
  · intro hge claims val1 composeOut hpc_eq hcall
    have hge' : ¬ rnd.val < 10 := hge
    have hrle' : rnd.val ≤ 10 := hrle
    have hr10 : rnd.val = 10 := by omega
    have hnotlt : ¬ (rnd < 10#u32) := fun hlt => hge hlt
    unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
    simp only [if_neg hnotlt, hpc_eq, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hcall, bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨claims', hpc_eq', cclaims', eclaims'⟩ := hpc.point_claims_ok pt cpt
    rw [hpc_eq'] at hpc_eq
    have hce := core.result.Result.Ok.inj (Result.ok_injective hpc_eq)
    subst hce
    obtain ⟨_, cval1, eval1⟩ := hcompose claims' pt val1 composeOut cclaims' cpt hcall
    have heq_abs : absQM31 val1 = absQM31 run := by
      rw [eval1, hrun_eq hr10]
      have hterm := roundPoly_terminal_nf hrp cs (fun i => absQM31 pt.val[i]!) (fun c hc => (hpref c (by omega)).symm)
      rw [← hpref 9 (by omega), hterm]
      refine congrArg₂ evalCompose ?_ rfl
      funext k l
      exact eclaims' k l.val l.isLt
    rw [qm31_ne_canon_false_nf val1 run cval1 crun heq_abs, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- All states reachable from the initial folded-sumcheck loop state satisfy `FoldNoFire`. -/
theorem folded_nofire_all
    {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hcompose : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (pt : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31) (capOut : F),
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, CanonQM31 pt.val[j]!) →
      inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) →
      capOut = compose0 ∧ CanonQM31 out ∧
      absQM31 out = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun j => absQM31 pt.val[j.val]!))
    (hpoly : PolyOpsSpec)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (hpc : PointClaimsSpec columns)
    (hrp : RoundPolySpec columns evalCompose roundPoly)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (tables0 : host_sumcheck.Folded) (htab0 : host_sumcheck.Folded.new columns = ok tables0)
    (initial_claim : aspis_core.field.QM31) (cclaim : CanonQM31 initial_claim)
    (eclaim : absQM31 initial_claim = (roundPoly (fun _ => 0) 0).eval 0 + (roundPoly (fun _ => 0) 0).eval 1) :
    ∀ x, Relation.ReflTransGen (FoldStep digest inst columns)
      (transcript, output, compose0, tables0, Array.repeat 10#usize aspis_core.field.QM31.ZERO, initial_claim, 0#u32) x →
      FoldNoFire digest inst columns x := by
  have hinit : FoldLoopInv compose0 columns roundPoly
      (transcript, output, compose0, tables0, Array.repeat 10#usize aspis_core.field.QM31.ZERO, initial_claim, 0#u32) := by
    obtain ⟨tab', hnew', hsz, hplen, habs_eq, hacc⟩ := folded_new_spec columns hcols
    rw [hnew'] at htab0
    have hte := Result.ok_injective htab0
    subst hte
    have cplain : ∀ q ∈ tab'.plain.val, CanonQM31 q := by
      intro q hq
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
      have hidx_lt : idx < 29 * 1024 := by omega
      have hlt_l : idx / 1024 < 29 := by omega
      have hlt_r : idx % 1024 < 1024 := Nat.mod_lt _ (by omega)
      have hidx_eq : idx / 1024 * 1024 + idx % 1024 = idx := by omega
      have hq_eq : tab'.plain.val[idx] = (columns.val[idx / 1024]!).val[idx % 1024]! := by
        have h1 := hacc (idx / 1024) (idx % 1024) hlt_l hlt_r
        rw [hidx_eq] at h1
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using h1
      rw [hq_eq]
      have hlen_l : (columns.val[idx / 1024]!).val.length = 1024 := hcols (idx / 1024) hlt_l
      have hlt_r' : idx % 1024 < (columns.val[idx / 1024]!).val.length := by rw [hlen_l]; exact hlt_r
      have hmem : (columns.val[idx / 1024]!).val[idx % 1024]! ∈ (columns.val[idx / 1024]!).val := by
        have hget : (columns.val[idx / 1024]!).val[idx % 1024]! = (columns.val[idx / 1024]!).val[idx % 1024]'hlt_r' := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_r']; rfl
        rw [hget]
        exact List.getElem_mem hlt_r'
      exact ccols (idx / 1024) hlt_l _ hmem
    have htab_inv : FoldedInv columns (fun _ => 0) 0 tab' := by
      refine ⟨by rw [hsz]; rfl, hplen, cplain, ?_, by rw [habs_eq]; exact hplen, by rw [habs_eq]; exact cplain, ?_⟩
      · intro l hl i hi
        change absQM31 tab'.plain.val[l * 1024 + i]! = _
        rw [hacc l i hl hi]; rfl
      · intro l hl i hi
        rw [habs_eq]
        change absQM31 tab'.plain.val[l * 1024 + i]! = _
        rw [hacc l i hl hi]; rfl
    have czero : ∀ c < 10, CanonQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO).val[c]! := by
      intro c hc
      have hrep : (Array.repeat 10#usize aspis_core.field.QM31.ZERO).val = List.replicate 10 aspis_core.field.QM31.ZERO := rfl
      rw [hrep, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hc]
      exact qm31_zero_canon
    refine ⟨rfl, by change (0#u32).val ≤ 10; decide, czero, cclaim, (fun _ => 0), fun c hc => by simp at hc, fun _ => htab_inv, fun _ => eclaim, fun h => by simp at h⟩
  intro x hreach
  have hx : FoldLoopInv compose0 columns roundPoly x := by
    induction hreach with
    | refl => exact hinit
    | tail _ hstep ih =>
      exact fold_step_preserves_inv digest inst compose0 evalCompose roundPoly hcompose hpoly columns hcols ccols hrp _ _ ih hstep
  exact fold_inv_implies_nofire digest inst compose0 evalCompose roundPoly hcompose hpoly columns hcols ccols hpc hrp x hx

end FoldNoFireInternal

#print axioms folded_nofire_all
end Pin3Redo
