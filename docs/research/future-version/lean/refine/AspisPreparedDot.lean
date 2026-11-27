import AspisPreparedSum
import AspisRelationBytes
import AspisFastPairingRefine

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower AspisV8R15.ExactTowerBase
open fast_pairing
open scoped BigOperators

noncomputable section

def claimScalar {H : Type} (sem : r1_semantic.Verified H)
    (ys : Fin 29 → aspis_core.field.wide_exact.WideExact) (point : Usize) (l : Fin 29) : aspis_core.field.QM31 :=
  if h : point.val < 3 then arrayAt (arrayAt sem.claims ⟨point.val,h⟩) l
  else if point.val = 3 then arrayAt sem.extra l
  else if point.val = 4 then arrayAt sem.before_z1 l else (ys l).c0

/-- These are precisely the semantic scalar operands used by Prepared.new. -/
def CanonSem {H : Type} (sem : r1_semantic.Verified H) : Prop :=
  (∀ p l, CanonQM31 (arrayAt (arrayAt sem.claims p) l)) ∧
  (∀ l, CanonQM31 (arrayAt sem.extra l)) ∧
  (∀ l, CanonQM31 (arrayAt sem.before_z1 l))

def pairTail (g : Nat → aspis_core.field.wide_exact.WideExact)
    (s : Nat → aspis_core.field.QM31) : Nat → Nat → List EPair
  | 0,_ => []
  | n+1,i => (g i,s i)::pairTail g s n (i+1)

/-- Source control-flow join; the run-success premise is discharged by the bounded
canonical-operand accumulator theorem in prepared_claim_dot_refines. -/
theorem prepared_dot_loop_of_run {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (bytes : Slice U8)
    (ys : Fin 29 → aspis_core.field.wide_exact.WideExact)
    (hys : ∀ l : Fin 29, weights.field bytes (Usize.ofNat l.val (by scalar_tac)) = .ok (ys l))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (point : Usize)
    (n : Nat) (i : Usize) (hi : i.val+n = 29) (dot final : EbyKDot)
    (hrun : eDotRun dot (pairTail (fun j => if h : j < 29 then arrayAt g ⟨j,h⟩ else aspis_core.field.wide_exact.WideExact.ZERO)
      (fun j => if h : j < 29 then claimScalar sem ys point ⟨j,h⟩ else aspis_core.field.QM31.ZERO) n i.val) = .ok final) :
    verifier.prepared_claim_dot_loop D {start := i, «end» := 29#usize} sem bytes g point dot =
      (do let z ← EbyKDot.finish final; .ok (.Ok z)) := by
  induction n generalizing i dot with
  | zero =>
    have hd : dot = final := by simpa only [pairTail,eDotRun,Result.ok.injEq] using hrun
    subst dot
    have hn := usize_range_next_ge i 29#usize (by scalar_tac)
    unfold verifier.prepared_claim_dot_loop
    rw [loop]
    simp [verifier.prepared_claim_dot_loop.body,hn,Bind.bind,uncurry]
  | succ n ih =>
    have hil : i.val < (29#usize).val := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 29#usize hil (by scalar_tac)
    let l : Fin 29 := ⟨i.val,hil⟩
    have hy : weights.field bytes i = .ok (ys l) := by
      have he : Usize.ofNat l.val (by scalar_tac) = i := by apply UScalar.val_eq_imp; scalar_tac
      simpa only [he] using hys l
    dsimp only [l] at hy
    have hil29 : i.val < 29 := by scalar_tac
    simp only [pairTail,eDotRun,dif_pos hil29] at hrun
    have hpush : ∃ dot1, EbyKDot.push dot (arrayAt g l) (claimScalar sem ys point l) = .ok (.Ok (),dot1) ∧
      eDotRun dot1 (pairTail (fun j => if h : j < 29 then arrayAt g ⟨j,h⟩ else aspis_core.field.wide_exact.WideExact.ZERO)
        (fun j => if h : j < 29 then claimScalar sem ys point ⟨j,h⟩ else aspis_core.field.QM31.ZERO) n (i.val+1)) = .ok final := by
      -- A successful monadic sequence must have taken the Ok push branch.
      cases h : EbyKDot.push dot (arrayAt g l) (claimScalar sem ys point l) using Result.cases with
      | ret p =>
        rcases p with ⟨r,dot1⟩
        cases r with
        | Err e => simp [h,l,Bind.bind,uncurry] at hrun
        | Ok u => cases u; exact ⟨dot1,rfl,by simpa [h,l,Bind.bind,uncurry] using hrun⟩
      | vis e k => simp [h,l,Bind.bind,uncurry] at hrun
      | div => simp [h,l,Bind.bind,uncurry] at hrun
    obtain ⟨dot1,hpush,hrun1⟩ := hpush
    dsimp only [l] at hpush
    have ht := ih (Usize.wrapping_add i 1#usize) (by omega) dot1 (by simpa only [hin] using hrun1)
    unfold verifier.prepared_claim_dot_loop at ht ⊢
    rw [loop]
    simp only [verifier.prepared_claim_dot_loop.body,hn,Bind.bind,bind_ok,uncurry]
    have hp0 : 0#usize ≤ point := by scalar_tac
    by_cases hp : point.val < 3
    · have hp' : point ≤ 2#usize := by scalar_tac
      simp only [claimScalar,dif_pos hp] at hpush
      simp only [hp0,ite_true,hp',array_index_at sem.claims point hp,
        array_index_at _ i hil,bind_ok,Bind.bind,uncurry,array_index_at g i hil,hpush,
        core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
      simpa [verifier.prepared_claim_dot_loop.body,aspis_core.field.wide_exact.WideExact.impl.c0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,Bind.bind,uncurry,hp0,hp'] using ht
    · have hp' : ¬ point ≤ 2#usize := by scalar_tac
      by_cases hp3 : point.val = 3
      · simp only [claimScalar,dif_neg hp,if_pos hp3] at hpush
        simp only [hp0,ite_true,hp',ite_false,hp3,array_index_at _ i hil,bind_ok,Bind.bind,uncurry,
          array_index_at g i hil,hpush,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
        simpa [verifier.prepared_claim_dot_loop.body,aspis_core.field.wide_exact.WideExact.impl.c0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,Bind.bind,uncurry,hp0,hp',hp3] using ht
      · by_cases hp4 : point.val = 4
        · simp only [claimScalar,dif_neg hp,if_neg hp3,if_pos hp4] at hpush
          simp only [hp0,ite_true,hp',ite_false,hp3,hp4,array_index_at _ i hil,bind_ok,Bind.bind,uncurry,
            array_index_at g i hil,hpush,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
          simpa [verifier.prepared_claim_dot_loop.body,aspis_core.field.wide_exact.WideExact.impl.c0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,Bind.bind,uncurry,hp0,hp',hp3,hp4] using ht
        · simp only [claimScalar,dif_neg hp,if_neg hp3,if_neg hp4] at hpush
          simp only [hp0,ite_true,hp',ite_false,hp3,hp4,hy,aspis_core.field.wide_exact.WideExact.impl.c0,
            bind_ok,Bind.bind,uncurry,array_index_at g i hil,hpush,
            core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
          simpa [verifier.prepared_claim_dot_loop.body,aspis_core.field.wide_exact.WideExact.impl.c0,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,Bind.bind,uncurry,hp0,hp',hp3,hp4] using ht


theorem pairTail_ofFn (g : Nat → aspis_core.field.wide_exact.WideExact)
    (s : Nat → aspis_core.field.QM31) (n i : Nat) :
    pairTail g s n i = List.ofFn (fun j : Fin n => (g (i+j.val),s (i+j.val))) := by
  induction n generalizing i with
  | zero => simp [pairTail]
  | succ n ih => simp [pairTail,List.ofFn_succ,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def claimY {H : Type} (sem : r1_semantic.Verified H) (ys : Fin 29 → WideExact)
    (point : Usize) (l : Fin 29) : WideExact :=
  if h : point.val < 3 then algebraMap QM31Exact WideExact (absQM31 (arrayAt (arrayAt sem.claims ⟨point.val,h⟩) l))
  else if point.val = 3 then algebraMap QM31Exact WideExact (absQM31 (arrayAt sem.extra l))
  else if point.val = 4 then algebraMap QM31Exact WideExact (absQM31 (arrayAt sem.before_z1 l))
  else algebraMap QM31Exact WideExact (ys l).re

/-- The caller's 29 pushes are canonical and below 4096, proved here rather than
exported as an unproved caller condition. No digest contract is needed. -/
theorem prepared_claim_dot_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem)
    (bytes : Slice U8) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ bytes.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk bytes l.val)) = some (ys l))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (hg : ∀ l, CanonE (arrayAt g l)) (point : Usize) :
    ∃ z, verifier.prepared_claim_dot D sem bytes g point = .ok (.Ok z) ∧ CanonE z ∧
      absE z = ∑ l : Fin 29, absE (arrayAt g l) * claimY sem ys point l := by
  have hreads : ∀ l : Fin 29, ∃ y, weights.field bytes (Usize.ofNat l.val (by scalar_tac)) = .ok y ∧
      CanonE y ∧ absE y = ys l := by
    intro l
    apply field_read_refines bytes (Usize.ofNat l.val (by scalar_tac)) (by scalar_tac)
      (by have := l.isLt; scalar_tac) (ys l)
    simpa using hbytes l
  choose raw hraw craw eraw using hreads
  have hs : ∀ l : Fin 29, CanonQM31 (claimScalar sem raw point l) := by
    intro l
    unfold claimScalar
    split
    · exact hsem.1 _ _
    · split
      · exact hsem.2.1 _
      · split
        · exact hsem.2.2 _
        · exact (craw l).1
  have es : ∀ l : Fin 29, algebraMap QM31Exact WideExact (absQM31 (claimScalar sem raw point l)) =
      claimY sem ys point l := by
    intro l
    unfold claimScalar claimY
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [← eraw l]; rfl
  obtain ⟨s,z,hrun,hfinish,hvalue,cz,ez⟩ := pairing_edot_fin_refines
    (fun l : Fin 29 => arrayAt g l) (claimScalar sem raw point) hg hs (by omega)
  have hr : eDotRun ⟨⟨Array.repeat 4#usize 0#u64⟩,
      ⟨Array.repeat 4#usize 0#u64⟩,0#usize⟩
      (pairTail (fun j => if h : j < 29 then arrayAt g ⟨j,h⟩ else aspis_core.field.wide_exact.WideExact.ZERO)
      (fun j => if h : j < 29 then claimScalar sem raw point ⟨j,h⟩ else aspis_core.field.QM31.ZERO) 29 0) = .ok s := by
    rw [pairTail_ofFn]
    simpa only [EbyKDot.new,canonical.Dot.new,bind_ok,Nat.zero_add,Fin.isLt,dif_pos,Fin.eta] using hrun
  have ht := prepared_dot_loop_of_run D sem bytes raw hraw g point 29 0#usize (by scalar_tac) _ s hr
  refine ⟨z,?_,cz,?_⟩
  · simpa [verifier.prepared_claim_dot,EbyKDot.new,canonical.Dot.new,hfinish] using ht
  · rw [ez]
    unfold AspisR1.RoundPairing.dot
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun v => absE (arrayAt g l) * v) (es l)

#print axioms prepared_dot_loop_of_run
#print axioms pairTail_ofFn
#print axioms prepared_claim_dot_refines
end
end AspisRefine.Relation
