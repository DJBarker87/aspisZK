import CommitEquiv
import MonoContinuation
set_option linter.unusedSimpArgs false
noncomputable section
namespace V2.ClientProof.Interval.Split
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output Total reversals subtreeSize)
open V2.ClientProof.Dispatch (work branch receive send)
open Coupling Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.maxSteps 140

def DropTransparent : Prop :=
  ∀ (T : Type) (x : T), AspisV2Client.core.mem.drop x = .ok ()

def thenOk {A B : Type} (m : Result (core.result.Result A verifier.Error))
    (k : A → Result (core.result.Result B verifier.Error)) :
    Result (core.result.Result B verifier.Error) :=
  Std.bind m fun r =>
    match r with
    | .Err e => ok (.Err e)
    | .Ok a => k a

theorem thenOk_bind {X A B : Type} (m : Result X)
    (f : X → Result (core.result.Result A verifier.Error))
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk (Std.bind m f) k = Std.bind m (fun x => thenOk (f x) k) := by
  unfold thenOk
  exact Std.bind_assoc m f _

theorem thenOk_ok {A B : Type} (a : A)
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk (ok (core.result.Result.Ok a)) k = k a := by
  simp only [thenOk, bind_ok]

theorem thenOk_err {A B : Type} (e : verifier.Error)
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk (ok (core.result.Result.Err e)) k = ok (core.result.Result.Err e) := by
  simp only [thenOk, bind_ok]

theorem thenOk_break {A B : Type} (res : core.result.Result Never verifier.Error)
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      A (core.convert.FromSame verifier.Error) res) k =
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      B (core.convert.FromSame verifier.Error) res := by
  cases res with
  | Ok inf => cases inf
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, thenOk_err]

theorem thenOk_if {A B : Type} (c : Bool)
    (m1 m2 : Result (core.result.Result A verifier.Error))
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk (if c then m1 else m2) k = if c then thenOk m1 k else thenOk m2 k := by
  cases c <;> rfl

theorem thenOk_option {X A B : Type} (o : Option X)
    (mNone : Result (core.result.Result A verifier.Error))
    (fSome : X → Result (core.result.Result A verifier.Error))
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk (match o with | none => mNone | some x => fSome x) k =
    match o with | none => thenOk mNone k | some x => thenOk (fSome x) k := by
  cases o <;> rfl

theorem thenOk_as_try {A B : Type} (m : Result (core.result.Result A verifier.Error))
    (k : A → Result (core.result.Result B verifier.Error)) :
    thenOk m k = (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue a => k a
      | .Break res =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          B (core.convert.FromSame verifier.Error) res) := by
  unfold thenOk
  congr 1; funext r
  cases r with
  | Ok a => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem thenOk_assoc {A B C : Type} (m : Result (core.result.Result A verifier.Error))
    (f : A → Result (core.result.Result B verifier.Error))
    (g : B → Result (core.result.Result C verifier.Error)) :
    thenOk (thenOk m f) g = thenOk m (fun a => thenOk (f a) g) := by
  unfold thenOk
  rw [Std.bind_assoc]
  congr 1; funext r
  cases r with
  | Err e => simp only [bind_ok]
  | Ok a => rfl

theorem encode_record_err_semantic (row : U8) (payload : Slice U8) (e : verifier.Error)
    (h : f5w24_format.encode_record_f5 row payload = .ok (.Err e)) :
    e = verifier.Error.Semantic := by
  unfold f5w24_format.encode_record_f5 at h
  obtain ⟨o, _, h⟩ := V2.ClientProof.Interval.returned h
  cases o with
  | none => exact (core.result.Result.Err.inj (Result.ok_injective h)).symm
  | some p =>
    cases p with
    | mk tag size =>
      simp only [uncurry] at h
      split at h
      · exact (core.result.Result.Err.inj (Result.ok_injective h)).symm
      · simp only [lift, bind_ok] at h
        obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
        obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
        obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
        simp at h

theorem absorb_sample_err_semantic (row : U8) (payload : Slice U8)
    (st : Array U8 32#usize) (sb : Output)
    (e : verifier.Error) (st1 : Array U8 32#usize) (sb1 : Output)
    (h : commit_helpers.absorb_sample Host.Insts.Aspis_coreDigestDigest32 () row payload st sb =
      .ok (.Err e, st1, sb1)) :
    e = verifier.Error.Semantic := by
  unfold commit_helpers.absorb_sample at h
  obtain ⟨r, hr, h⟩ := V2.ClientProof.Interval.returned h
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
    obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
    obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
    obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
    obtain ⟨_, _, h⟩ := V2.ClientProof.Interval.returned h
    simp at h
  | Err e' =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    have he := core.result.Result.Err.inj (congrArg Prod.fst (Result.ok_injective h))
    rw [← he]
    exact encode_record_err_semantic row payload e' hr

theorem absorb_sample_c1_eq :
    @ProverSessionC1.finish_c1.absorb_sample = @commit_helpers.absorb_sample := rfl

theorem absorb_sample_c2_eq :
    @ProverSessionC2.finish_c2.absorb_sample = @commit_helpers.absorb_sample := rfl

theorem finish_c2_closure_eq (r : core.result.Result aspis_core.field.quintic.Quintic Unit) :
    core.result.Result.map_err
      ProverSessionC2.finish_c2.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError r () =
    core.result.Result.map_err
      (commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
        Host.Insts.Aspis_coreDigestDigest32) r () := by
  cases r <;> rfl

theorem empty_rows_loop_eq :
    ∀ (k : Nat) (row : U8), 16 - row.val = k → row.val ≤ 16 →
      ∀ (st : Array U8 32#usize) (sb : Output) (wide : Array aspis_core.field.quintic.Quintic 17#usize),
      Std.bind (ProverSessionC2.finish_c2_loop st sb wide row)
        (fun (st1, sb1, w1, r) => ok (r, st1, sb1, w1)) =
      Std.bind (commit_helpers.empty_rows_loop Host.Insts.Aspis_coreDigestDigest32 () st sb wide row)
        (fun (st1, sb1, w1, rowEnd) =>
          if rowEnd != 16#u8
          then ok (core.result.Result.Err verifier.Error.Semantic, st1, sb1, w1)
          else ok (core.result.Result.Ok (), st1, sb1, w1)) := by
  intro k
  induction k with
  | zero =>
    intro row hk hle st sb wide
    have erow : row = 16#u8 := UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq]; omega)
    subst erow
    unfold ProverSessionC2.finish_c2_loop commit_helpers.empty_rows_loop
    rw [loop.eq_1, loop.eq_1]
    simp only [ProverSessionC2.finish_c2_loop.body, commit_helpers.empty_rows_loop.body,
      show ¬ (16#u8 < 16#u8) by decide, show (16#u8 != 16#u8) = false by decide,
      Bool.false_eq_true, ite_false, bind_ok, uncurry]
  | succ k ih =>
    intro row hk hle st sb wide
    have hlt : row < 16#u8 := by change row.val < 16; omega
    have hne : (row != 16#u8) = true := by
      rw [bne_iff_ne]; intro heq; rw [heq] at hlt; exact (by decide : ¬ (16#u8 < 16#u8)) hlt
    unfold ProverSessionC2.finish_c2_loop commit_helpers.empty_rows_loop
    rw [loop.eq_1, loop.eq_1]
    conv_lhs => arg 1; arg 1; dsimp only; rw [ProverSessionC2.finish_c2_loop.body]
    conv_rhs => arg 1; arg 1; dsimp only; rw [commit_helpers.empty_rows_loop.body]
    simp only [hlt, ite_true, lift, bind_ok, absorb_sample_c2_eq, Std.bind_assoc]
    generalize habs : commit_helpers.absorb_sample Host.Insts.Aspis_coreDigestDigest32 ()
      row (Array.to_slice (Std.Array.empty U8)) st sb = absRes
    cases absRes with
    | div => simp only [bind_div]
    | vis e c => cases e; simp only [bind_vis]; congr 1; funext x; cases x
    | ret res =>
      obtain ⟨r, st1, sb1⟩ := res
      simp only [bind_ok, uncurry]
      cases r with
      | Err e =>
        have he := absorb_sample_err_semantic row _ st sb e st1 sb1 habs
        subst he
        simp only [bind_ok, uncurry, hne, ite_true]
      | Ok v =>
        simp only [lift, bind_ok, Std.bind_assoc]
        congr 1; funext a3
        have hinc : (U8.wrapping_add row 1#u8).val = row.val + 1 := by
          rw [U8.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
        exact ih (U8.wrapping_add row 1#u8) (by omega) (by omega) st1 sb1 a3

theorem empty_rows_eq (st : Array U8 32#usize) (sb : Output)
    (wide : Array aspis_core.field.quintic.Quintic 17#usize) :
    Std.bind (ProverSessionC2.finish_c2_loop st sb wide 5#u8)
      (fun (st1, sb1, w1, r) => ok (r, st1, sb1, w1)) =
    commit_helpers.empty_rows Host.Insts.Aspis_coreDigestDigest32 () st sb wide :=
  empty_rows_loop_eq 11 5#u8 rfl (by decide) st sb wide

def runSplit (w : WorkerScratch24) (op : Coordinator.Next ProverSessionC1) :
    Result (core.result.Result (Output × Array Usize 4#usize) verifier.Error) :=
  thenOk op fun (x, a, sa) =>
    thenOk (do let (a1, _) ← c1_subtrees_range_24 w a.deref sa 0#usize 2048#usize; ok a1) fun va =>
      thenOk (ProverSessionC1.finish_c1 x va.deref) fun (y, b, sb) =>
        thenOk (do let (a2, _) ← c2_subtrees_range_24 w b.deref sb 0#usize 2048#usize; ok a2) fun vb =>
          thenOk (ProverSessionC2.finish_c2 y vb.deref) fun (z, c, sc) =>
            thenOk (do let (a3, _) ← folded_subtrees_range_24 w c.deref sc 0#usize 8192#usize; ok a3) fun vc =>
              ProverSessionFolded.finish_folded z vc.deref

theorem finishFoldedEq (drop : DropTransparent) (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (c1_salt c2_salt folded_salt : Seed)
    (c1_tree c2_tree : PrunedArityTree)
    (base_coeffs : Decoding.Base) (h1_coeffs h2_coeffs d_coeffs : Decoding.Q)
    (sem_bytes ood_bytes : Output) (inactive_bytes : Array U8 40#usize) (c0_bytes : Output)
    (gp : Array aspis_core.field.decic.Decic 30#usize)
    (wt : f5w24_weights.PointWeightsF5W24)
    (weights : alloc.vec.Vec aspis_core.field.quintic.Quintic)
    (alpha0 : aspis_core.field.decic.Decic)
    (q : alloc.vec.Vec aspis_core.field.decic.Decic)
    (q1 : alloc.vec.Vec aspis_core.field.decic.Decic)
    (w1 : alloc.vec.Vec aspis_core.field.decic.Decic)
    (t3 : f5w24_verify.TranscriptF5 Host) :
    (do
      let q1_packed ← serialize_q1_packed q1.deref
      thenOk (do let (a3, _) ← folded_subtrees_range_24 w q1_packed.deref folded_salt 0#usize 8192#usize; ok a3)
        fun vc => ProverSessionFolded.finish_folded {
          «public» := pub, c1_salt_seed := c1_salt, c2_salt_seed := c2_salt,
          folded_salt_seed := folded_salt, c1_tree := c1_tree, c2_tree := c2_tree,
          base_coeffs := base_coeffs, h1_coeffs := h1_coeffs, h2_coeffs := h2_coeffs,
          d_coeffs := d_coeffs, sem_bytes := sem_bytes, ood_bytes := ood_bytes,
          inactive_bytes := inactive_bytes, c0_bytes := c0_bytes, gp := gp,
          w := wt, weights := weights, alpha0 := alpha0, q1 := q1, w1 := w1, t := t3
        } vc.deref) =
    (do
      let r1 ← commit_folded_g Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 q1.deref folded_salt
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | .Continue val1 =>
        let folded_root ← PrunedArityTree.root val1
        AspisV2Client.core.mem.drop q
        let c1 ← round_poly_gg q1.deref w1.deref
        AspisV2Client.core.mem.drop w1
        let d6 ← Array.index_usize c1 0#usize
        let d7 ← Array.index_usize c1 1#usize
        let d8 ← Array.index_usize c1 2#usize
        let d9 ← Array.index_usize c1 3#usize
        let d10 ← Array.index_usize c1 5#usize
        let d11 ← Array.index_usize c1 6#usize
        let s18 ← lift (Array.to_slice (Array.make 6#usize [d6, d7, d8, d9, d10, d11]))
        let c1_bytes ← encode_g_slice s18
        let i1 := alloc.vec.Vec.len c1_bytes
        let i2 ← lift (Usize.wrapping_add 32#usize i1)
        let payload33 := alloc.vec.Vec.with_capacity U8 i2
        let s19 ← lift (Array.to_slice folded_root)
        let payload331 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload33 s19
        let payload332 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload331 c1_bytes.deref
        let (alpha1, tf) ← f5w24_verify.TranscriptF5.scalar_g Host.Insts.Aspis_coreDigestDigest32 t3 33#u8 payload332.deref false
        let final_message ← f5w24_rank.fold_g q1.deref alpha1 false
        let final_bytes ← encode_g_slice final_message.deref
        let (r2, tf1) ← f5w24_verify.TranscriptF5.queries Host.Insts.Aspis_coreDigestDigest32 tf 34#u8 final_bytes.deref
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | .Continue val2 =>
          let s24 ← lift (Array.to_slice (Std.Array.empty U8))
          let _ ← f5w24_verify.TranscriptF5.scalar_f Host.Insts.Aspis_coreDigestDigest32 tf1 35#u8 s24 false
          let d12 ← Array.index_usize gp 27#usize
          let d13 ← Array.index_usize gp 28#usize
          let d14 ← Array.index_usize gp 29#usize
          let s26 ← lift (Array.to_slice val2)
          let ranks ← f5w24_rank.ranks_joint_g wt weights.deref
            (Array.make 3#usize [d12, d13, d14]) (Array.make 2#usize [alpha0, alpha1]) s26
          let b ← f5w24_rank.hiding_rank_f5 ranks d12 d13
          if b then
            let s27 ← lift (Array.to_slice val2)
            let r3 ← f5w24_rank.trace_guard_w24 wt s27 3#usize
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | .Continue _ =>
              let i3 ← f5w24_format.OFF_CERTIFICATE
              let «prefix» := alloc.vec.Vec.with_capacity U8 i3
              let s28 ← lift (Array.to_slice f5w24_format.MAGIC)
              let prefix1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «prefix» s28
              let i4 ← transport.Variant.tag transport.Variant.S2
              let prefix2 ← alloc.vec.Vec.push prefix1 i4
              let s29 ← lift (Array.to_slice (Array.repeat 7#usize 0#u8))
              let prefix3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix2 s29
              let prefix4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix3 sem_bytes.deref
              let prefix5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix4 ood_bytes.deref
              let s32 ← lift (Array.to_slice inactive_bytes)
              let prefix6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix5 s32
              let prefix7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix6 c0_bytes.deref
              let s34 ← lift (Array.to_slice folded_root)
              let prefix8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix7 s34
              let prefix9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix8 c1_bytes.deref
              let prefix10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix9 final_bytes.deref
              let (r4, prefix11) ← append_openings Host.Insts.Aspis_coreDigestDigest32 () prefix10
                val2 base_coeffs h1_coeffs h2_coeffs d_coeffs q1.deref c1_salt c2_salt folded_salt
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | .Continue _ =>
                append_paths Host.Insts.Aspis_coreDigestDigest32 pub () true w.shared1024 hiC
                  c1_salt c2_salt folded_salt c1_tree base_coeffs d_coeffs c2_tree
                  h1_coeffs h2_coeffs val1 q1 val2 ranks prefix11
              | .Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
          else ok (.Err verifier.Error.Rejected)
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual) := by
  have hsh1024 := (worker_unpack w hw).1
  rw [← foldedCommitEquiv hash calls w hw q1.deref folded_salt]
  simp only [thenOk, Std.bind_assoc]
  congr 1; funext q1_packed
  congr 1; funext ⟨res, last⟩
  cases res with
  | Err e =>
    simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok out =>
    simp only [uncurry, bind_ok, ProverSessionFolded.finish_folded, hsh1024, subtreeSize, hhiC,
      branch_ok, Std.bind_assoc]
    congr 1; funext top
    cases top with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok leaves =>
      simp only [branch_ok, bind_ok, Std.bind_assoc]
      congr 1; funext o
      cases o with
      | none =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | some tree =>
        have hdrop : ∀ {T : Type} (x : T), AspisV2Client.core.mem.drop x = .ok () := fun x => drop _ x
        simp only [bind_ok, branch_ok]
        congr 1; funext folded_root
        simp only [hdrop, bind_ok, lift]; rfl

theorem finishC2Eq (drop : DropTransparent) (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (c1_salt c2_salt folded_salt : Seed)
    (c1_tree : PrunedArityTree)
    (state4 : Array U8 32#usize) (sem_bytes5 : Output)
    (wide4 : Array aspis_core.field.quintic.Quintic 17#usize)
    (base_rows : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
    (base_coeffs : Decoding.Base)
    (d_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
    (d_coeffs : Decoding.Q)
    (h1_rows h2_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
    (h1_coeffs h2_coeffs : Decoding.Q) :
    (do
      let c2_packed ← serialize_c2_packed h1_coeffs h2_coeffs
      thenOk (do let (a2, _) ← c2_subtrees_range_24 w c2_packed.deref c2_salt 0#usize 2048#usize; ok a2)
        fun vb =>
          thenOk (ProverSessionC2.finish_c2 {
            «public» := pub, c1_salt_seed := c1_salt, c2_salt_seed := c2_salt,
            folded_salt_seed := folded_salt, c1_tree := c1_tree, state := state4,
            sem_bytes := sem_bytes5, wide := wide4, base_rows := base_rows,
            base_coeffs := base_coeffs, d_rows := d_rows, d_coeffs := d_coeffs,
            h1_rows := h1_rows, h2_rows := h2_rows, h1_coeffs := h1_coeffs,
            h2_coeffs := h2_coeffs
          } vb.deref) fun (z, c, sc) =>
            thenOk (do let (a3, _) ← folded_subtrees_range_24 w c.deref sc 0#usize 8192#usize; ok a3)
              fun vc => ProverSessionFolded.finish_folded z vc.deref) =
    (do
      let r4 ← commit_c2_f5 Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 h1_coeffs h2_coeffs c2_salt
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf4 with
      | .Continue val4 =>
        let c2_root ← PrunedArityTree.root val4
        let s10 ← lift (Array.to_slice c2_root)
        let (r5, state5, sem_bytes6) ←
          commit_helpers.absorb_sample Host.Insts.Aspis_coreDigestDigest32 () 4#u8 s10 state4 sem_bytes5
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | .Continue val5 =>
          let wide5 ← Array.update wide4 12#usize val5
          let (r6, state6, sem_bytes7, wide6) ←
            commit_helpers.empty_rows Host.Insts.Aspis_coreDigestDigest32 () state5 sem_bytes6 wide5
          let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf6 with
          | .Continue _ =>
            let mask_sum ← cube_sum_f d_coeffs
            let a3 ← aspis_core.field.quintic.Quintic.to_le_bytes mask_sum
            let s11 ← lift (Array.to_slice a3)
            let (r7, state7, sem_bytes8) ←
              commit_helpers.absorb_sample Host.Insts.Aspis_coreDigestDigest32 () 16#u8 s11 state6 sem_bytes7
            let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf7 with
            | .Continue val6 =>
              let wide7 ← Array.update wide6 11#usize val6
              let (r8, state8, sem_bytes9) ←
                prove_sumcheck_f5 Host.Insts.Aspis_coreDigestDigest32 () state7 sem_bytes8 mask_sum
                  { base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows } pub wide7 d_coeffs
              let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf8 with
              | .Continue val7 =>
                let (alpha, final_val) := val7
                let claims ← point_claims_f5 { base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows } alpha
                AspisV2Client.core.mem.drop ({ base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows } : ColumnsRef)
                let r9 ← aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide7
                let r10 ← core.result.Result.map_err
                  (commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError Host.Insts.Aspis_coreDigestDigest32) r9 ()
                let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r10
                match cf9 with
                | .Continue val8 =>
                  let q4 ← mask_at d_coeffs alpha
                  let q5 ← Array.index_usize wide7 11#usize
                  let q6 ← aspis_core.field.quintic.Quintic.mul q5 val8
                  let q7 ← aspis_core.field.quintic.Quintic.add q4 q6
                  let b ← core.cmp.PartialEq.ne.trait_default
                    aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic final_val q7
                  if b then ok (.Err verifier.Error.Semantic)
                  else
                    let payload25 ← claim_payload base_coeffs h1_coeffs h2_coeffs d_coeffs alpha claims
                    let r11 ← f5w24_format.encode_record_f5 27#u8 payload25.deref
                    let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r11
                    match cf10 with
                    | .Continue val9 =>
                      let o ← f5w24_verify.sample_ood_f_simul Host.Insts.Aspis_coreDigestDigest32 state8 val9.deref ()
                      match o with
                      | none => ok (.Err verifier.Error.Rejected)
                      | some x =>
                        let (a4, state31) := x
                        let z0 ← Array.index_usize a4 0#usize
                        let z1 ← Array.index_usize a4 1#usize
                        let z2 ← Array.index_usize a4 2#usize
                        let sem_bytes10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sem_bytes9 val9.deref
                        prove_opening Host.Insts.Aspis_coreDigestDigest32 pub () true w.shared1024 hiC
                          c1_salt c2_salt folded_salt c1_tree base_coeffs d_coeffs val4
                          h1_coeffs h2_coeffs sem_bytes10 state31 alpha z0 z1 z2
                    | .Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
                | .Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
              | .Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual) := by
  rw [← c2CommitEquiv hash calls w hw h1_coeffs h2_coeffs c2_salt]
  simp only [thenOk_bind, Std.bind_assoc]
  congr 1; funext c2_packed
  simp only [thenOk, Std.bind_assoc]
  congr 1; funext ⟨res, last⟩
  cases res with
  | Err e =>
    simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok out =>
    simp only [uncurry, bind_ok, ProverSessionC2.finish_c2, Std.bind_assoc]
    congr 1; funext top
    cases top with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok leaves =>
      simp only [branch_ok, bind_ok, Std.bind_assoc]
      congr 1; funext o
      cases o with
      | none =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | some c2_tree =>
        simp only [bind_ok, branch_ok]
        change thenOk _ _ = _
        simp only [absorb_sample_c2_eq, thenOk_bind, lift, bind_ok, drop, prove_opening]
        congr 1; funext c2_root
        congr 1; funext ⟨r5, state5, sem_bytes6⟩
        simp only [uncurry, thenOk_bind]
        congr 1; funext cf5; cases cf5 with
        | Break res => exact thenOk_break res _
        | Continue val5 =>
          simp only [thenOk_bind]
          congr 1; funext wide5
          have hemp := empty_rows_eq state5 sem_bytes6 wide5
          rw [← hemp, Std.bind_assoc]
          simp only [thenOk_bind]
          congr 1; funext ⟨state6, sem_bytes7, wide6, r6⟩
          simp only [uncurry, bind_ok, thenOk_bind]
          congr 1; funext cf6; cases cf6 with
          | Break res => exact thenOk_break res _
          | Continue _ =>
            simp only [thenOk_bind, lift, bind_ok]
            congr 1; funext mask_sum; congr 1; funext a3
            congr 1; funext ⟨r7, state7, sem_bytes8⟩
            simp only [uncurry, thenOk_bind]
            congr 1; funext cf7; cases cf7 with
            | Break res => exact thenOk_break res _
            | Continue val6 =>
              simp only [thenOk_bind]
              congr 1; funext wide7
              congr 1; funext ⟨r8, state8, sem_bytes9⟩
              simp only [uncurry, thenOk_bind]
              congr 1; funext cf8; cases cf8 with
              | Break res => exact thenOk_break res _
              | Continue val7 =>
                obtain ⟨alpha, final_val⟩ := val7
                have hdrop : ∀ {T : Type} (x : T), AspisV2Client.core.mem.drop x = .ok () := fun x => drop _ x
                simp only [uncurry, thenOk_bind, hdrop, bind_ok]
                congr 1; funext claims; congr 1; funext r9
                rw [finish_c2_closure_eq]
                congr 1; funext r10
                congr 1; funext cf9; cases cf9 with
                | Break res => exact thenOk_break res _
                | Continue val8 =>
                  simp only [thenOk_bind, thenOk_if]
                  congr 1; funext q4; congr 1; funext q5; congr 1; funext q6
                  congr 1; funext q7; congr 1; funext b
                  cases b with
                  | true => simp only [ite_true, thenOk_err]
                  | false =>
                    simp only [Bool.false_eq_true, ite_false, thenOk_bind]
                    congr 1; funext payload25; congr 1; funext r11
                    congr 1; funext cf10; cases cf10 with
                    | Break res => exact thenOk_break res _
                    | Continue val9 =>
                      simp only [thenOk_bind, thenOk_option]
                      congr 1; funext oOod
                      cases oOod with
                      | none => simp only [thenOk_err]
                      | some x =>
                        obtain ⟨a4, state31⟩ := x
                        simp only [uncurry, thenOk_bind, lift, bind_ok]
                        congr 1; funext z0; congr 1; funext z1; congr 1; funext z2
                        congr 1; funext sem_bytes10
                        congr 1; funext ep0; congr 1; funext ep1; congr 1; funext y2
                        congr 1; funext iOod; congr 1; funext v0; congr 1; funext ob1
                        congr 1; funext v1; congr 1; funext ob2; congr 1; funext v2
                        congr 1; funext ob3; congr 1; funext t0
                        congr 1; funext ⟨gp, t1⟩
                        simp only [uncurry, thenOk_bind]
                        congr 1; funext q
                        congr 1; funext rWt
                        congr 1; funext cfWt; cases cfWt with
                        | Break res => exact thenOk_break res _
                        | Continue valWt =>
                          simp only [thenOk_bind, lift, bind_ok]
                          congr 1; funext inact; congr 1; funext inactB
                          congr 1; funext ⟨kappa, t2⟩
                          simp only [uncurry, thenOk_bind]
                          congr 1; funext weights
                          congr 1; funext c0; congr 1; funext d0; congr 1; funext d1
                          congr 1; funext d2; congr 1; funext d3; congr 1; funext d4
                          congr 1; funext d5; congr 1; funext c0B
                          congr 1; funext ⟨alpha0, t3⟩
                          simp only [uncurry, thenOk_bind]
                          congr 1; funext q1
                          congr 1; funext w1
                          have h := finishFoldedEq drop hash calls w hw hiC hhiC pub c1_salt c2_salt
                            folded_salt c1_tree c2_tree base_coeffs h1_coeffs h2_coeffs d_coeffs
                            sem_bytes10 ob3 inactB c0B gp valWt weights alpha0 q q1 w1 t3
                          simp only [thenOk_bind, thenOk_ok, thenOk, uncurry, hdrop, bind_ok, lift, Std.bind_assoc] at h ⊢
                          exact h

theorem finishC1Eq (drop : DropTransparent) (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (public_bytes : Output) (c1_salt c2_salt folded_salt : Seed)
    (noised : aspis_statement.pool_v1.f5w24_trace.Trace24)
    (base_rows : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
    (base_coeffs : Decoding.Base)
    (d_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
    (d_coeffs : Decoding.Q)
    (h1_pad_rows h2_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize) :
    (do
      let c1_packed ← serialize_c1_packed base_coeffs d_coeffs
      thenOk (do let (a1, _) ← c1_subtrees_range_24 w c1_packed.deref c1_salt 0#usize 2048#usize; ok a1)
        fun va =>
          thenOk (ProverSessionC1.finish_c1 {
            «public» := pub, public_bytes := public_bytes, c1_salt_seed := c1_salt,
            c2_salt_seed := c2_salt, folded_salt_seed := folded_salt, noised := noised,
            base_rows := base_rows, base_coeffs := base_coeffs, d_rows := d_rows,
            d_coeffs := d_coeffs, h1_pad_rows := h1_pad_rows, h2_pad_rows := h2_pad_rows
          } va.deref) fun (y, b, sb) =>
            thenOk (do let (a2, _) ← c2_subtrees_range_24 w b.deref sb 0#usize 2048#usize; ok a2)
              fun vb =>
                thenOk (ProverSessionC2.finish_c2 y vb.deref) fun (z, c, sc) =>
                  thenOk (do let (a3, _) ← folded_subtrees_range_24 w c.deref sc 0#usize 8192#usize; ok a3)
                    fun vc => ProverSessionFolded.finish_folded z vc.deref) =
    (do
      let r15 ← commit_c1_f5 Host.Insts.Aspis_coreDigestDigest32 () true w.shared1024 base_coeffs d_coeffs c1_salt
      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
      match cf8 with
      | .Continue val8 =>
        commit_helpers Host.Insts.Aspis_coreDigestDigest32 pub () true w.shared1024 hiC
          c1_salt c2_salt folded_salt val8 base_coeffs d_coeffs public_bytes noised
          base_rows d_rows h1_pad_rows h2_pad_rows
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Output × Array Usize 4#usize) (core.convert.FromSame verifier.Error) residual) := by
  rw [← c1CommitEquiv hash calls w hw base_coeffs d_coeffs c1_salt]
  simp only [thenOk_bind, Std.bind_assoc]
  congr 1; funext c1_packed
  simp only [thenOk, Std.bind_assoc]
  congr 1; funext ⟨res, last⟩
  cases res with
  | Err e =>
    simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok out =>
    simp only [uncurry, bind_ok, ProverSessionC1.finish_c1, Std.bind_assoc]
    congr 1; funext top
    cases top with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok leaves =>
      simp only [branch_ok, bind_ok, Std.bind_assoc]
      congr 1; funext o
      cases o with
      | none =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | some c1_tree =>
        simp only [bind_ok, branch_ok]
        change thenOk _ _ = _
        simp only [commit_helpers, absorb_sample_c1_eq, thenOk_bind, lift, bind_ok]
        congr 1; funext c1_root; congr 1; funext iSem; congr 1; funext sem1
        congr 1; funext state0
        congr 1; funext ⟨r0, st1, sb2⟩
        simp only [uncurry, thenOk_bind]
        congr 1; funext cf0; cases cf0 with
        | Break res => exact thenOk_break res _
        | Continue val0 =>
          simp only [thenOk_bind, lift, bind_ok]
          congr 1; funext ⟨_, ib0⟩
          simp only [uncurry, thenOk_bind]
          congr 1; funext ⟨r1, st2, sb3⟩
          simp only [uncurry, thenOk_bind]
          congr 1; funext cf1; cases cf1 with
          | Break res => exact thenOk_break res _
          | Continue val1 =>
            simp only [thenOk_bind, lift, bind_ok]
            congr 1; funext ⟨_, ib1⟩
            simp only [uncurry, thenOk_bind]
            congr 1; funext ⟨r2, st3, sb4⟩
            simp only [uncurry, thenOk_bind]
            congr 1; funext cf2; cases cf2 with
            | Break res => exact thenOk_break res _
            | Continue val2 =>
              simp only [thenOk_bind, lift, bind_ok]
              congr 1; funext ⟨_, ib2⟩
              simp only [uncurry, thenOk_bind]
              congr 1; funext ⟨r3, st4, sb5⟩
              simp only [uncurry, thenOk_bind]
              congr 1; funext cf3; cases cf3 with
              | Break res => exact thenOk_break res _
              | Continue val3 =>
                simp only [thenOk_bind]
                congr 1; funext ⟨_, ib3⟩
                simp only [uncurry, thenOk_bind]
                have hdrop : ∀ {T : Type} (x : T), AspisV2Client.core.mem.drop x = .ok () := fun x => drop _ x
                cases pub.payment with
                | PrivateTransfer _ =>
                  simp only [thenOk_bind, hdrop, bind_ok]
                  congr 1; funext q0; congr 1; funext q1
                  congr 1; funext h1a; congr 1; funext h1r
                  congr 1; funext q2; congr 1; funext q3
                  congr 1; funext h2a; congr 1; funext h2r
                  congr 1; funext a1; congr 1; funext a2
                  have h := finishC2Eq drop hash calls w hw hiC hhiC pub c1_salt c2_salt folded_salt
                    c1_tree st4 sb5 (ib3 val3) base_rows base_coeffs d_rows d_coeffs h1r h2r a1 a2
                  simp only [thenOk_bind, thenOk_ok, thenOk, uncurry, hdrop, bind_ok, lift, Std.bind_assoc] at h ⊢
                  exact h
                | Withdrawal _ =>
                  simp only [thenOk_bind, hdrop, bind_ok]
                  congr 1; funext q0; congr 1; funext q1
                  congr 1; funext h1a; congr 1; funext h1r
                  congr 1; funext q2; congr 1; funext q3
                  congr 1; funext h2a; congr 1; funext h2r
                  congr 1; funext a1; congr 1; funext a2
                  have h := finishC2Eq drop hash calls w hw hiC hhiC pub c1_salt c2_salt folded_salt
                    c1_tree st4 sb5 (ib3 val3) base_rows base_coeffs d_rows d_coeffs h1r h2r a1 a2
                  simp only [thenOk_bind, thenOk_ok, thenOk, uncurry, hdrop, bind_ok, lift, Std.bind_assoc] at h ⊢
                  exact h

theorem splitEqMono (drop : DropTransparent) (hash : Total) (calls : reversals)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (s : CPublic) (t : CTrace) (v : Output) (x : Seeded.Inputs)
    (c : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :
    runSplit w (withSecrets s t v x c) =
    withSecretsMono s t w.shared1024 hiC v x c := by
  obtain ⟨a, a1, ctx_bytes, binding, a2, a3⟩ := x
  unfold runSplit withSecrets withSecretsMono
  simp only [thenOk_bind, uncurry]
  congr 1; funext context; congr 1; funext nonce_store
  congr 1; funext ⟨r2, _⟩
  simp only [uncurry, thenOk_bind]
  congr 1; funext r3
  congr 1; funext cf1; cases cf1 with
  | Break res => exact thenOk_break res _
  | Continue val1 =>
    obtain ⟨reserved, _⟩ := val1
    simp only [uncurry, thenOk_bind]
    congr 1; funext r4; congr 1; funext r5
    congr 1; funext cf2; cases cf2 with
    | Break res => exact thenOk_break res _
    | Continue val2 =>
      simp only [thenOk_bind]
      congr 1; funext r6; congr 1; funext r7
      congr 1; funext cf3; cases cf3 with
      | Break res => exact thenOk_break res _
      | Continue val3 =>
        simp only [thenOk_bind, lift, bind_ok]
        congr 1; funext tc; congr 1; funext noised
        congr 1; funext r8
        congr 1; funext cf4; cases cf4 with
        | Break res => exact thenOk_break res _
        | Continue val4 =>
          simp only [thenOk_bind, lift, bind_ok]
          congr 1; funext r9
          congr 1; funext cf5; cases cf5 with
          | Break res => exact thenOk_break res _
          | Continue val5 =>
            simp only [thenOk_bind, lift, bind_ok]
            congr 1; funext r10
            congr 1; funext cf6; cases cf6 with
            | Break res => exact thenOk_break res _
            | Continue val6 =>
              simp only [thenOk_bind]
              congr 1; funext vb0; congr 1; funext s21; congr 1; funext r11; congr 1; funext br0
              congr 1; funext vb1; congr 1; funext s22; congr 1; funext r12; congr 1; funext bc0
              congr 1; funext ⟨br1, bc1⟩
              simp only [uncurry, thenOk_bind]
              congr 1; funext a6
              congr 1; funext r13; congr 1; funext r14
              congr 1; funext cf7; cases cf7 with
              | Break res => exact thenOk_break res _
              | Continue val7 =>
                simp only [thenOk_bind, lift, bind_ok]
                congr 1; funext c1_salt; congr 1; funext c2_salt; congr 1; funext folded_salt
                have h := finishC1Eq drop hash calls w hw hiC hhiC s v c1_salt c2_salt folded_salt
                  noised br1 bc1 val4 a6 val5 val6
                simp only [thenOk_bind, thenOk_ok, thenOk, uncurry, bind_ok, lift, Std.bind_assoc] at h ⊢
                exact h

private theorem bind_thenOk_no {A B C : Type} {m : Result A}
    {f : A → Result (core.result.Result B verifier.Error)}
    {k : B → Result (core.result.Result C verifier.Error)}
    {g : A → Result (core.result.Result C verifier.Error)}
    (hno : ∀ b, Std.bind m f = .ok (.Ok b) → False)
    (h : ∀ a, (∀ b, f a = .ok (.Ok b) → False) → thenOk (f a) k = g a) :
    thenOk (Std.bind m f) k = Std.bind m g := by
  rw [thenOk_bind]
  cases hm : m with
  | div => simp only [bind_div]
  | vis e c => simp only [bind_vis]; cases e; congr 1; funext a; nomatch a
  | ret a =>
    simp only [bind_ok]
    exact h a (fun b hb => hno b (by rw [hm, bind_ok]; exact hb))

theorem splitEqMono_of_req (drop : DropTransparent) (hash : Total)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (s : CPublic) (t : CTrace) (v : Output) (x : Seeded.Inputs)
    (c : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (hreq : ∀ st b sa, withSecrets s t v x c = .ok (.Ok (st, b, sa)) → reversals) :
    runSplit w (withSecrets s t v x c) =
    withSecretsMono s t w.shared1024 hiC v x c := by
  by_cases hok : ∃ st b sa, withSecrets s t v x c = .ok (.Ok (st, b, sa))
  · obtain ⟨st, b, sa, h⟩ := hok
    exact splitEqMono drop hash (hreq st b sa h) w hw hiC hhiC s t v x c
  · have hno : ∀ z, withSecrets s t v x c = .ok (.Ok z) → False := by
      rintro ⟨st, b, sa⟩ hz; exact hok ⟨st, b, sa, hz⟩
    obtain ⟨a, a1, ctx_bytes, binding, a2, a3⟩ := x
    unfold runSplit withSecrets withSecretsMono
    unfold withSecrets at hno
    refine bind_thenOk_no hno fun context hno => ?_
    refine bind_thenOk_no hno fun nonce_store hno => ?_
    refine bind_thenOk_no hno fun ⟨r2, _⟩ hno => ?_
    refine bind_thenOk_no hno fun r3 hno => ?_
    refine bind_thenOk_no hno fun cf1 hno => ?_
    cases cf1 with
    | Break res => exact thenOk_break res _
    | Continue val1 =>
      obtain ⟨reserved, _⟩ := val1
      refine bind_thenOk_no hno fun r4 hno => ?_
      refine bind_thenOk_no hno fun r5 hno => ?_
      refine bind_thenOk_no hno fun cf2 hno => ?_
      cases cf2 with
      | Break res => exact thenOk_break res _
      | Continue val2 =>
        refine bind_thenOk_no hno fun r6 hno => ?_
        refine bind_thenOk_no hno fun r7 hno => ?_
        refine bind_thenOk_no hno fun cf3 hno => ?_
        cases cf3 with
        | Break res => exact thenOk_break res _
        | Continue val3 =>
          refine bind_thenOk_no hno fun tc hno => ?_
          refine bind_thenOk_no hno fun noised hno => ?_
          refine bind_thenOk_no hno fun s16 hno => ?_
          refine bind_thenOk_no hno fun r8 hno => ?_
          refine bind_thenOk_no hno fun cf4 hno => ?_
          cases cf4 with
          | Break res => exact thenOk_break res _
          | Continue val4 =>
            refine bind_thenOk_no hno fun s17 hno => ?_
            refine bind_thenOk_no hno fun s18 hno => ?_
            refine bind_thenOk_no hno fun r9 hno => ?_
            refine bind_thenOk_no hno fun cf5 hno => ?_
            cases cf5 with
            | Break res => exact thenOk_break res _
            | Continue val5 =>
              refine bind_thenOk_no hno fun s19 hno => ?_
              refine bind_thenOk_no hno fun s20 hno => ?_
              refine bind_thenOk_no hno fun r10 hno => ?_
              refine bind_thenOk_no hno fun cf6 hno => ?_
              cases cf6 with
              | Break res => exact thenOk_break res _
              | Continue val6 =>
                refine bind_thenOk_no hno fun vb0 hno => ?_
                refine bind_thenOk_no hno fun s21 hno => ?_
                refine bind_thenOk_no hno fun r11 hno => ?_
                refine bind_thenOk_no hno fun br0 hno => ?_
                refine bind_thenOk_no hno fun vb1 hno => ?_
                refine bind_thenOk_no hno fun s22 hno => ?_
                refine bind_thenOk_no hno fun r12 hno => ?_
                refine bind_thenOk_no hno fun bc0 hno => ?_
                refine bind_thenOk_no hno fun ⟨br1, bc1⟩ hno => ?_
                refine bind_thenOk_no hno fun a6 hno => ?_
                refine bind_thenOk_no hno fun r13 hno => ?_
                refine bind_thenOk_no hno fun r14 hno => ?_
                refine bind_thenOk_no hno fun cf7 hno => ?_
                cases cf7 with
                | Break res => exact thenOk_break res _
                | Continue val7 =>
                  refine bind_thenOk_no hno fun s23 hno => ?_
                  refine bind_thenOk_no hno fun c1_salt hno => ?_
                  refine bind_thenOk_no hno fun s24 hno => ?_
                  refine bind_thenOk_no hno fun c2_salt hno => ?_
                  refine bind_thenOk_no hno fun s25 hno => ?_
                  refine bind_thenOk_no hno fun folded_salt hno => ?_
                  obtain ⟨c1_out, _, hc1_ser, _, _⟩ :=
                    V2.ClientProof.Split.c1Roundtrip Host.Insts.Aspis_coreDigestDigest32 bc1 a6
                  exact False.elim (hno _ (by rw [hc1_ser, bind_ok]))

#print axioms splitEqMono
end V2.ClientProof.Interval.Split

namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``V2.ClientProof.Interval.Split.splitEqMono_of_req,
              ``V2.ClientProof.Interval.Split.splitEqMono] do
      let _ ← (abstractHash n
        (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

namespace V2.ClientProof.Interval.Split
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output reversals)
open V2.ClientProof.Dispatch (work branch receive send)
open Coupling Sound.RO Sound.RO.Exchange

theorem remaining_eq_runSplit (H : MultiRho3.Hash) (w : WorkerScratch24)
    (op : Coordinator.Next ProverSessionC1) :
    Seeded.remaining H w op =
    Fourteen.Worker.serial (Coordinator.finish
      (ClientHash.V2.ClientProof.Interval.Split.runSplit (host H) (fast H) w op)) := by
  have hp1 : Interval.pos (Fourteen.Worker.units .c1) = 2048#usize :=
    UScalar.eq_of_val_eq (Interval.pos_val .c1 2048 le_rfl)
  have hp2 : Interval.pos (Fourteen.Worker.units .c2) = 2048#usize :=
    UScalar.eq_of_val_eq (Interval.pos_val .c2 2048 le_rfl)
  have hp3 : Interval.pos (Fourteen.Worker.units .folded) = 8192#usize :=
    UScalar.eq_of_val_eq (Interval.pos_val .folded 8192 le_rfl)
  unfold Seeded.remaining ClientHash.V2.ClientProof.Interval.Split.runSplit
  simp only [send, Bool.false_eq_true, ite_false, Workspace.fresh, work,
    ClientHash.V2.ClientProof.Interval.worker, hp1, hp2, hp3]
  unfold Coordinator.Next at op
  cases op with
  | div => simp only [Dispatch.branch, thenOk, Coordinator.finish, bind_div, Result.match.div]
  | vis e c => cases e; simp only [Dispatch.branch, thenOk, Coordinator.finish, bind_vis, Result.match.vis]
  | ret r =>
    cases r with
    | Err e => simp only [Dispatch.branch, thenOk, Coordinator.finish, bind_ok, Result.match.ok]
    | Ok z =>
      obtain ⟨x, a, sa⟩ := z
      simp only [Dispatch.branch, thenOk, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
      cases ClientHash.AspisV2Client.f5w24_prover.c1_subtrees_range_24 (host H) (fast H) w a.deref sa 0#usize 2048#usize with
      | div => simp only [receive, Coordinator.finish, bind_div, Result.match.div]
      | vis e c => cases e; simp only [receive, Coordinator.finish, bind_vis, Result.match.vis]
      | ret r1 =>
        obtain ⟨res1, _⟩ := r1
        cases res1 with
        | Err e => simp only [receive, Coordinator.finish, bind_ok, Result.match.ok, uncurry]
        | Ok va =>
          simp only [receive, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
          cases ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1 (host H) (fast H) x va.deref with
          | div => simp only [Dispatch.branch, Coordinator.finish, bind_div, Result.match.div]
          | vis e c => cases e; simp only [Dispatch.branch, Coordinator.finish, bind_vis, Result.match.vis]
          | ret r2 =>
            cases r2 with
            | Err e => simp only [Dispatch.branch, Coordinator.finish, bind_ok, Result.match.ok]
            | Ok z2 =>
              obtain ⟨y, b, sb⟩ := z2
              simp only [Dispatch.branch, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
              cases ClientHash.AspisV2Client.f5w24_prover.c2_subtrees_range_24 (host H) (fast H) w b.deref sb 0#usize 2048#usize with
              | div => simp only [receive, Coordinator.finish, bind_div, Result.match.div]
              | vis e c => cases e; simp only [receive, Coordinator.finish, bind_vis, Result.match.vis]
              | ret r3 =>
                obtain ⟨res3, _⟩ := r3
                cases res3 with
                | Err e => simp only [receive, Coordinator.finish, bind_ok, Result.match.ok, uncurry]
                | Ok vb =>
                  simp only [receive, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
                  cases ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2 (host H) (fast H) y vb.deref with
                  | div => simp only [Dispatch.branch, Coordinator.finish, bind_div, Result.match.div]
                  | vis e c => cases e; simp only [Dispatch.branch, Coordinator.finish, bind_vis, Result.match.vis]
                  | ret r4 =>
                    cases r4 with
                    | Err e => simp only [Dispatch.branch, Coordinator.finish, bind_ok, Result.match.ok]
                    | Ok z4 =>
                      obtain ⟨z, c, sc⟩ := z4
                      simp only [Dispatch.branch, bind_ok, Result.match.ok, uncurry, Std.bind_assoc]
                      cases ClientHash.AspisV2Client.f5w24_prover.folded_subtrees_range_24 (host H) (fast H) w c.deref sc 0#usize 8192#usize with
                      | div => simp only [receive, Coordinator.finish, bind_div, Result.match.div]
                      | vis e c => cases e; simp only [receive, Coordinator.finish, bind_vis, Result.match.vis]
                      | ret r5 =>
                        obtain ⟨res5, _⟩ := r5
                        cases res5 with
                        | Err e => simp only [receive, Coordinator.finish, bind_ok, Result.match.ok, uncurry]
                        | Ok vc => simp only [receive, bind_ok, Result.match.ok, uncurry]

theorem remainingEqMono_of_req (H : MultiRho3.Hash) (drop : DropTransparent)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (s : CPublic) (t : CTrace) (v : Output) (x : Seeded.Inputs)
    (c : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (hreq : ∀ st b sa,
      ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c =
        .ok (.Ok (st, b, sa)) → reversals) :
    Seeded.remaining H w (ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    Fourteen.Worker.serial (Coordinator.finish
      (ClientHash.AspisV2Client.f5w24_prover.withSecretsMono (host H) (fast H) s t w.shared1024 hiC v x c)) := by
  rw [remaining_eq_runSplit]
  have htotal : ClientHash.V2.ClientProof.Interval.Total (host H) (fast H) := fun _ => ⟨_, rfl⟩
  rw [ClientHash.V2.ClientProof.Interval.Split.splitEqMono_of_req (host H) (fast H) drop htotal w hw hiC hhiC s t v x c hreq]

theorem remainingEqMono (H : MultiRho3.Hash) (drop : DropTransparent)
    (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (hiC : SharedLoPoints) (hhiC : SharedLoPoints.new 256#usize = .ok (.Ok hiC))
    (calls : reversals) (s : CPublic) (t : CTrace) (v : Output) (x : Seeded.Inputs)
    (c : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :
    Seeded.remaining H w (ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    Fourteen.Worker.serial (Coordinator.finish
      (ClientHash.AspisV2Client.f5w24_prover.withSecretsMono (host H) (fast H) s t w.shared1024 hiC v x c)) :=
  remainingEqMono_of_req H drop w hw hiC hhiC s t v x c (fun _ _ _ _ => calls)

#print axioms remainingEqMono_of_req
#print axioms remainingEqMono
end V2.ClientProof.Interval.Split
