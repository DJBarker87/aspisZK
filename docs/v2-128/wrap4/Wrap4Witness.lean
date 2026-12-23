import Wrap4Predicate
import iff.TopIff
import iff.AcceptingFixture
import PublicAgreement

/-!
# Wrap4Witness — Non-Vacuous Real-Proof Witness for `Wrap4ProofVerified` and `Wrap4ReceiptPasses`

Closes Finding 1 of `docs/v2-128/REFEREE-WRAP2.md`:
In `WRAP2`, `wrap2ReceiptPasses_satisfiable` picked `o := .ok (.Err .AttemptsExhausted)`, so the
honest-proof `verify_unobserved` conjunct held vacuously.

Here we establish BOTH:
1. **Generic completeness bridge** (`verify_unobserved_roDigest32At_of_modelAccepted` and
   `wrap4ProofVerified_of_modelAccepted`): for any `ModelAccepted` proof and clean oracle log `z`,
   pinned `AspisV2` `verify_unobserved` under `roDigest32At H` returns `.ok (.Ok ())` (via
   `V2.Refine.Iff.TopIff` / `IffParam.V2.Refine.Iff.reverse_ok_and_contains_library4` on `o := none`).
2. **Concrete real-proof witness** (`wrap4ReceiptPasses_real_witness`): instantiating with the
   pinned `V2-PIN-5` withdrawal fixture `step3_withdrawal_C1_to_C2` (`ae8c6915...`, 65,372 bytes,
   `ASPIS5F5`, `output_lane = 3`, `1,263` oracle queries) and its proved `ModelAccepted` theorem
   `fixture_modelAccepted_true` (`iff.AcceptingFixture`), we construct:
   - a concrete 65,372-byte `Vec Std.U8` (`fixtureProofVec`, `bytes = fixtureProofBytes`),
   - a live oracle `fixtureOracle : ROFunction` completing the recorded 1,263-query trace,
   - a prover receipt `o_real := .ok (.Ok (fixtureProofVec, zeroRanks, 0#u8))` (`attempt = 0 < 8`),
   and prove `Wrap4ReceiptPasses (roDigest32At fixtureOracle) () fixtureReqWrap4 fixtureStmtWrap4 emptyCarrier o_real`
   together with non-vacuous acceptance
   `verify_unobserved (roDigest32At fixtureOracle) fixtureStmtWrap4 (Vec.deref fixtureProofVec) () = .ok (.Ok ())`,
   using zero SHA-256 kernel evaluation and zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace V2.Wrap4.Witness

open Aeneas Aeneas.Std Result ControlFlow
open V2.Wrap4
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.Refine V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting
open scoped Classical V2.Sound.Concrete

/-! ## 1. Structural inverse `fromVerifierStatement` and `roDigest32At` bridge -/

def fromVerifierPayment (p : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24) :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PaymentPublic24 :=
  match p with
  | .PrivateTransfer t =>
    .PrivateTransfer
      { pool := t.pool
        deployment_domain := t.deployment_domain
        anchor_sequence := t.anchor_sequence
        anchor_root := t.anchor_root
        nullifier := t.nullifier
        asset_id := t.asset_id
        recipient_commitment := t.recipient_commitment
        change_commitment := t.change_commitment
        fee_amount := t.fee_amount
        fee_payout_token_account := t.fee_payout_token_account
        delivery_digest := t.delivery_digest }
  | .Withdrawal w =>
    .Withdrawal
      { pool := w.pool
        deployment_domain := w.deployment_domain
        anchor_sequence := w.anchor_sequence
        anchor_root := w.anchor_root
        nullifier := w.nullifier
        asset_id := w.asset_id
        amount := w.amount
        destination_token_account := w.destination_token_account
        change_commitment := w.change_commitment
        fee_amount := w.fee_amount
        fee_payout_token_account := w.fee_payout_token_account
        delivery_digest := w.delivery_digest }

def fromVerifierStatement (s : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24 :=
  { payment := fromVerifierPayment s.payment
    transition :=
      { live_snapshot :=
          { pool := s.transition.live_snapshot.pool
            deployment_domain := s.transition.live_snapshot.deployment_domain
            sequence := s.transition.live_snapshot.sequence
            next_pair_index := s.transition.live_snapshot.next_pair_index
            current_root := s.transition.live_snapshot.current_root
            frontier := s.transition.live_snapshot.frontier }
        candidate_afterstate :=
          { next_pair_index := s.transition.candidate_afterstate.next_pair_index
            next_root := s.transition.candidate_afterstate.next_root
            next_frontier := s.transition.candidate_afterstate.next_frontier }
        output_lane := s.transition.output_lane
        checkpoint_sequence := s.transition.checkpoint_sequence } }

theorem toVerifierStatement_fromVerifierStatement
    (s : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    AspisV2Wrap4.toVerifierStatement (fromVerifierStatement s) = s := by
  cases s with
  | mk p tr =>
    cases p <;> cases tr with
    | mk ls ca ol cs =>
      cases ls; cases ca; rfl

theorem toVerifierDigest32_roDigest32At (H : ROFunction) :
    AspisV2Wrap4.toVerifierDigest32 (roDigest32At H) =
      pureDispatch (V2.Refine.oracle (fun k => digestBlock (H k))) := rfl

private theorem digestBlock_value (b : V2.Refine.Block) :
    digestBlock (V2.Refine.value b) = b := by
  unfold digestBlock V2.ProverRefine2.blockOfBytes
  rw [V2.Refine.octets_value, Array.eq_iff]
  apply List.ext_getElem
  · simp [Array.make, b.property]
  · intro i hi1 hi2
    have hb : i < 32 := by simpa [b.property] using hi2
    have hl : i < b.val.length := by rw [b.property]; exact hb
    have hlhs :
        (Array.make 32#usize
          ((List.range 32).map fun j => UScalar.ofNatCore ((V2.Refine.bytes b.val)[j]?.getD 0).toNat
            (by have := ((V2.Refine.bytes b.val)[j]?.getD 0).toNat_lt; change _ < 2^8; omega))).val[i]'hi1 =
        UScalar.ofNatCore ((V2.Refine.bytes b.val)[i]?.getD 0).toNat
          (by have := ((V2.Refine.bytes b.val)[i]?.getD 0).toNat_lt; change _ < 2^8; omega) := by
      simp [Array.make]
    rw [hlhs]
    have hg : (V2.Refine.bytes b.val)[i]? = some (V2.Refine.byte (b.val[i]'hl)) := by
      simp [V2.Refine.bytes, List.getElem?_eq_getElem hl]
    apply UScalar.eq_of_val_eq
    rw [UScalar.ofNatCore_val_eq, hg, Option.getD_some]
    have hv : (b.val[i]'hl).val < 256 := (b.val[i]'hl).hBounds
    unfold V2.Refine.byte
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hv]

/-! ## 2. Generic completeness bridge from `ModelAccepted` to `AspisV2Wrap4.verify_unobserved` -/

/-- Generic completeness bridge: for any clean oracle log `z`, live oracle `H` sound on `z`,
    valid caller `(stmt, pay, env)` on the `o = none` path, and `ModelAccepted` proof `proof`,
    `AspisV2Wrap4.verify_unobserved (roDigest32At H) stmt (Vec.deref proof) ()` returns `.ok (.Ok ())`
    without evaluating SHA-256. -/
theorem verify_unobserved_roDigest32At_of_modelAccepted {Q : ℕ}
    (hAlloc : VerifierAllocations)
    (H : ROFunction) (z : Exchange.Trace)
    (pay : Payment.Public) (env : Envelope)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (proof : alloc.vec.Vec Std.U8)
    (ht : TraceSound (fun k => digestBlock (H k)) z)
    (hClean : CleanTrace Q z)
    (hCaller : CommonCaller (AspisV2Wrap4.toVerifierStatement stmt) none pay env)
    (hMod : ModelAccepted pay env Q z (V2.Refine.bytes proof.val)) :
    AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
      (roDigest32At H) stmt (alloc.vec.Vec.deref proof) () = .ok (.Ok ()) := by
  obtain ⟨l, log, success, leaves, claims, stops, hwire⟩ := hMod
  have hbytes : V2.Refine.bytes (alloc.vec.Vec.deref proof).val = V2.Refine.bytes proof.val := by
    simp [alloc.vec.Vec.deref]
  have hwire' : WireAcceptance log success leaves pay env
      (Pin3Wire.swapMagic (V2.Refine.bytes (alloc.vec.Vec.deref proof).val)) claims stops := by
    rwa [hbytes]
  obtain ⟨okH, _⟩ :=
    IffParam.V2.Refine.Iff.reverse_ok_and_contains_library4
      (fun k => digestBlock (H k)) (param_sha_iff _) ht
      hCaller.1 hCaller.2.1 hCaller.2.2 hAlloc hClean.ordered hClean.uncontested hwire'
  rw [param_dispatch_iff] at okH
  unfold AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
  rw [toVerifierDigest32_roDigest32At, okH, bind_ok]

/-- Generic `Wrap4ProofVerified` witness from `ModelAccepted`: any prover output `o` whose
    accepted proof has length 65,372 and satisfies `ModelAccepted` meets `Wrap4ProofVerified`. -/
theorem wrap4ProofVerified_of_modelAccepted {Q : ℕ}
    (hAlloc : VerifierAllocations)
    (H : ROFunction) (z : Exchange.Trace)
    (pay : Payment.Public) (env : Envelope)
    (stmt : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : ProverOutput)
    (ht : TraceSound (fun k => digestBlock (H k)) z)
    (hClean : CleanTrace Q z)
    (hCaller : CommonCaller (AspisV2Wrap4.toVerifierStatement stmt) none pay env)
    (ho : ∀ proof ranks attempt,
      o = .ok (.Ok (proof, ranks, attempt)) →
      attempt.val < 8 →
      proof.val.length = 65372 ∧ ModelAccepted pay env Q z (V2.Refine.bytes proof.val)) :
    Wrap4ProofVerified (roDigest32At H) () stmt o := by
  intro proof ranks attempt heq hatt
  obtain ⟨hlen, hmod⟩ := ho proof ranks attempt heq hatt
  exact ⟨hlen, verify_unobserved_roDigest32At_of_modelAccepted hAlloc H z pay env stmt proof
    ht hClean hCaller hmod⟩

/-! ## 3. Exact symbolic byte-encoding lemmas for `fixturePub` (`o = none` path, zero SHA-256) -/

private theorem bytes_append (a b : List U8) :
    V2.Refine.bytes (a ++ b) = V2.Refine.bytes a ++ V2.Refine.bytes b :=
  List.map_append

private theorem setSlice_eq_of_le {α : Type} (l s : List α) (k : ℕ)
    (h : k + s.length ≤ l.length) :
    l.setSlice! k s = l.take k ++ s ++ l.drop (k + s.length) := by
  unfold List.setSlice!
  dsimp only
  have hmin : min s.length (l.length - k) = s.length := Nat.min_eq_left (by omega)
  rw [hmin, List.take_of_length_le (Nat.le_refl _)]

private theorem index_mut_copy_val {N M : Usize} (out : Array U8 N) (start «end» : Usize)
    (src : Array U8 M) (hle : start.val ≤ «end».val) (hbd : «end».val ≤ N.val)
    (hlen : «end».val - start.val = M.val) :
    ∃ (s : Slice U8) (back : Slice U8 → Array U8 N),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        out { start := start, «end» := «end» } = Result.ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) =
        Result.ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = out.val.take start.val ++ src.val ++ out.val.drop «end».val := by
  have hlen_out : out.val.length = N.val := out.property
  have hle' : start ≤ «end» := hle
  have hsub : ∃ p, core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      { start := start, «end» := «end» } (Array.to_slice out) = Result.ok p ∧
      p.1.val.length = «end».val - start.val ∧
      (out.from_slice (p.2 (Array.to_slice src))).val = out.val.setSlice! start.val src.val := by
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    simp only [Slice.length, Array.val_to_slice, hlen_out, hle', hbd, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [Slice.from_val, List.slice, List.length_take, List.length_drop, hlen_out]; omega
    · simp [Array.from_slice, Slice.from_val, Array.val_to_slice]
  obtain ⟨⟨s, back0⟩, hsub_eq, hslen, hback⟩ := hsub
  have hlen_eq : s.len = (Array.to_slice src).len := UScalar.eq_of_val_eq (by
    simp only [Slice.len, Array.val_to_slice, hslen, src.property, hlen])
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice src) =
      Result.ok (Array.to_slice src) := by
    unfold core.slice.Slice.copy_from_slice
    rw [ite_eq_left hlen_eq]
  refine ⟨s, fun o => out.from_slice (back0 o), ?_, hcopy, ?_⟩
  · simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, hsub_eq, bind_tc_ok]
  · rw [hback, setSlice_eq_of_le out.val src.val start.val (by rw [hlen_out, src.property]; omega)]
    rw [show start.val + src.val.length = «end».val by rw [src.property]; omega]

private def digestBytesList (d : Array AspisV2.aspis_core.field.M31 10#usize) : List U8 :=
  (List.range 10).flatMap fun i =>
    (core.num.U32.to_le_bytes (d.val[i]?.getD 0#u32)).val

private theorem take_set_four (l : List U8) (k : ℕ) (b0 b1 b2 b3 : U8) (hk : k + 4 ≤ l.length) :
    ((((l.set k b0).set (k + 1) b1).set (k + 2) b2).set (k + 3) b3).take (k + 4) =
      l.take k ++ [b0, b1, b2, b3] := by
  apply List.ext_getElem
  · simp; omega
  · intro t ht1 ht2
    have ht : t < k + 4 := by
      have hlen_lhs : (((((l.set k b0).set (k + 1) b1).set (k + 2) b2).set (k + 3) b3).take (k + 4)).length = k + 4 := by
        simp; omega
      omega
    rw [List.getElem_take]
    by_cases htk : t < k
    · rw [List.getElem_append_left (by rw [List.length_take, min_eq_left (by omega)]; exact htk),
        List.getElem_take]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    · rw [List.getElem_append_right (by rw [List.length_take, min_eq_left (by omega)]; omega)]
      have hlen : (l.take k).length = k := by rw [List.length_take, min_eq_left (by omega)]
      simp only [hlen]
      have hcases : t = k ∨ t = k + 1 ∨ t = k + 2 ∨ t = k + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp

private theorem encode_digest24_canonical_loop_exact
    (d : Array AspisV2.aspis_core.field.M31 10#usize) :
    ∀ (k : ℕ) (out : Array U8 40#usize) (i : Usize),
      i.val + k = 10 →
      ∃ res, AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop d out i =
        Result.ok res ∧
      res.val = out.val.take (4 * i.val) ++
        ((List.range k).flatMap fun j =>
          (core.num.U32.to_le_bytes (d.val[i.val + j]?.getD 0#u32)).val) := by
  intro k
  induction k with
  | zero =>
    intro out i hi
    have hi10 : i.val = 10 := by omega
    have hge : ¬ (i < AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
      unfold AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      intro hlt; have : i.val < (10#usize).val := hlt; rw [UScalar.ofNatCore_val_eq] at this; omega
    refine ⟨out, ?_, ?_⟩
    · unfold AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop
      rw [loop]
      simp [AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop.body, hge]
    · simp [hi10, List.take_of_length_le (by rw [out.property]; decide : out.val.length ≤ 40)]
  | succ k ih =>
    intro out i hi
    have hlt : i < AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
      unfold AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      show i.val < (10#usize).val; rw [UScalar.ofNatCore_val_eq]; omega
    have hdi : i.val < d.val.length := by rw [d.property]; show i.val < 10; omega
    have hm : Array.index_usize d i = Result.ok (d.val[i.val]'hdi) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hdi]
    let bs := core.num.U32.to_le_bytes (d.val[i.val]'hdi)
    have hsz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
    have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have h4i1 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize).val = 4 * i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, h4i, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have h4i2 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize).val = 4 * i.val + 2 := by
      rw [Usize.wrapping_add_val_eq, h4i, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have h4i3 : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize).val = 4 * i.val + 3 := by
      rw [Usize.wrapping_add_val_eq, h4i, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb0 : 0 < bs.val.length := by rw [bs.property]; decide
    have hb1 : 1 < bs.val.length := by rw [bs.property]; decide
    have hb2 : 2 < bs.val.length := by rw [bs.property]; decide
    have hb3 : 3 < bs.val.length := by rw [bs.property]; decide
    have hidx0 : Array.index_usize bs 0#usize = Result.ok (bs.val[0]'hb0) := by simp [Array.index_usize]
    have hidx1 : Array.index_usize bs 1#usize = Result.ok (bs.val[1]'hb1) := by simp [Array.index_usize]
    have hidx2 : Array.index_usize bs 2#usize = Result.ok (bs.val[2]'hb2) := by simp [Array.index_usize]
    have hidx3 : Array.index_usize bs 3#usize = Result.ok (bs.val[3]'hb3) := by simp [Array.index_usize]
    have hout_len : out.val.length = 40 := out.property
    have hu1' : ∃ out1 : Array U8 40#usize,
        Array.update out (Usize.wrapping_mul 4#usize i) (bs.val[0]'hb0) = Result.ok out1 ∧
        out1.val = out.val.set (4 * i.val) (bs.val[0]'hb0) := by
      refine ⟨Array.from (out.val.set (4 * i.val) (bs.val[0]'hb0)) (by simp [hout_len]), ?_, Array.from_val _ _⟩
      simp [Array.update, Array.set, h4i, hout_len, show 4 * i.val < 40 by omega, Array.eq_iff, Array.from_val]
    obtain ⟨out1, hu1, ho1⟩ := hu1'
    have hu2' : ∃ out2 : Array U8 40#usize,
        Array.update out1 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) (bs.val[1]'hb1) = Result.ok out2 ∧
        out2.val = out1.val.set (4 * i.val + 1) (bs.val[1]'hb1) := by
      refine ⟨Array.from (out1.val.set (4 * i.val + 1) (bs.val[1]'hb1)) (by simp [out1.property]), ?_, Array.from_val _ _⟩
      simp [Array.update, Array.set, h4i1, out1.property, show 4 * i.val + 1 < 40 by omega, Array.eq_iff, Array.from_val]
    obtain ⟨out2, hu2, ho2⟩ := hu2'
    have hu3' : ∃ out3 : Array U8 40#usize,
        Array.update out2 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) (bs.val[2]'hb2) = Result.ok out3 ∧
        out3.val = out2.val.set (4 * i.val + 2) (bs.val[2]'hb2) := by
      refine ⟨Array.from (out2.val.set (4 * i.val + 2) (bs.val[2]'hb2)) (by simp [out2.property]), ?_, Array.from_val _ _⟩
      simp [Array.update, Array.set, h4i2, out2.property, show 4 * i.val + 2 < 40 by omega, Array.eq_iff, Array.from_val]
    obtain ⟨out3, hu3, ho3⟩ := hu3'
    have hu4' : ∃ out4 : Array U8 40#usize,
        Array.update out3 (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) (bs.val[3]'hb3) = Result.ok out4 ∧
        out4.val = out3.val.set (4 * i.val + 3) (bs.val[3]'hb3) := by
      refine ⟨Array.from (out3.val.set (4 * i.val + 3) (bs.val[3]'hb3)) (by simp [out3.property]), ?_, Array.from_val _ _⟩
      simp [Array.update, Array.set, h4i3, out3.property, show 4 * i.val + 3 < 40 by omega, Array.eq_iff, Array.from_val]
    obtain ⟨out4, hu4, ho4⟩ := hu4'
    obtain ⟨res, hres, hval⟩ := ih out4 (Usize.wrapping_add i 1#usize) (by omega)
    refine ⟨res, ?_, ?_⟩
    · have hbody :
          AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop.body d out i =
          Result.ok (ControlFlow.cont (out4, Usize.wrapping_add i 1#usize)) := by
        unfold AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop.body
        simp only [hlt, ↓reduceIte, hm, bind_ok, bind_lift]
        change (do
          let i1 ← Array.index_usize bs 0#usize
          let out1_ ← Array.update out (Usize.wrapping_mul 4#usize i) i1
          let i3 ← Array.index_usize bs 1#usize
          let out2_ ← Array.update out1_ (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) i3
          let i6 ← Array.index_usize bs 2#usize
          let out3_ ← Array.update out2_ (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) i6
          let i9 ← Array.index_usize bs 3#usize
          let a ← Array.update out3_ (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) i9
          Result.ok (ControlFlow.cont (a, Usize.wrapping_add i 1#usize))) = _
        rw [hidx0, bind_tc_ok, hu1, bind_tc_ok, hidx1, bind_tc_ok, hu2, bind_tc_ok,
          hidx2, bind_tc_ok, hu3, bind_tc_ok, hidx3, bind_tc_ok, hu4, bind_tc_ok]
      unfold AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop
      rw [loop]
      simp only [hbody, bind_ok]
      exact hres
    · rw [hval, hi1]
      have hbs : bs.val = [bs.val[0]'hb0, bs.val[1]'hb1, bs.val[2]'hb2, bs.val[3]'hb3] := by
        apply List.ext_getElem
        · simp [bs.property]
        · intro t ht1 ht2
          have ht4 : t < 4 := by simpa [bs.property] using ht1
          interval_cases t <;> rfl
      have htake : out4.val.take (4 * (i.val + 1)) = out.val.take (4 * i.val) ++ bs.val := by
        rw [ho4, ho3, ho2, ho1, show 4 * (i.val + 1) = 4 * i.val + 4 by omega]
        conv_rhs => rw [hbs]
        exact take_set_four out.val (4 * i.val) (bs.val[0]'hb0) (bs.val[1]'hb1) (bs.val[2]'hb2) (bs.val[3]'hb3) (by omega)
      rw [htake, List.append_assoc]
      congr 1
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero, List.getElem?_eq_getElem hdi, Option.getD_some, Function.comp_def]
      congr 1
      apply List.flatMap_congr
      intro j _
      rw [show i.val + 1 + j = i.val + (j + 1) by omega]

private theorem encode_digest24_canonical_exact
    (d : Array AspisV2.aspis_core.field.M31 10#usize) :
    ∃ res, AspisV2.aspis_statement.poseidon24.encode_digest24_canonical d = Result.ok res ∧
      res.val = digestBytesList d := by
  obtain ⟨res, hres, hval⟩ := encode_digest24_canonical_loop_exact d 10 (Array.repeat 40#usize 0#u8) 0#usize rfl
  refine ⟨res, hres, ?_⟩
  simpa [digestBytesList] using hval

private theorem bytes_digestBytesList (d : Array AspisV2.aspis_core.field.M31 10#usize) :
    V2.Refine.bytes (digestBytesList d) =
      (List.range 10).flatMap fun i => le32 (d.val[i]?.getD 0#u32).val := by
  unfold digestBytesList V2.Refine.bytes
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact V2.Refine.word_bytes (d.val[i]?.getD 0#u32)

private theorem incremental_encode_loop_exact
    (a : Array (Array AspisV2.aspis_core.field.M31 10#usize) 20#usize) :
    ∀ (k : ℕ) (out : Array U8 848#usize) (l : Usize),
      l.val + k = 20 →
      ∃ res, AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop a out l =
        Result.ok res ∧
      res.val = out.val.take (48 + 40 * l.val) ++
        ((List.range k).flatMap fun j => digestBytesList (a.val[l.val + j]?.getD (Array.repeat 10#usize 0#u32))) := by
  intro k
  induction k with
  | zero =>
    intro out l hl
    have hl20 : l.val = 20 := by omega
    have hge : ¬ (l < AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      intro hlt; have : l.val < 20 := hlt; omega
    refine ⟨out, ?_, ?_⟩
    · unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop
      rw [loop]
      simp [AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body, hge]
    · simp [hl20, List.take_of_length_le (by rw [out.property]; decide : out.val.length ≤ 848)]
  | succ k ih =>
    intro out l hl
    have hlt : l < AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      show l.val < 20; omega
    have hsz : 848 < UScalar.size .Usize := UScalar.hSize 848#usize
    have hmul : (Usize.wrapping_mul 40#usize l).val = 40 * l.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hs : (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)).val = 48 + 40 * l.val := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, hmul, Nat.mod_eq_of_lt (by omega)]
    have hi1 : (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)) 40#usize).val =
        48 + 40 * l.val + 40 := by
      rw [Usize.wrapping_add_val_eq, hs, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hl1 : (Usize.wrapping_add l 1#usize).val = l.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hal : l.val < a.val.length := by rw [a.property]; show l.val < 20; omega
    have ha1 : Array.index_usize a l = Result.ok (a.val[l.val]'hal) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hal]
    obtain ⟨a2, ha2, ha2_val⟩ := encode_digest24_canonical_exact (a.val[l.val]'hal)
    obtain ⟨s1, back, hs1, hs3, hbv⟩ := index_mut_copy_val out
      (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l))
      (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 40#usize l)) 40#usize)
      a2 (by omega) (by change _ ≤ 848; omega) (by change _ = 40; omega)
    obtain ⟨res, hres, hval⟩ := ih (back (Array.to_slice a2)) (Usize.wrapping_add l 1#usize) (by omega)
    refine ⟨res, ?_, ?_⟩
    · have hbody :
          AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body a out l =
          Result.ok (ControlFlow.cont (back (Array.to_slice a2), Usize.wrapping_add l 1#usize)) := by
        unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body
        simp only [hlt, ↓reduceIte, bind_lift, hs1, bind_ok, Aeneas.Std.uncurry, ha1, ha2, hs3]
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop
      rw [loop]
      simp only [hbody, bind_ok]
      exact hres
    · rw [hval, hl1, hbv, hs, hi1]
      have htk : (out.val.take (48 + 40 * l.val) ++ a2.val ++ out.val.drop (48 + 40 * l.val + 40)).take
          (48 + 40 * (l.val + 1)) = out.val.take (48 + 40 * l.val) ++ a2.val := by
        have hlen1 : (out.val.take (48 + 40 * l.val) ++ a2.val).length = 48 + 40 * (l.val + 1) := by
          rw [List.length_append, List.length_take, min_eq_left (by rw [out.property]; show _ ≤ 848; omega), a2.property]
          change 48 + 40 * l.val + 40 = _; omega
        exact List.take_left' hlen1
      rw [htk, ha2_val, List.append_assoc]
      congr 1
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero, List.getElem?_eq_getElem hal, Option.getD_some, Function.comp_def]
      congr 1
      apply List.flatMap_congr
      intro j _
      rw [show l.val + 1 + j = l.val + (j + 1) by omega]

private theorem incremental_encode_exact
    (t : AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24) :
    ∃ res, AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode t = Result.ok res ∧
      res.val = (core.num.U64.to_le_bytes t.next_leaf_index).val ++ digestBytesList t.root ++
        ((List.range 20).flatMap fun j => digestBytesList (t.frontier.val[j]?.getD (Array.repeat 10#usize 0#u32))) := by
  unfold AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode
  obtain ⟨s, back, hs, hs2, hbv1⟩ := index_mut_copy_val (Array.repeat 848#usize 0#u8) 0#usize 8#usize
    (core.num.U64.to_le_bytes t.next_leaf_index) (by decide) (by decide) (by decide)
  obtain ⟨a1, ha1, ha1_val⟩ := encode_digest24_canonical_exact t.root
  obtain ⟨s3, back1, hs3, hs5, hbv2⟩ := index_mut_copy_val
    (back (Array.to_slice (core.num.U64.to_le_bytes t.next_leaf_index))) 8#usize 48#usize a1
    (by decide) (by decide) (by decide)
  obtain ⟨res, hres, hval⟩ := incremental_encode_loop_exact t.frontier 20 (back1 (Array.to_slice a1)) 0#usize rfl
  refine ⟨res, ?_, ?_⟩
  · simp only [hs, bind_ok, bind_lift, Aeneas.Std.uncurry, hs2, hs3, ha1, hs5]
    exact hres
  · rw [hval, hbv2, hbv1]
    simp only [UScalar.ofNatCore_val_eq, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.take_zero, List.nil_append]
    have h8 : ((core.num.U64.to_le_bytes t.next_leaf_index).val ++
        (Array.repeat 848#usize 0#u8).val.drop 8).take 8 =
        (core.num.U64.to_le_bytes t.next_leaf_index).val :=
      List.take_left' (by simp)
    rw [h8]
    have h48 : ((core.num.U64.to_le_bytes t.next_leaf_index).val ++ a1.val ++
        ((core.num.U64.to_le_bytes t.next_leaf_index).val ++
          (Array.repeat 848#usize 0#u8).val.drop 8).drop 48).take 48 =
        (core.num.U64.to_le_bytes t.next_leaf_index).val ++ a1.val :=
      List.take_left' (by rw [List.length_append, (core.num.U64.to_le_bytes t.next_leaf_index).property, a1.property]; decide)
    rw [h48, ha1_val]

private theorem payment_withdrawal_encode_exact
    (w : AspisV2.aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24)
    (hv : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate (.Withdrawal w) = Result.ok (.Ok ())) :
    ∃ arr, AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode (.Withdrawal w) = Result.ok (.Ok arr) ∧
      arr.val =
        AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24.val ++
        w.pool.val ++ w.deployment_domain.val ++
        (core.num.U64.to_le_bytes w.anchor_sequence).val ++
        (core.num.U32.to_le_bytes w.asset_id).val ++
        digestBytesList w.anchor_root ++ digestBytesList w.nullifier ++
        (core.num.U32.to_le_bytes w.amount).val ++
        w.destination_token_account.val ++
        [0#u8, 0#u8, 0#u8, 0#u8] ++
        digestBytesList w.change_commitment ++
        (core.num.U32.to_le_bytes w.fee_amount).val ++
        w.fee_payout_token_account.val ++
        w.delivery_digest.val ++
        [0#u8, 0#u8, 0#u8, 0#u8] := by
  obtain ⟨a2, ha2, ha2v⟩ := encode_digest24_canonical_exact w.anchor_root
  obtain ⟨a3, ha3, ha3v⟩ := encode_digest24_canonical_exact w.nullifier
  obtain ⟨a5, ha5, ha5v⟩ := encode_digest24_canonical_exact w.change_commitment
  have hstep : ∀ (pre : List U8) (src : List U8) (k m : ℕ),
      pre.length = k → src.length = m → k + m ≤ 316 →
      (pre ++ List.replicate (316 - k) 0#u8).take k ++ src ++
        (pre ++ List.replicate (316 - k) 0#u8).drop (k + m) =
        pre ++ src ++ List.replicate (316 - (k + m)) 0#u8 := by
    intro pre src k m hpre hsrc hle
    rw [List.take_left' hpre, List.drop_append,
      List.drop_eq_nil_of_le (by omega : pre.length ≤ k + m), List.nil_append,
      hpre, List.drop_replicate, show k + m - k = m by omega, show 316 - k - m = 316 - (k + m) by omega]
  have hstep_gap : ∀ (pre : List U8) (src : List U8) (k g m : ℕ),
      pre.length = k → src.length = m → k + g + m ≤ 316 →
      (pre ++ List.replicate (316 - k) 0#u8).take (k + g) ++ src ++
        (pre ++ List.replicate (316 - k) 0#u8).drop (k + g + m) =
        pre ++ List.replicate g 0#u8 ++ src ++ List.replicate (316 - (k + g + m)) 0#u8 := by
    intro pre src k g m hpre hsrc hle
    have hsplit : List.replicate (316 - k) 0#u8 = List.replicate g 0#u8 ++ List.replicate (316 - (k + g)) 0#u8 := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hsplit, ← List.append_assoc]
    exact hstep (pre ++ List.replicate g 0#u8) src (k + g) m (by simp [hpre]) hsrc hle
  obtain ⟨s0, b0, hs0, hc0, hv0⟩ := index_mut_copy_val (Array.repeat 316#usize 0#u8) 0#usize 8#usize
    AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 (by decide) (by decide) (by decide)
  let o1 := b0 (Array.to_slice AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24)
  obtain ⟨s1, b1, hs1, hc1, hv1⟩ := index_mut_copy_val o1 8#usize 40#usize w.pool (by decide) (by decide) (by decide)
  let o2 := b1 (Array.to_slice w.pool)
  obtain ⟨s2, b2, hs2, hc2, hv2⟩ := index_mut_copy_val o2 40#usize 72#usize w.deployment_domain (by decide) (by decide) (by decide)
  let o3 := b2 (Array.to_slice w.deployment_domain)
  obtain ⟨s3, b3, hs3, hc3, hv3⟩ := index_mut_copy_val o3 72#usize 80#usize (core.num.U64.to_le_bytes w.anchor_sequence) (by decide) (by decide) (by decide)
  let o4 := b3 (Array.to_slice (core.num.U64.to_le_bytes w.anchor_sequence))
  obtain ⟨s4, b4, hs4, hc4, hv4⟩ := index_mut_copy_val o4 80#usize 84#usize (core.num.U32.to_le_bytes w.asset_id) (by decide) (by decide) (by decide)
  let o5 := b4 (Array.to_slice (core.num.U32.to_le_bytes w.asset_id))
  obtain ⟨s5, b5, hs5, hc5, hv5⟩ := index_mut_copy_val o5 84#usize 124#usize a2 (by decide) (by decide) (by decide)
  let o6 := b5 (Array.to_slice a2)
  obtain ⟨s6, b6, hs6, hc6, hv6⟩ := index_mut_copy_val o6 124#usize 164#usize a3 (by decide) (by decide) (by decide)
  let o7 := b6 (Array.to_slice a3)
  obtain ⟨s7, b7, hs7, hc7, hv7⟩ := index_mut_copy_val o7 164#usize 168#usize (core.num.U32.to_le_bytes w.amount) (by decide) (by decide) (by decide)
  let o8 := b7 (Array.to_slice (core.num.U32.to_le_bytes w.amount))
  obtain ⟨s8, b8, hs8, hc8, hv8⟩ := index_mut_copy_val o8 168#usize 200#usize w.destination_token_account (by decide) (by decide) (by decide)
  let o9 := b8 (Array.to_slice w.destination_token_account)
  obtain ⟨s9, b9, hs9, hc9, hv9⟩ := index_mut_copy_val o9 204#usize 244#usize a5 (by decide) (by decide) (by decide)
  let o10 := b9 (Array.to_slice a5)
  obtain ⟨s10, b10, hs10, hc10, hv10⟩ := index_mut_copy_val o10 244#usize 248#usize (core.num.U32.to_le_bytes w.fee_amount) (by decide) (by decide) (by decide)
  let o11 := b10 (Array.to_slice (core.num.U32.to_le_bytes w.fee_amount))
  obtain ⟨s11, b11, hs11, hc11, hv11⟩ := index_mut_copy_val o11 248#usize 280#usize w.fee_payout_token_account (by decide) (by decide) (by decide)
  let o12 := b11 (Array.to_slice w.fee_payout_token_account)
  obtain ⟨s12, b12, hs12, hc12, hv12⟩ := index_mut_copy_val o12 280#usize 312#usize w.delivery_digest (by decide) (by decide) (by decide)
  let o13 := b12 (Array.to_slice w.delivery_digest)
  refine ⟨o13, ?_, ?_⟩
  · unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
    simp only [hv, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift,
      hs0, hc0, hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4, ha2, hs5, hc5, ha3, hs6, hc6,
      hs7, hc7, hs8, hc8, ha5, hs9, hc9, hs10, hc10, hs11, hc11, hs12, hc12,
      Aeneas.Std.uncurry, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13]
  · have hinit : (Array.repeat 316#usize 0#u8).val = [] ++ List.replicate (316 - 0) 0#u8 := by
      simp [Array.repeat_val]
    dsimp only [o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1]
    rw [hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0, hinit]
    simp only [UScalar.ofNatCore_val_eq]
    rw [hstep _ _ 0 8 rfl (by simp) (by decide)]
    rw [hstep _ _ 8 32 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 40 32 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 72 8 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 80 4 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 84 40 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 124 40 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 164 4 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 168 32 (by simp) (by simp) (by decide)]
    rw [hstep_gap _ _ 200 4 40 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 244 4 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 248 32 (by simp) (by simp) (by decide)]
    rw [hstep _ _ 280 32 (by simp) (by simp) (by decide)]
    simp only [Nat.reduceAdd, Nat.reduceSub, List.nil_append, List.append_assoc, ha2v, ha3v, ha5v]
    rfl

private theorem u64_to_le_bytes_small' (x : U64) (hx : x.val < 256) :
    V2.Refine.bytes (core.num.U64.to_le_bytes x).val = [x.val.toUInt8, 0, 0, 0, 0, 0, 0, 0] := by
  have hl : x.bv.toLEBytes.length = 8 := by
    have hp := (core.num.U64.to_le_bytes x).property
    unfold core.num.U64.to_le_bytes at hp
    rw [Array.from_val, List.length_map] at hp
    exact hp
  have hcons : ∀ (b : BitVec 8) (bs : List (BitVec 8)),
      (BitVec.fromLEBytes (b :: bs)).toNat = b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
    intro b bs
    rw [BitVec.fromLEBytes, BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
    have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
    have hb := (BitVec.fromLEBytes bs ++ b).isLt
    rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb, BitVec.toNat_append_eq_mul_add]
    simp only [Nat.reducePow]; omega
  rcases hsplit : x.bv.toLEBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · have hnat : (BitVec.fromLEBytes x.bv.toLEBytes).toNat = x.val := by
      have h := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (b := x.bv) (by decide))
      rw [BitVec.toNat_cast] at h
      exact h.trans (U64.bv_toNat x)
    rw [hsplit] at hnat
    repeat rw [hcons] at hnat
    have hnil : (BitVec.fromLEBytes []).toNat = 0 := rfl
    rw [hnil] at hnat
    have hb0 : b0.toNat < 256 := b0.isLt
    have hb1 : b1.toNat < 256 := b1.isLt
    have hb2 : b2.toNat < 256 := b2.isLt
    have hb3 : b3.toNat < 256 := b3.isLt
    have hb4 : b4.toNat < 256 := b4.isLt
    have hb5 : b5.toNat < 256 := b5.isLt
    have hb6 : b6.toNat < 256 := b6.isLt
    have hb7 : b7.toNat < 256 := b7.isLt
    have e0 : b0.toNat = x.val := by omega
    have e1 : b1.toNat = 0 := by omega
    have e2 : b2.toNat = 0 := by omega
    have e3 : b3.toNat = 0 := by omega
    have e4 : b4.toNat = 0 := by omega
    have e5 : b5.toNat = 0 := by omega
    have e6 : b6.toNat = 0 := by omega
    have e7 : b7.toNat = 0 := by omega
    unfold core.num.U64.to_le_bytes V2.Refine.bytes V2.Refine.byte
    rw [Array.from_val, hsplit]
    change [b0.toNat.toUInt8, b1.toNat.toUInt8, b2.toNat.toUInt8, b3.toNat.toUInt8,
      b4.toNat.toUInt8, b5.toNat.toUInt8, b6.toNat.toUInt8, b7.toNat.toUInt8] = _
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; rfl
  · simp [hsplit] at hl

private theorem flatMap_range_eq_flatten_ofFn {α : Type} (n : ℕ) (f : ℕ → List α) (g : Fin n → List α)
    (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).flatMap f = (List.ofFn g).flatten := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.ofFn_succ, List.flatten_cons]
    congr 1
    · exact h 0
    · exact ih (fun i => f (i + 1)) (fun i => g i.succ) (fun i => h i.succ)

private theorem bytes_digest_eq_encodeWords (d : Array AspisV2.aspis_core.field.M31 10#usize)
    (m : Payment.Digest)
    (h : V2.Refine.OnlineProof.DigestM31Match d m) :
    V2.Refine.bytes (digestBytesList d) = encodeWords m := by
  rw [bytes_digestBytesList]
  unfold encodeWords
  refine flatMap_range_eq_flatten_ofFn 10 _ _ fun i => ?_
  obtain ⟨u, hu, hcan, heq⟩ := h i
  simp only [hu, Option.getD_some]
  have hv : u.val = (m i).val := by
    rw [← heq]
    unfold V2.Refine.absM31
    exact (ZMod.val_natCast_of_lt hcan).symm
  rw [hv]

private abbrev M31Digest := Array AspisV2.aspis_core.field.M31 10#usize

private theorem bytes_frontier_eq_encodeWords
    (f : Array M31Digest 20#usize)
    (m : Fin 20 → Payment.Digest)
    (h : ∀ j : Fin 20, ∃ row, f.val[j.val]? = some row ∧ V2.Refine.OnlineProof.DigestM31Match row (m j)) :
    V2.Refine.bytes ((List.range 20).flatMap fun j =>
      digestBytesList (f.val[j]?.getD (Array.repeat 10#usize 0#u32))) =
    (List.ofFn fun j : Fin 20 => encodeWords (m j)).flatten := by
  unfold V2.Refine.bytes
  rw [List.map_flatMap]
  refine flatMap_range_eq_flatten_ofFn 20 _ _ fun j => ?_
  obtain ⟨row, hrow, hdm⟩ := h j
  simp only [hrow, Option.getD_some]
  exact bytes_digest_eq_encodeWords row (m j) hdm

private theorem flatten_encodeWords_eq_encodeWords_200 (f : Fin 20 → Payment.Digest) :
    (List.ofFn fun j : Fin 20 => encodeWords (f j)).flatten =
    encodeWords (fun i : Fin (20 * 10) => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
  unfold encodeWords
  have hgen : ∀ (m : ℕ) (g : Fin m → Fin 10 → List UInt8),
      (List.ofFn fun j : Fin m => (List.ofFn fun k : Fin 10 => g j k).flatten).flatten =
      (List.ofFn fun i : Fin (m * 10) => g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).flatten := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro g
      rw [List.ofFn_succ, List.flatten_cons]
      have hsplit :
          List.ofFn (fun i : Fin ((m + 1) * 10) => g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
          List.ofFn (fun k : Fin 10 => g 0 k) ++
          List.ofFn (fun i : Fin (m * 10) => g (finProdFinEquiv.symm i).1.succ (finProdFinEquiv.symm i).2) := by
        apply List.ext_getElem
        · simp; omega
        · intro t ht1 ht2
          have ht : t < (m + 1) * 10 := by rw [List.length_ofFn] at ht1; exact ht1
          rw [List.getElem_ofFn]
          by_cases h10 : t < 10
          · rw [List.getElem_append_left (by simp; exact h10), List.getElem_ofFn]
            have h1 : (finProdFinEquiv.symm ⟨t, ht⟩ : Fin (m + 1) × Fin 10).1 = 0 := by
              ext; simp [finProdFinEquiv]; omega
            have h2 : (finProdFinEquiv.symm ⟨t, ht⟩ : Fin (m + 1) × Fin 10).2 = ⟨t, h10⟩ := by
              ext; simp [finProdFinEquiv]; omega
            rw [h1, h2]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have h1 : (finProdFinEquiv.symm ⟨t, ht⟩ : Fin (m + 1) × Fin 10).1 =
                (finProdFinEquiv.symm ⟨t - (List.ofFn fun k : Fin 10 => g 0 k).length, by simp; omega⟩ : Fin m × Fin 10).1.succ := by
              ext; simp [finProdFinEquiv]; omega
            have h2 : (finProdFinEquiv.symm ⟨t, ht⟩ : Fin (m + 1) × Fin 10).2 =
                (finProdFinEquiv.symm ⟨t - (List.ofFn fun k : Fin 10 => g 0 k).length, by simp; omega⟩ : Fin m × Fin 10).2 := by
              ext; simp [finProdFinEquiv]; omega
            rw [h1, h2]
      rw [hsplit, List.flatten_append, ih (fun j k => g j.succ k)]
  exact hgen 20 (fun j k => le32 (f j k).val)

/-- Pure symbolic `InputBytesMatch fixturePub none (publicBytes fixturePay fixtureEnv)` with
    zero large kernel `decide` reductions and zero SHA-256 evaluation. -/
theorem fixture_inputBytesMatch_none :
    InputBytesMatch fixturePub none (publicBytes fixturePay fixtureEnv) := by
  obtain ⟨v, hv⟩ := encode_public_bytes_of_statementValid fixture_statementValid
  obtain ⟨pay, hpay, hpay_v⟩ := payment_withdrawal_encode_exact _ fixture_statementValid.1
  obtain ⟨live, hlive, hlive_v⟩ := incremental_encode_exact (liveTree fixturePub)
  obtain ⟨after, hafter, hafter_v⟩ := incremental_encode_exact
    { next_leaf_index := fixturePub.transition.candidate_afterstate.next_pair_index
      root := fixturePub.transition.candidate_afterstate.next_root
      frontier := fixturePub.transition.candidate_afterstate.next_frontier }
  have hv_bytes : V2.Refine.bytes v.val =
      V2.Refine.bytes identifier.val ++ V2.Refine.bytes pay.val ++
      V2.Refine.bytes (laneBytes fixturePub) ++ V2.Refine.bytes live.val ++
      V2.Refine.bytes after.val := by
    let c : AspisV2.aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices :=
      { pay_bytes := Array.to_slice pay
        live_tree_bytes := Array.to_slice live
        afterstate_bytes := Array.to_slice after }
    have hcomp : Components fixturePub c :=
      ⟨pay, live, after, hpay, hlive, hafter,
        Array.val_to_slice pay, Array.val_to_slice live, Array.val_to_slice after⟩
    simpa [supplied, c, Array.val_to_slice] using public_agreement hcomp hv
  refine ⟨v, hv, ?_⟩
  rw [hv_bytes]
  have hb1 : V2.Refine.bytes (core.num.U64.to_le_bytes 1#u64).val = u64 1 := by
    rw [u64_to_le_bytes_small' 1#u64 (by decide)]; rfl
  have hb2 : V2.Refine.bytes (core.num.U64.to_le_bytes 2#u64).val = u64 2 := by
    rw [u64_to_le_bytes_small' 2#u64 (by decide)]; rfl
  have h_id : V2.Refine.bytes identifier.val = "ASF24V01".toUTF8.data.toList := by
    unfold V2.Refine.bytes V2.Refine.byte identifier; decide
  have h_lane : V2.Refine.bytes (laneBytes fixturePub) =
      [((fixturePay.nullifier 0).val.toUInt8 &&& 7)] ++ u64 fixturePay.sequenceNumber ++
      u64 fixturePay.sequenceNumber := by
    have h1 : laneBytes fixturePub =
        [3#u8] ++ (core.num.U64.to_le_bytes 1#u64).val ++ (core.num.U64.to_le_bytes 1#u64).val := rfl
    rw [h1, bytes_append, bytes_append, hb1]
    have hnul0 : (fixturePay.nullifier 0).val = 2109873211 := by
      unfold fixturePay; exact ZMod.val_natCast_of_lt (by unfold p; decide)
    rw [hnul0]
    rfl
  have h_pay_dm := fixture_statementMatch.payment_variant
  have h_pay : V2.Refine.bytes pay.val = Run.payment fixturePay fixtureEnv := by
    rw [hpay_v]
    simp only [bytes_append, V2.Refine.word_bytes]
    have hmw : V2.Refine.bytes AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24.val =
        "ASP24WD1".toUTF8.data.toList := by
      unfold V2.Refine.bytes V2.Refine.byte AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24
      decide
    have hpad4 : V2.Refine.bytes [0#u8, 0#u8, 0#u8, 0#u8] = le32 0 := by
      unfold V2.Refine.bytes V2.Refine.byte le32; decide
    have hanch : V2.Refine.bytes (digestBytesList (match fixturePub.payment with | .Withdrawal w => w.anchor_root | _ => Array.repeat 10#usize 0#u32)) =
        encodeWords fixturePay.anchor :=
      bytes_digest_eq_encodeWords _ fixturePay.anchor h_pay_dm.2.2.2.2.2.2.2.1
    have hnull : V2.Refine.bytes (digestBytesList (match fixturePub.payment with | .Withdrawal w => w.nullifier | _ => Array.repeat 10#usize 0#u32)) =
        encodeWords fixturePay.nullifier :=
      bytes_digest_eq_encodeWords _ fixturePay.nullifier h_pay_dm.2.2.2.2.2.2.2.2.1
    have hchg : V2.Refine.bytes (digestBytesList (match fixturePub.payment with | .Withdrawal w => w.change_commitment | _ => Array.repeat 10#usize 0#u32)) =
        encodeWords fixturePay.change :=
      bytes_digest_eq_encodeWords _ fixturePay.change h_pay_dm.2.2.2.2.2.2.2.2.2
    have hasset : (fixturePay.asset : M).val = 77 := by
      unfold fixturePay; exact ZMod.val_natCast_of_lt (by unfold p; decide)
    have hamt : (fixturePay.amount : M).val = 250 := by
      unfold fixturePay; exact ZMod.val_natCast_of_lt (by unfold p; decide)
    have hfee : (fixturePay.fee : M).val = 37 := by
      unfold fixturePay; exact ZMod.val_natCast_of_lt (by unfold p; decide)
    have hpool : V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.pool.val | _ => []) =
        Run.addr fixturePay.pool := by
      unfold fixturePub fixturePay Run.addr V2.Refine.bytes V2.Refine.byte; decide
    have hdom : V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.deployment_domain.val | _ => []) =
        Run.addr fixturePay.domain := by
      unfold fixturePub fixturePay Run.addr V2.Refine.bytes V2.Refine.byte; decide
    have hdest : V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.destination_token_account.val | _ => []) =
        Run.addr fixturePay.destination := by
      unfold fixturePub fixturePay Run.addr V2.Refine.bytes V2.Refine.byte; decide
    have hpayout : V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.fee_payout_token_account.val | _ => []) =
        Run.addr fixturePay.payout := by
      unfold fixturePub fixturePay Run.addr V2.Refine.bytes V2.Refine.byte; decide
    have hdeliv : V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.delivery_digest.val | _ => []) =
        Run.addr fixtureEnv.delivery := by
      unfold fixturePub fixtureEnv Run.addr V2.Refine.bytes V2.Refine.byte; decide
    change V2.Refine.bytes AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24.val ++
      V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.pool.val | _ => []) ++
      V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.deployment_domain.val | _ => []) ++
      V2.Refine.bytes (core.num.U64.to_le_bytes 1#u64).val ++
      le32 (77#u32).val ++
      V2.Refine.bytes (digestBytesList (match fixturePub.payment with | .Withdrawal w => w.anchor_root | _ => Array.repeat 10#usize 0#u32)) ++
      V2.Refine.bytes (digestBytesList (match fixturePub.payment with | .Withdrawal w => w.nullifier | _ => Array.repeat 10#usize 0#u32)) ++
      le32 (250#u32).val ++
      V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.destination_token_account.val | _ => []) ++
      V2.Refine.bytes [0#u8, 0#u8, 0#u8, 0#u8] ++
      V2.Refine.bytes (digestBytesList (match fixturePub.payment with | .Withdrawal w => w.change_commitment | _ => Array.repeat 10#usize 0#u32)) ++
      le32 (37#u32).val ++
      V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.fee_payout_token_account.val | _ => []) ++
      V2.Refine.bytes (match fixturePub.payment with | .Withdrawal w => w.delivery_digest.val | _ => []) ++
      V2.Refine.bytes [0#u8, 0#u8, 0#u8, 0#u8] = Run.payment fixturePay fixtureEnv
    rw [hmw, hpool, hdom, hb1, hanch, hnull, hdest, hpad4, hchg, hpayout, hdeliv]
    unfold Run.payment
    simp only [Bool.false_eq_true, ↓reduceIte, hasset, hamt, hfee, List.append_assoc]
    rfl
  have h_live : V2.Refine.bytes live.val = Run.state fixturePay.appendIndex fixturePay.current fixturePay.frontier := by
    rw [hlive_v, bytes_append, bytes_append]
    have hcurr : V2.Refine.bytes (digestBytesList (liveTree fixturePub).root) = encodeWords fixturePay.current := by
      apply bytes_digest_eq_encodeWords
      intro i
      fin_cases i <;>
        exact ⟨_, rfl, by unfold CanonM31 p; decide, by unfold fixturePay V2.Refine.absM31; decide⟩
    have hfr := bytes_frontier_eq_encodeWords (liveTree fixturePub).frontier
      (fun j : Fin 20 => fixturePay.frontier j.val) fixture_statementMatch.frontier
    change V2.Refine.bytes (core.num.U64.to_le_bytes 1#u64).val ++
      V2.Refine.bytes (digestBytesList (liveTree fixturePub).root) ++
      V2.Refine.bytes ((List.range 20).flatMap fun j =>
        digestBytesList ((liveTree fixturePub).frontier.val[j]?.getD (Array.repeat 10#usize 0#u32))) =
      Run.state fixturePay.appendIndex fixturePay.current fixturePay.frontier
    rw [hb1, hcurr, hfr, flatten_encodeWords_eq_encodeWords_200]
    rfl
  have h_after : V2.Refine.bytes after.val = Run.state fixturePay.next fixturePay.nextRoot fixturePay.after := by
    rw [hafter_v, bytes_append, bytes_append]
    have hnext := bytes_digest_eq_encodeWords fixturePub.transition.candidate_afterstate.next_root
      fixturePay.nextRoot fixture_statementMatch.next_root
    have haft := bytes_frontier_eq_encodeWords fixturePub.transition.candidate_afterstate.next_frontier
      (fun j : Fin 20 => fixturePay.after j.val) fixture_statementMatch.after
    change V2.Refine.bytes (core.num.U64.to_le_bytes 2#u64).val ++
      V2.Refine.bytes (digestBytesList fixturePub.transition.candidate_afterstate.next_root) ++
      V2.Refine.bytes ((List.range 20).flatMap fun j =>
        digestBytesList (fixturePub.transition.candidate_afterstate.next_frontier.val[j]?.getD (Array.repeat 10#usize 0#u32))) =
      Run.state fixturePay.next fixturePay.nextRoot fixturePay.after
    rw [hb2, hnext, haft, flatten_encodeWords_eq_encodeWords_200]
    rfl
  unfold publicBytes
  rw [h_id, h_pay, h_lane, h_live, h_after]
  simp only [List.append_assoc]
  rfl

theorem fixture_commonCaller_none :
    CommonCaller fixturePub none fixturePay fixtureEnv :=
  ⟨fixture_inputBytesMatch_none, fixture_statementValid, fixture_statementMatch⟩

/-! ## 4. Concrete Real-Proof Witness (`ae8c6915...`, 65,372 bytes, `attempt = 0 < 8`) -/

/-- Concrete 65,372-byte `Vec Std.U8` holding the pinned `V2-PIN-5` withdrawal proof `ae8c6915...`. -/
def fixtureProofVec : alloc.vec.Vec Std.U8 :=
  alloc.vec.Vec.from fixtureProof.val fixtureProof.property

theorem fixtureProofVec_len : fixtureProofVec.val.length = 65372 := by
  simpa [fixtureProofVec, alloc.vec.Vec.from_val] using fixtureProof_len

theorem fixtureProofVec_bytes : V2.Refine.bytes fixtureProofVec.val = fixtureProofBytes := by
  simpa [fixtureProofVec, alloc.vec.Vec.from_val] using fixtureProof_bytes

/-- Live oracle function completing the recorded 1,263-query trace of `ae8c6915...`. -/
def fixtureOracle : ROFunction :=
  fun k => V2.Refine.value (completion frozenTrace k)

theorem fixtureOracle_traceSound :
    TraceSound (fun k => digestBlock (fixtureOracle k)) frozenTrace := by
  intro k d hmem
  dsimp only
  have hcomp : digestBlock (fixtureOracle k) = completion frozenTrace k :=
    digestBlock_value _
  rw [hcomp]
  exact traceSound_completion fixture_cleanTrace.consistent k d hmem

/-- Pinned `V2-PIN-5` withdrawal statement lifted into `AspisV2Wrap4`. -/
def fixtureStmtWrap4 :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24 :=
  fromVerifierStatement fixturePub

/-- Matching `PairForestTerminalRequest24` for the `V2-PIN-5` withdrawal fixture. -/
def fixtureReqWrap4 :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24 where
  verifier_profile := Array.repeat 32#usize 1#u8
  verifier_release := Array.repeat 32#usize 2#u8
  pool := fixtureStmtWrap4.transition.live_snapshot.pool
  output_lane := fixtureStmtWrap4.transition.output_lane
  checkpoint_sequence := fixtureStmtWrap4.transition.checkpoint_sequence
  payment := fixtureStmtWrap4.payment

/-- Non-vacuous real-proof acceptance of pinned `V2-PIN-5` `verify_unobserved` on `ae8c6915...`
    under `roDigest32At fixtureOracle`, derived from `iff.AcceptingFixture` + `iff.TopIff`
    without evaluating SHA-256. -/
theorem fixture_wrap4_verify_unobserved_ok (hAlloc : VerifierAllocations) :
    AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
      (roDigest32At fixtureOracle) fixtureStmtWrap4 (alloc.vec.Vec.deref fixtureProofVec) () =
      .ok (.Ok ()) := by
  refine verify_unobserved_roDigest32At_of_modelAccepted hAlloc fixtureOracle frozenTrace
    fixturePay fixtureEnv fixtureStmtWrap4 fixtureProofVec
    fixtureOracle_traceSound fixture_cleanTrace ?_ ?_
  · rw [fixtureStmtWrap4, toVerifierStatement_fromVerifierStatement]
    exact fixture_commonCaller_none
  · rw [fixtureProofVec_bytes]
    exact fixture_modelAccepted_true

private theorem wrap4_payment_encode_eq_verifier
    (p : AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24) :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode (fromVerifierPayment p) =
      AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode p := by
  cases p <;> with_unfolding_all rfl

private theorem wrap4_afterstate_encode_eq_verifier
    (s : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24) :
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
        (fromVerifierStatement s).transition.candidate_afterstate =
      AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
        s.transition.candidate_afterstate := by
  cases s with
  | mk p tr =>
    cases tr with
    | mk ls ca ol cs =>
      cases ca; with_unfolding_all rfl

theorem fixtureReqWrap4_encode_ok :
    ∃ req_bytes,
      AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode fixtureReqWrap4 =
        .ok (.Ok req_bytes) := by
  obtain ⟨pay_b, hpay⟩ := payment_encode_of_validate fixture_statementValid.1
  have hpayW : AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
      fixtureReqWrap4.payment = .ok (.Ok pay_b) := by
    change AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
      (fromVerifierPayment fixturePub.payment) = _
    rw [wrap4_payment_encode_eq_verifier, hpay]
  obtain ⟨s0, b0, hs0, hc0, _⟩ := index_mut_copy_val (Array.repeat 429#usize 0#u8) 0#usize 8#usize
    AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.MAGIC_REQUEST_24 (by decide) (by decide) (by decide)
  let o1 := b0 (Array.to_slice AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.MAGIC_REQUEST_24)
  obtain ⟨s1, b1, hs1, hc1, _⟩ := index_mut_copy_val o1 8#usize 40#usize fixtureReqWrap4.verifier_profile (by decide) (by decide) (by decide)
  let o2 := b1 (Array.to_slice fixtureReqWrap4.verifier_profile)
  obtain ⟨s2, b2, hs2, hc2, _⟩ := index_mut_copy_val o2 40#usize 72#usize fixtureReqWrap4.verifier_release (by decide) (by decide) (by decide)
  let o3 := b2 (Array.to_slice fixtureReqWrap4.verifier_release)
  obtain ⟨s3, b3, hs3, hc3, _⟩ := index_mut_copy_val o3 72#usize 104#usize fixtureReqWrap4.pool (by decide) (by decide) (by decide)
  let o4 := b3 (Array.to_slice fixtureReqWrap4.pool)
  have hupd : ∃ o5, Array.update o4 104#usize fixtureReqWrap4.output_lane = Result.ok o5 := by
    simp [Array.update, o4.property]
  obtain ⟨o5, ho5⟩ := hupd
  obtain ⟨s4, b4, hs4, hc4, _⟩ := index_mut_copy_val o5 105#usize 113#usize
    (core.num.U64.to_le_bytes fixtureReqWrap4.checkpoint_sequence) (by decide) (by decide) (by decide)
  let o6 := b4 (Array.to_slice (core.num.U64.to_le_bytes fixtureReqWrap4.checkpoint_sequence))
  obtain ⟨s5, b5, hs5, hc5, _⟩ := index_mut_copy_val o6 113#usize 429#usize pay_b (by decide) (by decide) (by decide)
  have h429 : Usize.wrapping_add 113#usize AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES = 429#usize := by
    unfold AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
    apply UScalar.eq_of_val_eq
    have hsz : 429 < UScalar.size .Usize := UScalar.hSize 429#usize
    rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt hsz
  refine ⟨b5 (Array.to_slice pay_b), ?_⟩
  unfold AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.encode
  simp only [hpayW, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_lift,
    hs0, hc0, hs1, hc1, hs2, hc2, hs3, hc3, ho5, hs4, hc4, h429, hs5, hc5,
    Aeneas.Std.uncurry, o1, o2, o3, o4, o6]

theorem fixtureStmtWrap4_afterstate_encode_ok :
    ∃ after_bytes,
      AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
        fixtureStmtWrap4.transition.candidate_afterstate = .ok after_bytes := by
  obtain ⟨a, ha⟩ := afterstate_encode_total fixturePub.transition.candidate_afterstate
  refine ⟨a, ?_⟩
  rw [fixtureStmtWrap4, wrap4_afterstate_encode_eq_verifier, ha]

/-- **Concrete Real-Proof Witness for `Wrap4ReceiptPasses` (and `Wrap4ProofVerified`)**:
    With `o_real := .ok (.Ok (fixtureProofVec, Array.repeat 4#usize 0#usize, 0#u8))`
    (holding the real 65,372-byte `V2-PIN-5` withdrawal proof `ae8c6915...` at `attempt = 0 < 8`),
    ALL FOUR conjuncts of `Wrap4ReceiptPasses` hold NON-VACUOUSLY:
    - `fixtureReqWrap4.encode` succeeds,
    - `fixtureStmtWrap4.transition.candidate_afterstate.encode` succeeds,
    - `carrier.len = 0 ≤ 65535`, AND
    - `o_real` actually returns `Ok (fixtureProofVec, _, 0)` with `0 < 8`, `length = 65372`,
      and `verify_unobserved (roDigest32At fixtureOracle) fixtureStmtWrap4 (Vec.deref fixtureProofVec) () = .ok (.Ok ())`. -/
theorem wrap4ReceiptPasses_real_witness (hAlloc : VerifierAllocations) :
    let o_real : ProverOutput := .ok (.Ok (fixtureProofVec, Array.repeat 4#usize 0#usize, 0#u8))
    Wrap4ReceiptPasses (roDigest32At fixtureOracle) () fixtureReqWrap4 fixtureStmtWrap4
      (Slice.from [] (by simp)) o_real ∧
    (∃ proof ranks attempt,
      o_real = .ok (.Ok (proof, ranks, attempt)) ∧
      attempt.val < 8 ∧
      proof.val.length = 65372 ∧
      V2.Refine.bytes proof.val = fixtureProofBytes ∧
      AspisV2Wrap4.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved
        (roDigest32At fixtureOracle) fixtureStmtWrap4 (alloc.vec.Vec.deref proof) () = .ok (.Ok ())) := by
  intro o_real
  have hpass : Wrap4ReceiptPasses (roDigest32At fixtureOracle) () fixtureReqWrap4 fixtureStmtWrap4
      (Slice.from [] (by simp)) o_real := by
    refine ⟨fixtureReqWrap4_encode_ok, fixtureStmtWrap4_afterstate_encode_ok,
      by simp [Slice.from_val], ?_⟩
    intro proof ranks attempt heq _
    have h1 := core.result.Result.Ok.inj (Result.ok_injective heq)
    have hp : proof = fixtureProofVec := (Prod.mk.inj h1).1.symm
    subst hp
    exact ⟨fixtureProofVec_len, fixture_wrap4_verify_unobserved_ok hAlloc⟩
  exact ⟨hpass, ⟨fixtureProofVec, Array.repeat 4#usize 0#usize, 0#u8,
    rfl, by decide, fixtureProofVec_len, fixtureProofVec_bytes,
    fixture_wrap4_verify_unobserved_ok hAlloc⟩⟩

end V2.Wrap4.Witness
