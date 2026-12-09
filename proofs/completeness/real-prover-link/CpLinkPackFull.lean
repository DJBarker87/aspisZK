import PlatformWord
import CpLinkPackRounds
import CpLinkPackEmitted2

/-!
# Round 2 (C2) Full Emitted `one_tx::pack` Functional Correctness (`CpLinkPackFull`)

Composes the two complete emitted halves of `ProverAspis.verifier.candidate.one_tx.pack`:
1. `CpLinkPackRounds.emitted_final_sumcheck_rounds_eq_g32` (emitted 6-round Stage-D sumcheck
   certificate generator = G32 `AspisRefine.HonestCertificate.certificate` + causal rows 33..39
   transcript + `CompleteV2.Arith.HonestRounds`, 0 stdlib axioms), and
2. `CpLinkPackEmitted2.emitted_pack_nodes_eq_wire` (emitted multiproof node merger = exact
   55,815-byte wire `"ASPIS\0\0\2" ++ proof[8..28359] ++ paddedTreeSlot 0..2 ++ certificate`,
   ZERO Merkle hashing).

Result (`emitted_one_tx_pack_eq_g32_wire`):
Whenever `final_sumcheck_vectors` produces canonical 64-element Stage-D inputs
`(p, claim, rhs2, f, relation, query)` on a 57,607-byte core proof whose compact node slots
`0..5` come from three Merkle trees `nodeVal 0, 1, 2`, the actual emitted
`ProverAspis.verifier.candidate.one_tx.pack` unconditionally returns `ok (.Ok packed)` of exact
length `55,815` whose bytes are:
  `"ASPIS\0\0\2" ++ proof[8..28359] ++ paddedTreeSlot 0 ++ paddedTreeSlot 1 ++ paddedTreeSlot 2 ++ cert`,
where `cert` (384 bytes) equals G32's `AspisRefine.HonestCertificate.certificate` for
`HonestFinalRowsW5.roundsFrom` driven by the exact causal transcript on rows `33..39`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open PTOP.R2L.C PTOP.R2L.S8 PVQM31
open AspisAcceptance (EW KQ)
open AspisRefine.HonestFinalRowsW5 AspisRefine.HonestCertificate

/-- **Full Emitted `one_tx::pack` Functional Correctness (`emitted_one_tx_pack_eq_g32_wire`)**.

Composes `emitted_final_sumcheck_rounds_eq_g32` (`CpLinkPackRounds`) and
`emitted_pack_nodes_eq_wire` (`CpLinkPackEmitted2`) inside `ProverAspis.verifier.candidate.one_tx.pack`:
from any `final_sumcheck_vectors` output `(p, claim, rhs2, f, relation, query)` on a core proof
with valid compact node slots, emitted `one_tx::pack` unconditionally returns `ok (.Ok packed)`
of exact length `55,815` whose bytes match the exact G32 packed wire layout (magic header
`"ASPIS\0\0\2"`, verbatim body `proof[8..28359]`, 3 zero-hash merged multiproof tree slots
`paddedTreeSlot 0..2`, and G32's 384-byte `HonestCertificate.certificate` on rows `33..39`). -/
theorem emitted_one_tx_pack_eq_g32_wire
    {H : Type} (d : aspis_core.digest.Digest32 H)
    (hDigTotal : ∀ h parts, ∃ out, d.digest h parts = ok out)
    (hSort : StdSortUnstableU32) (hDedup : StdVecDedupU32)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H)
    (p : verifier.Prepared)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (f relation : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (query : alloc.vec.Vec aspis_core.field.QM31)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hvecs : verifier.candidate.one_tx.final_sumcheck_vectors d pub proof hash =
      ok (.Ok (p, claim, rhs2, f, relation, query)))
    (hplen : 57607 ≤ proof.val.length)
    (hqbound : ∀ u ∈ p.queries.val, u.val < 2 ^ 18)
    (hclaim_c : CanonWide claim) (hrhs2_c : CanonWide rhs2)
    (hf_len : f.val.length = 64) (hrel_len : relation.val.length = 64) (hq_len : query.val.length = 64)
    (hf_c : AllCanonWide f.val) (hrel_c : AllCanonWide relation.val) (hq_c : AllCanonQM31 query.val)
    (hslots : ∀ (t : Nat) (_ : t < 3) (b : Nat) (_ : b < 2) (B : List Nat),
      B.Pairwise (· < ·) →
      (∀ q, q ∈ B ↔ ∃ u ∈ p.queries.val.slice (if b = 0 then 0 else 10) (if b = 0 then 10 else 22),
        q = if t = 2 then u.val / 4 else u.val) →
      (suppliedPositions 18 B).length ≤ compactSlotNodes (3 * b + t) ∧
      SlotMatchesTree proof (3 * b + t) (suppliedPositions 18 B) (nodeVal t)) :
    ∃ (packed cert : alloc.vec.Vec U8)
      (M0 M1 M2 : List Nat)
      (cb : Array U8 64#usize)
      (lambda : aspis_core.field.QM31)
      (t1 : transcript.Transcript H)
      (cs : Fin 6 → aspis_core.field.QM31)
      (ts : Fin 7 → transcript.Transcript H)
      (rounds : List (KQ × EW × EW))
      (hR : rounds.length = 6),
      verifier.candidate.one_tx.pack d pub proof hash = ok (.Ok packed) ∧
      packed.val.length = 55815 ∧
      cert.val.length = 384 ∧
      M0.Pairwise (· < ·) ∧ M1.Pairwise (· < ·) ∧ M2.Pairwise (· < ·) ∧
      (∀ q, q ∈ M0 ↔ ∃ u ∈ p.queries.val, q = u.val) ∧
      (∀ q, q ∈ M1 ↔ ∃ u ∈ p.queries.val, q = u.val) ∧
      (∀ q, q ∈ M2 ↔ ∃ u ∈ p.queries.val, q = u.val / 4) ∧
      packed.val =
        verifier.candidate.one_tx.format.MAGIC.val ++
        (proof.val.slice 0 28359).drop 8 ++
        paddedTreeSlot 0 M0 (nodeVal 0) ++
        paddedTreeSlot 1 M1 (nodeVal 1) ++
        paddedTreeSlot 2 M2 (nodeVal 2) ++
        cert.val ∧
      cb.val.map AspisRefine.codecByte =
        AspisR33.claimsPayload (absEW claim) (absEW rhs2) ∧
      transcript.Transcript.scalar_k d { state := p.state, hash } 33#u8 (Array.to_slice cb) =
        ok (lambda, t1) ∧
      CanonQM31 lambda ∧
      ts 0 = t1 ∧
      (∀ i : Fin 6, CanonQM31 (cs i)) ∧
      (∀ i : Fin 6, ∃ s4 : Slice U8,
        s4.val = (cert.val.drop (64 * i.val)).take 64 ∧
        transcript.Transcript.scalar_k d (ts i.castSucc)
          (U8.ofNatCore (34 + i.val) (by change 34 + i.val < 2 ^ 8; omega)) s4 =
          ok (cs i, ts i.succ)) ∧
      rounds = AspisRefine.HonestFinalRowsW5.roundsFrom
        (List.ofFn (fun i : Fin 6 => absKQ (cs i))) (absWideVec f)
        (fun j => absWideSlice (alloc.vec.Vec.deref relation) j +
          AspisR1.LiteralOpeningView.eK
            (absQM31Slice (alloc.vec.Vec.deref query) j * absKQ lambda)) ∧
      cert.val.map AspisRefine.codecByte =
        AspisRefine.HonestCertificate.certificate (roundsCertPairs rounds hR) ∧
      AspisRefine.CompleteV2.Arith.HonestRounds AspisR1.LiteralOpeningView.eK rounds (absWideVec f)
        (fun j => absWideSlice (alloc.vec.Vec.deref relation) j +
          AspisR1.LiteralOpeningView.eK
            (absQM31Slice (alloc.vec.Vec.deref query) j * absKQ lambda)) := by
  have hrel_d : (alloc.vec.Vec.deref relation).val = relation.val := by
    simp [alloc.vec.Vec.deref]
  have hq_d : (alloc.vec.Vec.deref query).val = query.val := by
    simp [alloc.vec.Vec.deref]
  obtain ⟨cert, cb, lambda, t1, cs, ts, rounds, hR, hrounds_ok, hcert_len,
      hcb_mod, hsk33, hlam_c, hts0, hcs_c, hsk_all, hrounds_eq, hcert_eq, hhonest⟩ :=
    emitted_final_sumcheck_rounds_eq_g32 d hDigTotal p claim rhs2 f
      (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) hash
      hclaim_c hrhs2_c hf_len (by simpa [hrel_d] using hrel_len) (by simpa [hq_d] using hq_len)
      hf_c (by simpa [hrel_d] using hrel_c) (by simpa [hq_d] using hq_c)
  obtain ⟨M0, M1, M2, packed, hM0, hM1, hM2, hM0m, hM1m, hM2m, hpn_ok, hpacked_len, hpacked_val⟩ :=
    emitted_pack_nodes_eq_wire hSort hDedup proof p.queries
      (alloc.vec.Vec.deref cert) nodeVal hplen (by simpa using hcert_len) hqbound hslots
  refine ⟨packed, cert, M0, M1, M2, cb, lambda, t1, cs, ts, rounds, hR,
    ?_, hpacked_len, hcert_len, hM0, hM1, hM2, hM0m, hM1m, hM2m, ?_,
    hcb_mod, hsk33, hlam_c, hts0, hcs_c, hsk_all, hrounds_eq, hcert_eq, hhonest⟩
  · unfold verifier.candidate.one_tx.pack
    rw [hvecs, bind_ok]
    change Aeneas.Std.bind
      (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok (p, claim, rhs2, f, relation, query))) _ = _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    change (do
      let certificate ←
        verifier.candidate.one_tx.final_sumcheck_rounds d p claim rhs2 f
          (alloc.vec.Vec.deref relation) (alloc.vec.Vec.deref query) hash
      verifier.candidate.one_tx.pack_nodes proof p.queries (alloc.vec.Vec.deref certificate)) =
      ok (.Ok packed)
    rw [hrounds_ok, bind_ok, hpn_ok]
  · simpa using hpacked_val

#print axioms emitted_one_tx_pack_eq_g32_wire

end CpLink
end
