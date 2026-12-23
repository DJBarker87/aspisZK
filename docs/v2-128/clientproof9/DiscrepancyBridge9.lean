import PrivateDraws9
import WireMatch9
import OpenHashRefine9
import Obligations8

noncomputable section
namespace V2.ClientProof.DiscrepancyBridge9
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Thirteen V2.Coupling.Fourteen V2.Coupling.Fifteen
open V2.ClientProof.PrivateDraws9 V2.ClientProof.WireMatch9
open V2.ClientProof.OpenHashRefine9 V2.ClientProof.Obligations8
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

attribute [local irreducible] fullMerkleLayer c1LeafDigest c2LeafDigest foldedLeafDigest c1Col32 c2Col10 foldedCol10

/-! ## Bridging Discharged Draw-Identification, Rank-Guard, and Wire-Assembly Obligations
into `Decision15.arithmetic`

Combines:
1. `PrivateDraws9`: all 13 private-draw equalities (`mask_nonce`, `field_entropy`, `leaf_seed`,
   `binding`, `salt_root`, `c1_salt`, `c2_salt`, `fold_salt`, `noise_seed`, `helper_seed`,
   `nonzero_of_ok`, `rustRunningSeq_of_ok`, `helper_draws_of_ok`) discharged unconditionally
   from `live12` (`W.ok i = true`);
2. `Obligations8`: both rank-guard clauses (`hiding_rank_f5_matches_joint` and
   `trace_guard_w24_matches_rank12`) discharged unconditionally on `Gate15`;
3. `OpenHashRefine9`: random-oracle abstraction (`OpenHash.OraclePair` proved by `rfl` for
   every `H : MultiRho3.Hash`) and concrete SHA-256 bridge (`Seeded15.native`);
4. `WireMatch9`: `Wire.encode (release L i q) i = Wire.encode L i`, `openingBytes_eq_wire_opening`,
   `pad_eq_wire_pad`, `hints_eq_wire_hintsAt`, `attemptWireOk_eq_wire_encode`, and
   `fields_of_trial_ok`.

Given a gate state `g : Gate15` whose computed ranks, coefficients, point weights, and query
indices match the model challenge tuple `Z i = challenges (replies L i)`, and whose successful
trial emission satisfies `AttemptWireOk` with section payloads matching `L`, this module proves
`Decision15.arithmetic` directly (zero new axioms). -/

/-- Exact `Gate15` match with model challenge tuple `z = challenges (replies L i)`:
ranks, joint coefficients `(a, b)`, point weights `w`, and query indices `q`. -/
structure GateMatchesModel (e : Fin RO.orderF ≃ Sound.F) (z : Trial.Pool) (g : Gate15) : Prop where
  hr0 : (g.ranks.val[0]'(by rw [g.ranks.property]; decide)).val =
    Module.finrank F (StrictRank.spareD (Concrete.blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))))
  hr1 : (g.ranks.val[1]'(by rw [g.ranks.property]; decide)).val =
    Module.finrank F (StrictRank.allD (Concrete.blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))))
  hr2 : (g.ranks.val[2]'(by rw [g.ranks.property]; decide)).val =
    Module.finrank F (LinearMap.range (Concrete.blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))).random)
  hr3 : (g.ranks.val[3]'(by rw [g.ranks.property]; decide)).val =
    Module.finrank F (LinearMap.range (Concrete.blocks (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))).whole)
  ha : CanonG g.a
  hb : CanonG g.b
  halo : absF g.a.lo = V2.ZK3.Honest.value e 15 z.2
  hahi : absF g.a.hi = V2.ZK3.Honest.value e 16 z.2
  hblo : absF g.b.lo = V2.ZK3.Honest.value e 17 z.2
  hbhi : absF g.b.hi = V2.ZK3.Honest.value e 18 z.2
  hw : ∃ zs : Fin 3 → F × F,
    (∀ k : Fin 3,
      let p := Trial.pointsOf e Trial.Domain.node (Trial.remaining z)
      zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2))) ∧
    PointWeightsInv (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)).x zs g.w
  hqlt : ∀ qi : Fin 21,
    ((Array.to_slice g.q).val[qi.val]'(by rw [Array.to_slice, Slice.from_val, g.q.property]; exact qi.isLt)).val < 2097152
  hqnode : ∀ qi : Fin 21,
    2 * (Trial.Domain.factored
      ((Array.to_slice g.q).val[qi.val]'(by rw [Array.to_slice, Slice.from_val, g.q.property]; exact qi.isLt)).val).1 ^ 2 - 1 =
    (Trial.pointsOf e Trial.Domain.node (Trial.remaining z)).node qi

/-- Both rank-guard clauses of `Decision15.arithmetic` follow unconditionally from
`GateMatchesModel` (zero external axioms). -/
theorem gate_rank_guards_match (e : Fin RO.orderF ≃ Sound.F) (z : Trial.Pool) (g : Gate15)
    (hm : GateMatchesModel e z g) :
    (joint g = .ok (decide (StrictRank.basis e z ∧ StrictRank.four (Trial.model e Trial.Domain.node z).joint))) ∧
    (if StrictRank.rank12 e Trial.Domain.node z then
      ∃ v, columns g = .ok (.Ok v)
    else
      columns g = .ok (.Err verifier.Error.Rejected)) := by
  obtain ⟨zs, hzs, hw⟩ := hm.hw
  exact ⟨hiding_rank_f5_matches_joint e z g.ranks g.a g.b
      hm.hr0 hm.hr1 hm.hr2 hm.hr3 hm.ha hm.hb hm.halo hm.hahi hm.hblo hm.hbhi,
    trace_guard_w24_matches_rank12 e z g.w g.q zs hzs hw hm.hqlt hm.hqnode⟩

/-- Section-wise wire-payload correspondence between a successful `AttemptWireOk` emission and
the model log `l` at attempt `i`. -/
structure WireSectionsMatch (O : Bytes → Block) (c1_salt c2_salt fold_salt : Block)
    (l : Log) (i : Fin 8)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (sem_bytes : Vec U8)
    (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
    (folded_root : Block)
    (q1 : Vec aspis_core.field.decic.Decic) (hq1_l : q1.val.length = 256)
    (is : Fin 21 → Line₁) : Prop where
  his : is = Wire.indices l i
  hsem : ProverRefine2.bytes sem_bytes.val = octets (root l i 0) ++ Campaign.Seeded.Online.Wire.semantic l i
  hfold : ood_bytes ++ inactive_b ++ c0_bytes ++ octets (value folded_root) ++ c1_bytes ++ final_bytes =
    Wire.folding l i
  hopen : ∀ j : Fin 21,
    openingBytes O base_coeffs h1_coeffs h2_coeffs d_coeffs
      (fun k => absG (q1.val[k.val]'(by rw [hq1_l]; exact k.isLt)))
      c1_salt c2_salt fold_salt (Exchange.line (is j)).val (Exchange.line (is j)).isLt =
    Wire.opening l i j
  hpad0 :
    let u_c : Locations := fun j => (Exchange.line (is j)).val
    ∀ n < 21, ∀ k ∈ (active u_c n).image sibling \ active u_c n,
      value (fullMerkleLayer O (c1LeafDigest O c1_salt (c1Col32 base_coeffs d_coeffs)) n k) =
        Wire.layer l i 0 n k
  hpad1 :
    let u_c : Locations := fun j => (Exchange.line (is j)).val
    ∀ n < 21, ∀ k ∈ (active u_c n).image sibling \ active u_c n,
      value (fullMerkleLayer O (c2LeafDigest O c2_salt (c2Col10 h1_coeffs h2_coeffs)) n k) =
        Wire.layer l i 1 n k
  hpad2 :
    let u_f : Locations := fun j => (is j).1.val
    ∀ n < 21, ∀ k ∈ (active u_f n).image sibling \ active u_f n,
      value (fullMerkleLayer O (foldedLeafDigest O fold_salt
        (foldedCol10 (Vec.deref q1) (by simpa [Vec.deref] using hq1_l))) n k) =
        Wire.layer l i 2 n k
  hcert : cert_b = Wire.certificate l i

/-- Complete reduction of `Decision15.arithmetic` at a live attempt `i`:
discharges both rank-guard branches via `gate_rank_guards_match`, discharges wire assembly
via `attemptWireOk_eq_wire_encode` and `fields_of_trial_ok`, and reduces `Decision15.arithmetic`
to the early-exit, gate-match, and `AttemptWireOk` section-correspondence facts. -/
theorem arithmetic_of_gate_and_wire
    (H : MultiRho3.Hash)
    (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints)
    (e : Fin RO.orderF ≃ Sound.F) (π : Equiv.Perm Observer.Expansion) (req : Request)
    (i : Fin 8)
    (hcircle :
      let L := MultiRho3.logOf e H req (bundle H s e π req)
      (Trial.model e Trial.Domain.node (challenges (replies L i))).circle = none →
      checkpoint H p tr s lo hi i = .ok (.Err .Rejected))
    (hscan :
      let L := MultiRho3.logOf e H req (bundle H s e π req)
      (Trial.model e Trial.Domain.node (challenges (replies L i))).circle ≠ none →
      (Trial.model e Trial.Domain.node (challenges (replies L i))).scan = none →
      checkpoint H p tr s lo hi i = .ok (.Err .Transcript))
    (hgate :
      let L := MultiRho3.logOf e H req (bundle H s e π req)
      let z := challenges (replies L i)
      (Trial.model e Trial.Domain.node z).circle ≠ none →
      (Trial.model e Trial.Domain.node z).scan ≠ none →
      ∃ g : Gate15, checkpoint H p tr s lo hi i = .ok (.Ok g) ∧ GateMatchesModel e z g)
    (hemit :
      let L := MultiRho3.logOf e H req (bundle H s e π req)
      let z := challenges (replies L i)
      (Trial.model e Trial.Domain.node z).circle ≠ none →
      (Trial.model e Trial.Domain.node z).scan ≠ none →
      StrictRank.basis e z ∧ StrictRank.four (Trial.model e Trial.Domain.node z).joint →
      StrictRank.rank12 e Trial.Domain.node z →
      ∀ q, chooseSet z.1.2 = some q →
      ∃ (c1_salt c2_salt fold_salt : Block)
        (proof : Vec U8) (ranks : Array Usize 4#usize)
        (base_coeffs : Array (Array M31 1024#usize) 27#usize)
        (d_coeffs h1_coeffs h2_coeffs : Array Quintic 1024#usize)
        (sem_bytes : Vec U8)
        (ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b : Bytes)
        (folded_root : Block)
        (q1 : Vec aspis_core.field.decic.Decic) (hq1_l : q1.val.length = 256)
        (is : Fin 21 → Line₁),
        trial H p tr s lo hi i = .ok (.Ok (proof, ranks)) ∧
        AttemptWireOk (Coupling.block ∘ H) c1_salt c2_salt fold_salt proof
          base_coeffs d_coeffs h1_coeffs h2_coeffs sem_bytes
          ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is ∧
        WireSectionsMatch (Coupling.block ∘ H) c1_salt c2_salt fold_salt L i
          base_coeffs d_coeffs h1_coeffs h2_coeffs sem_bytes
          ood_bytes inactive_b c0_bytes c1_bytes final_bytes cert_b folded_root q1 hq1_l is) :
    arithmetic H p tr s lo hi e π req i := by
  unfold arithmetic
  dsimp only
  set L := MultiRho3.logOf e H req (bundle H s e π req)
  set z := challenges (replies L i)
  by_cases hc : (Trial.model e Trial.Domain.node z).circle = none
  · simp only [hc, ↓reduceIte]
    exact hcircle hc
  simp only [hc, ↓reduceIte]
  by_cases hs : (Trial.model e Trial.Domain.node z).scan = none
  · simp only [hs, ↓reduceIte]
    exact hscan hc hs
  simp only [hs, ↓reduceIte]
  obtain ⟨g, hchk, hgm⟩ := hgate hc hs
  refine ⟨g, hchk, ?_⟩
  obtain ⟨hjoint, hcols⟩ := gate_rank_guards_match e z g hgm
  by_cases htest : StrictRank.basis e z ∧ StrictRank.four (Trial.model e Trial.Domain.node z).joint
  · simp only [htest]
    have hjoint_true : joint g = .ok true := by
      simpa [htest] using hjoint
    refine ⟨hjoint_true, ?_⟩
    by_cases hrank : StrictRank.rank12 e Trial.Domain.node z
    · simp only [hrank, ↓reduceIte] at hcols ⊢
      obtain ⟨v, hv⟩ := hcols
      refine ⟨⟨v, hv⟩, fun q hq => ?_⟩
      obtain ⟨c1s, c2s, fs, proof, ranks, bc, dc, h1c, h2c, sem, ood, inact, c0, c1, fin, cert,
        froot, q1, hq1, is, htrial, hwire, hsec⟩ := hemit hc hs htest hrank q hq
      have hbytes := attemptWireOk_eq_wire_encode (Coupling.block ∘ H) c1s c2s fs proof
        bc dc h1c h2c sem ood inact c0 c1 fin cert froot q1 hq1 is hwire L i q hq
        hsec.his hsec.hsem hsec.hfold hsec.hopen hsec.hpad0 hsec.hpad1 hsec.hpad2 hsec.hcert
      exact fields_of_trial_ok H p tr s lo hi i g v hchk hjoint_true hv proof ranks
        (Wire.encode (release L i q) i) htrial hbytes
    · simp only [hrank, ↓reduceIte] at hcols ⊢
      exact hcols
  · simp only [htest, ↓reduceIte]
    simpa [htest] using hjoint

#print axioms gate_rank_guards_match
#print axioms arithmetic_of_gate_and_wire
end V2.ClientProof.DiscrepancyBridge9
