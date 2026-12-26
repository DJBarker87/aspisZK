import Bridge11
import Relation11

namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover10 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] log proofVec body cert Events.combined sha256Real
  Prover9.replayCall Prover9.sumCall Lanes AtSum

open f5w24_one_tx alloc.vec Arith
section
variable [t : Tape]

structure ThroughLines (r : ReplayIn) : Prop where
  rho : CanonF r.rho
  prepared : ∃ (v : f5w24_verify.PreparedF5W24) (g : Array Decic 30#usize),
    f5w24_verify.PreparedF5W24.from_proof alg stmt (Vec.deref paddedVec) ()
        (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok v,g) ∧
    v.queries = r.queries ∧ v.rho = r.rho ∧ v.alpha = r.pair ∧ v.point_alpha = r.alpha ∧
    v.z = r.z ∧ v.kappa = r.kappa ∧ v.state = r.state ∧ CanonG v.claim ∧
    ∃ (geo : QueryGeometryF5) (proj : ProjectedF5) (merged : Array Decic 4#usize)
        (lhs rhs query : Decic),
      checked_geometry_f5 r.queries (Vec.deref hintVec) = Result.ok (.Ok geo) ∧
      (∃ len : geo.line_z.val.length = 21,
        (∀ i : Fin 21, CanonM31 (geo.line_z.val[i.val]'(by rw [len]; exact i.isLt))) ∧
        (∀ i : Fin 21, absM31 (geo.line_z.val[i.val]'(by rw [len]; exact i.isLt)) =
            replayLineZ (r.queries.val[i.val]'(by rw [r.queries.property]; exact i.isLt)).val)) ∧
      projected_f5 (Prover9.weights r rho) geo = Result.ok (.Ok proj) ∧
      joint_base_g openings9 g proj.circle = Result.ok (.Ok merged) ∧
      line_sums_and_cubic_g openings9 r.queries geo (Prover9.weights r rho) (Vec.deref proj.line)
        r.pair merged = Result.ok (lhs,rhs,query) ∧
      core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs rhs = Result.ok false ∧
      absG v.claim = evalG claim0 ∧ CanonG query ∧ absG query = evalG queryClaim ∧
      pair r 0 = evalG alpha0 ∧ pair r 1 = evalG alpha1

theorem padded_rounds {r : ReplayIn} (can : Canonical r) (h : ThroughLines r) :
    ∃ rel query, Arithmetic r rel query ∧
      decicBytes rel ++ decicBytes query = Frames.fixture.claims := by
  obtain ⟨v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,geo,proj,merged,l,rhs,query,
    eg,hg,ep,ej,eline,ec,claim,cq,eq,a0,a1⟩ := h.prepared
  obtain ⟨mid,e0,cm,em⟩ := run0 _ _ (can.pair 0) hc a0 claim
  obtain ⟨rel,e1,cr,er⟩ := run1 _ _ (can.pair 1) cm a1 em
  exact ⟨rel,query,⟨h.rho,v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,geo,proj,merged,l,rhs,mid,
    eg,hg,ep,ej,eline,ec,e0,e1⟩,combine_claims rel query cr cq er eq⟩

end

theorem corrected_withdrawal (lib : PinnedAt11 corrected) {r : ReplayIn}
    (reached : @Prover9.replayCall tape (old lib) = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    (lines : @ThroughLines tape r) (hs : r.state = Frames.fixture.state 0)
    (hw : Matches r) :
    ProverRefinesModel5 ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial tape (old lib) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  obtain ⟨rel,query,arith,hc⟩ := @padded_rounds tape r can lines
  exact withdrawal lib reached pre ord can arith hs hc hw

theorem real_withdrawal (lib : Pinned11) (initial : Answers sha256Real) (lanes : Lanes)
    {r : ReplayIn} (reached : @Prover9.replayCall ⟨sha256Real,initial⟩ (old lib) = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    (lines : @ThroughLines ⟨sha256Real,initial⟩ r)
    (hs : r.state = Frames.fixture.state 0) (hw : Matches r) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
        .ok (.Ok (proofVec,ranks,0#u8)) := by
  obtain ⟨rel,query,arith,hc⟩ := @padded_rounds ⟨sha256Real,initial⟩ r can lines
  exact compose lib initial lanes reached pre ord can arith hs hc hw

theorem corrected_contracts (lib : Pinned11)
    (agree : Agrees Selected Events.combined sha256Real) : PinnedAt11 corrected := by
  rw [corrected,(extension_iff _ _).mpr agree]
  exact lib

/-- Start with the pinned host and use the exact-key extension throughout.
The agreement hypothesis is restricted to the selected domain. -/
theorem recorded_issuance (lib : Pinned11) (agree : Agrees Selected Events.combined sha256Real)
    (lanes : Lanes) {r : ReplayIn}
    (reached : @Prover9.replayCall tape (old (corrected_contracts lib agree)) = .ok (.Ok r))
    (pre : bytes r.buf.val = body) (ord : Ordered r.queries) (can : Canonical r)
    (lines : @ThroughLines tape r)
    (hs : r.state = Frames.fixture.state 0) (hw : Matches r) :
    ProverRefinesModel5 ∧ Fixture.Issued proofVec ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, @trial tape (old (corrected_contracts lib agree)) = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  let c := corrected_contracts lib agree
  obtain ⟨hp,enc,ok⟩ := corrected_withdrawal c reached pre ord can lines hs hw
  obtain ⟨rel,query,arith,hc⟩ := @padded_rounds tape r can lines
  refine ⟨hp,?_,enc,ok⟩
  refine @Prover9.issued tape (old c) (counts c) r reached pre ord can rel query arith
    (six (t := tape) corrected_reads hs hc hw) ?_ ?_ ((extension_iff _ _).mpr agree)
  · intro a run
    obtain ⟨ms,h⟩ := at_sum (t := tape) c run
    exact (rows_iff h).mpr lanes
  · intro a run
    obtain ⟨ms,h⟩ := at_sum (t := tape) c run
    exact helper_sums h

#print axioms corrected_contracts
#print axioms recorded_issuance
#print axioms padded_rounds
#print axioms corrected_withdrawal
#print axioms real_withdrawal
end
end V2.Prover11
