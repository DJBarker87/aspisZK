import Withdrawal9
import Replay8

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover7.Withdrawal V2.Prover8.Witness
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
attribute [local irreducible] log recordedProof body padded inverse atLine paddedVec hintVec

theorem pad_length : paddedVec.val.length = 65372 := by
  have h := congrArg List.length padded_bytes
  simpa only [V2.ProverRefine2.bytes,List.length_map,padded_len] using h

def region (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ 65372) :=
  (vec_index_range_u8_ok paddedVec a b hab (by rw [pad_length]; exact hb)).choose

theorem read_region (a b : Usize) (hab hb) :
    Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) paddedVec
      {start := a, «end» := b} = Result.ok (region a b hab hb) ∧
    (region a b hab hb).val = (paddedVec.val.drop a.val).take (b.val-a.val) :=
  (vec_index_range_u8_ok paddedVec a b hab (by rw [pad_length]; exact hb)).choose_spec

def openings9 := region 12952#usize 32440#usize (by decide) (by decide)
def round0 := region 9880#usize 10120#usize (by decide) (by decide)
def round1 := region 10152#usize 10392#usize (by decide) (by decide)

def weights (r : ReplayIn) (h : CanonF r.rho) :=
  (powers_f_refines 21#usize (by decide) (by decide) r.rho h).choose

variable [t : Tape]

structure Arithmetic (r : ReplayIn) (rel query : Decic) : Prop where
  rho : CanonF r.rho
  prepared : ∃ (v : f5w24_verify.PreparedF5W24) (g : Array Decic 30#usize),
    f5w24_verify.PreparedF5W24.from_proof alg stmt (Vec.deref paddedVec) ()
        (Array.repeat 30#usize Decic.ZERO) = Result.ok (.Ok v,g) ∧
    v.queries = r.queries ∧ v.rho = r.rho ∧ v.alpha = r.pair ∧ v.point_alpha = r.alpha ∧
    v.z = r.z ∧ v.kappa = r.kappa ∧ v.state = r.state ∧ CanonG v.claim ∧
    ∃ (geo : QueryGeometryF5) (proj : ProjectedF5) (merged : Array Decic 4#usize)
        (lhs rhs mid : Decic),
      checked_geometry_f5 r.queries (Vec.deref hintVec) = Result.ok (.Ok geo) ∧
      (∃ len : geo.line_z.val.length = 21,
        (∀ i : Fin 21, CanonM31 (geo.line_z.val[i.val]'(by rw [len]; exact i.isLt))) ∧
        (∀ i : Fin 21, absM31 (geo.line_z.val[i.val]'(by rw [len]; exact i.isLt)) =
            replayLineZ (r.queries.val[i.val]'(by rw [r.queries.property]; exact i.isLt)).val)) ∧
      projected_f5 (weights r rho) geo = Result.ok (.Ok proj) ∧
      joint_base_g openings9 g proj.circle = Result.ok (.Ok merged) ∧
      line_sums_and_cubic_g openings9 r.queries geo (weights r rho) (Vec.deref proj.line)
        r.pair merged = Result.ok (lhs,rhs,query) ∧
      core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic lhs rhs = Result.ok false ∧
      finish_relation_round_g round0 (r.pair.val[0]'(by rw [r.pair.property]; decide)) v.claim =
        Result.ok (.Ok mid) ∧
      finish_relation_round_g round1 (r.pair.val[1]'(by rw [r.pair.property]; decide)) mid =
        Result.ok (.Ok rel)

theorem replay (lib : PinnedAt Tape.O) {r : ReplayIn} (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) {rel query} (check : Arithmetic r rel query) :
    VerifierReplaySpec alg stmt () (Vec.deref r.buf) r.alpha r.z r.kappa r.rho
      r.pair r.queries r.state rel query := by
  obtain ⟨v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,geo,proj,merged,l,rhs,mid,
    eg,hg,ep,ej,eline,ec,e0,e1⟩ := check.prepared
  constructor
  intro buf eq
  rw [buffer pre buf eq]
  refine ⟨v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,?_⟩
  intro hints run
  rw [generated_hints lib.isErr_eq ord] at run
  have e := core.result.Result.Ok.inj (Result.ok_injective run)
  subst hints
  exact ⟨geo,proj,merged,l,rhs,weights _ check.rho,openings9,round0,round1,mid,eg,hg,
    (powers_f_refines 21#usize (by decide) (by decide) r.rho check.rho).choose_spec.1,
    (read_region 12952#usize 32440#usize (by decide) (by decide)).1,ep,ej,eline,ec,
    (read_region 9880#usize 10120#usize (by decide) (by decide)).1,e0,
    (read_region 10152#usize 10392#usize (by decide) (by decide)).1,e1⟩

#print axioms read_region
#print axioms replay
end
end V2.Prover9
