import Final9
import Replay9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover7.Withdrawal V2.Prover8.Witness
open V2.ZK3.Honest.Trial V2.ZK3.StrictRank
open V2.ZK3.Concrete (Points)
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.quintic aspis_core.field.decic alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] log recordedProof body padded cert inverse atLine paddedVec hintVec
  certSumcheckTrace fm

def xs (r : ReplayIn) (i : Fin 10) := absF (r.alpha.val[i.val]'(by rw [r.alpha.property]; exact i.isLt))
def zs (r : ReplayIn) (i : Fin 3) :=
  let z := r.z.val[i.val]'(by rw [r.z.property]; exact i.isLt)
  (absF z.x, absF z.y)
def pair (r : ReplayIn) (i : Fin 2) := absG (r.pair.val[i.val]'(by rw [r.pair.property]; exact i.isLt))

structure Canonical (r : ReplayIn) : Prop where
  alpha : ∀ i : Fin 10, CanonF (r.alpha.val[i.val]'(by rw [r.alpha.property]; exact i.isLt))
  z : ∀ i : Fin 3, let a := r.z.val[i.val]'(by rw [r.z.property]; exact i.isLt)
                   CanonF a.x ∧ CanonF a.y
  kappa : CanonF r.kappa
  pair : ∀ i : Fin 2, CanonG (r.pair.val[i.val]'(by rw [r.pair.property]; exact i.isLt))
  circle : ∃ ts : Fin 3 → F, ∀ i, let u := ts i;
                                     zs r i = ((1-u^2)/(1+u^2),2*u/(1+u^2))

variable [t : Tape]

def rounds (r : ReplayIn) (rel query : Decic) : Bytes :=
  let key := octets (value r.state) ++ [0, (160 + 49).toUInt8] ++ le32 80 ++
      (decicBytes rel ++ decicBytes query)
  let d := Tape.O key
  let lam : F := RO.reduce sampleBasis (value (Tape.O (octets (value d) ++ [1])))
  let state := Tape.O (octets (value d) ++ [2])
  let f : ℕ → G := fun j => if hj : j < 64 then absG (fm ⟨j,hj⟩) else 0
  let g : ℕ → G := fun j =>
    (∑ k : Fin 8, dualRawWeightG (xs r) (zs r) k.val j (pair r 0) (pair r 1) *
        algebraMap F G (absF r.kappa ^ k.val)) +
    algebraMap F G lam * (∑ i : Fin 21, algebraMap F G (absF r.rho ^ i.val) *
        algebraMap M G (V2.ZK3.Concrete.line (replayNode (Exchange.line (atLine i)).val) j 6))
  (certSumcheckTrace Tape.O f g state 6 le_rfl).2.1

theorem certificate (lib : PinnedAt Tape.O) {r : ReplayIn} (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) (can : Canonical r) {rel query} (arith : Arithmetic r rel query) :
    ∃ out, f5w24_one_tx.build_certificate_and_hints_f5 alg stmt (Vec.deref r.buf) () =
        Result.ok (.Ok out) ∧
      bytes out.val = body ++ rounds r rel query ++ inverse := by
  have len : (Vec.deref r.buf).val.length = 64472 := by
    rw [vec_deref_val_w,← body_len,← pre,V2.ProverRefine2.bytes,List.length_map]
  obtain ⟨ts,ts_eq⟩ := can.circle
  let p : Points := ⟨xs r, ts, fun _ => 0, absF r.kappa, pair r 0, pair r 1, fun _ => 0⟩
  obtain ⟨out,ok,_,eq⟩ := build_certificate_and_hints_f5_refines alg () Tape.O
    (pureDigest32_spec _) lib.reserve_eq lib.isErr_eq stmt (Vec.deref r.buf) len p (zs r)
    ts_eq r.alpha can.alpha (fun _ => rfl) r.z can.z (fun _ => rfl) r.kappa r.rho
    can.kappa arith.rho rfl r.pair can.pair rfl rfl r.queries atLine ord r.state rel query
    fm canonical (final_bytes pre) (replay lib pre ord arith)
  refine ⟨out,ok,?_⟩
  rw [eq,vec_deref_val_w,pre,← inverse_eq]
  unfold Wire.hintsAt
  rw [indices]
  rfl

#print axioms certificate
end
end V2.Prover9
