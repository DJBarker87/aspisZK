import Batch
import fwd8.Adaptive8

noncomputable section
namespace V2.Campaign
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

structure Call where
  pay : Payment.Public
  env : Envelope
  pub : PairForestTerminalStatement24
  slices : Option CanonicalPublicSlices
  proof : Slice U8
  digest : SolanaDigest

def returned (z : Exchange.Trace) (c : Call) :=
  Payment.validate c.pay = some c.pay.toStatement ∧
  PublicMatch c.pub c.slices (publicBytes c.pay c.env) ∧
  StatementMatch c.pub c.pay.toStatement ∧
  verify_unobserved_with_slices (dispatch (recordedHandler z))
    c.pub c.slices c.proof c.digest = Result.ok (.Ok ())

def sameInput (c : Call) (a : Offer) :=
  a.pay = c.pay ∧ a.env = c.env ∧ a.proof = bytes c.proof.val ∧ hints a.proof a.order

theorem toOffer {Q : ℕ} {u : User} {z : Exchange.Trace} (res : ExactReservations)
    (clean : covered u Q z) (c : Call) (ok : returned z c) :
    ∃ a, sameInput c a ∧ accepts Q z a := by
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have lift : ∃ l, Nonempty (Lift v2EquivFDec u Q z l) ∧ Clean (fun _ _ _ => False) l := by
    rw [← (show v2EquivF_comp = v2EquivFDec from
      Equiv.ext V2.Cost2.Referee.v2EquivF_comp_eq_v2EquivFDec)]
    exact ⟨g, ⟨v⟩, RO.unmarked hg⟩
  obtain ⟨l, ⟨vl⟩, ol⟩ := lift
  obtain ⟨val, inputs, stmt, ret⟩ := ok
  let H := completion z
  obtain ⟨ps, run, sub⟩ := recorded_acceptance ret
  rw [← param_explicit H, Fwd8Param.V2.Refine.Explicit.exact_verify_unobserved_with_slices] at run
  have exec := (Fwd8Param.V2.Refine.Fwd8.executes_iff_logsWith H (param_sha H)).mpr run
  obtain ⟨accept,_,eq⟩ := (Fwd8Param.V2.Refine.verifier_execution H H (param_sha H)
    c.pub c.slices c.proof c.digest (ps.map keyBytes) _).mp ⟨ps,exec,rfl⟩
  rw [← eq] at sub
  obtain ⟨_,r,_,_,_,src,_,lt,rec,st,_,_,_,succ,leaves,_,_,_,acc⟩ :=
    Fwd8Param.V2.Refine.Fwd8.emitted_accepts_v8_library4 H (param_sha H)
      c.pay c.env inputs stmt res vl ol sub accept
  refine ⟨⟨c.pay,c.env,bytes c.proof.val,r.claims,r.lines,st⟩,
    ⟨rfl,rfl,rfl,(Fwd8Param.V2.Refine.OnlineProof.source_geometry H src).2⟩, ?_⟩
  rw [accepts_dec]
  exact ⟨val,lt,rec,succ,leaves,acc⟩

def emittedFailure (k Q : ℕ) (z : Exchange.Trace) :=
  ∃ j ≤ k, ∃ cs : Fin j → Call, (∀ i, returned z (cs i)) ∧
    ¬ ∃ b : Fin j → Offer, (∀ i, sameInput (cs i) (b i)) ∧ recovered Q z b

theorem emitted (res : ExactReservations) (u : User) (k Q : ℕ) :
    prob (V2.Sound.event fun y => emittedFailure k Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (missing_le u Q)
  intro y hy
  rw [occurs] at hy ⊢
  obtain ⟨j, _, cs, ok, no⟩ := hy
  intro clean
  choose b same acc using fun i => toOffer res clean (cs i) (ok i)
  exact no ⟨b, same, recoverBatch clean b acc⟩

#print axioms emitted
end V2.Campaign
