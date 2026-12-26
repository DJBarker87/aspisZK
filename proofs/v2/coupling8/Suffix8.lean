import Claims8
import Vectors8
import Hints8
import Live7
noncomputable section
namespace V2.Coupling.R3.Cert
open Aeneas Aeneas.Std AspisV2Prover aspis_core.field.decic
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open Publication7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 360000
attribute [local irreducible] Wire.points Wire.claims Wire.foldedMessage MultiRho3.logOf
  Cert.build Wire.certificate

local notation "e₀" => Cost2.v2EquivF_comp
variable (H : MultiRho3.Hash) (s : Prefix) (y : Dependence.Y)
def claim (k : ℕ) := claims (points e₀ (challenges s)) (challenges s) e₀ s y k

theorem pairBytes (x : G) : decicBytes (reprG x) = pack x := by
  rw [bytes_basis8 _ (liftG x).1,(liftG x).2]; rfl

theorem claimBytes : ∃ b, f5w24_one_tx.claims_bytes_g (reprG (claim s y 0))
    (reprG (claim s y 1)) = .ok b ∧ bytes b.val = payload s y 0 := by
  obtain ⟨b,h,e⟩ := claims_bytes_g_refines (reprG (claim s y 0)) (reprG (claim s y 1))
  rw [pairBytes,pairBytes] at e
  exact ⟨b,h,e⟩

def certificateRun := build H s (array64 (foldedMessage y)) (array64 (replayDual s))
def hintRun := f5w24_one_tx.compute_geometry_hints_f5 (queries s)
def suffix (bs : Bytes) :=
  ∃ cert hints, certificateRun H s y = .ok cert ∧ hintRun s = .ok (.Ok hints) ∧
    bs = bytes cert.val ++ bytes hints.val

variable (D : IOP.Geometry M F G) (a : PublicPayment) (inp : InputPair)
  (ha : R3.Witness.admissible D a inp) (w : Coins) (i : Fin 8)
local notation "wit" => (R3.Witness.construct D e₀ a inp ha)
local notation "L" => (MultiRho3.logOf e₀ H (Online.request wit) w)
local notation "x" => (replies L i)
local notation "V" => (values (statement a) (Attempted.coeffWitness (wit).2.1.1) w i x)
variable (hie : ResultIsErrSpec)

include hie in
theorem runs (hl : live e₀ w L i) (hw : verdict e₀ L i = .inr (some (challenges x))) :
    reads H x V ∧
    (∃ cert, certificateRun H x V = .ok cert ∧ cert.val.length = 480 ∧
      bytes cert.val = Wire.certificate L i) ∧
    (∃ hints, hintRun x = .ok (.Ok hints) ∧ hints.val.length = 420 ∧
      bytes hints.val = inverse L i) := by
  obtain ⟨r,cert⟩ := published H D a inp ha w i hl hw
  exact ⟨r,cert _ _ (arraySpec (foldedMessage V) _ (fun _ _ => rfl)) (arraySpec _ _ (dual x)),
    compute_geometry_hints_f5_refines hie (queries x) (lineAt x) (order x)⟩

include hie in
theorem unique (hl : live e₀ w L i) (hw : verdict e₀ L i = .inr (some (challenges x)))
    (bs : Bytes) : suffix H x V bs ↔ bs = Wire.certificate L i ++ inverse L i := by
  obtain ⟨_,⟨c,hc,_,ec⟩,⟨h,hh,_,eh⟩⟩ := runs H D a inp ha w i hie hl hw
  constructor
  · rintro ⟨c',h',hc',hh',rfl⟩
    rw [hc] at hc'
    rw [hh] at hh'
    simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at hc' hh'
    subst c' h'
    rw [ec,eh]
  · exact fun eq => ⟨c,h,hc,hh,by rw [eq,ec,eh]⟩

variable (t : Fin 8 → Retry5.Trial)
def mismatch :=
  live e₀ w L i ∧
    (((verdict e₀ L i).isLeft ∧ t i ≠ .ok (.Err .Rejected)) ∨
      (verdict e₀ L i = .inr none ∧ t i ≠ .ok (.Err .Transcript)) ∨
      (verdict e₀ L i = .inr (some (challenges x)) ∧
        ¬∃ v ranks bs, t i = .ok (.Ok (v,ranks)) ∧
          bytes v.val = front L i ++ bs ∧ suffix H x V bs))

include hie in
theorem faultIff : fault e₀ w L t i ↔ mismatch H D a inp ha w i t := by
  unfold fault mismatch
  apply and_congr_right
  intro h
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro win
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
    ((StrictRank.publishes e₀ Trial.Domain.node _ _).mp win).1.2.1
  obtain ⟨a₁,a₂,a₃,_⟩ := replayInputs e₀ (Online.request wit) w H L
    (chronological _ _ _ _) i h win q hq
  simp only [a₁,a₂,a₃,true_and,unique H D a inp ha w i hie h win,exists_and_left,exists_eq_right,
    List.append_assoc]

#print axioms claimBytes
#print axioms runs
#print axioms unique
#print axioms faultIff
end V2.Coupling.R3.Cert
