import compose.Security
import compose.Inventory
import compose.Prover

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace V2.Compose
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Campaign V2Model V2.SimSound3 V2.Cost2
open V2.Funds2.MarkerUniqueness24 V2.Funds5 V2.Funds5P V2.Funds10

variable {R I V : Type} {h m Q k t : ℕ}

namespace Experiment
variable (E : Experiment R I V h m Q k)

def unique (s : Sample R h Q) : Prop :=
  ((E.spends s).map ident).Nodup ∧
  Keeps E.pool.pid (E.run s).initial (E.run s).final ∧
  ∀ q ∈ E.spends s, ¬ Spent E.pool.pid (E.run s).initial (ident q) ∧
    Spent E.pool.pid (E.run s).final (ident q)

def start (s : Sample R h Q) := cash E.pool.vault (E.run s).initial
def finish (s : Sample R h Q) := cash E.pool.vault (E.run s).final

def conserved (s : Sample R h Q) : Prop :=
  E.finish s + ((E.run s).events.map outgoing).sum =
    E.start s + ((E.run s).events.map incoming).sum ∧
  ∀ seen created, PairLeafCR seen → PairLeafZeroPreimage seen →
    ∀ x : Inventory (E.start s) (E.run s).events seen created,
    ∃ remaining : Multiset Digest,
      (created : Multiset Digest) = (inputs x : Multiset Digest) + remaining ∧
      E.finish s = ((E.run s).events.map reserve).sum + (remaining.map x.value).sum

def custody (s : Sample R h Q) : Prop :=
  (∀ q ∈ E.spends s, ∃ i, E.authorised s q i) ∧
  (E.finish s < E.start s → ∃ q i, 0 < paid q.withdrawal + paid q.fee ∧
    E.authorised s q i ∧ (¬ E.missed s → ∃ w, E.extracted s i w)) ∧
  ∀ q ∈ E.spends s, ∀ profile release pool domain lane seq live pay,
    AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
    AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
      (Aeneas.Std.Array.to_slice pay)

/-- When an accepted offer is the output of the linked PIN-5 attempt,
the same bytes have both the prover layout and the extraction guarantee. -/
def honestAttempt (s : Sample R h Q) : Prop :=
  ∀ q i, E.authorised s q i →
    (E.offer s i).pay.toStatement = V2.Prover7.Withdrawal.statement →
    ∀ proof, Fixture.Issued proof → V2.Refine.bytes proof.val = (E.offer s i).proof →
      V2.Prover7.Withdrawal.layout proof ∧ proof.val.length = 65372 ∧
      (¬ E.missed s → ∃ w,
        Extracts (E.offer s i).pay (E.offer s i).env Q (E.trace s) (V2.Refine.bytes proof.val) w ∧
        V2Model.D1AirRelation V2.Prover7.Withdrawal.statement V2.Sound.Geom.v2Geometry w)

structure Security (t : ℕ) : Prop where
  soundness : mass E.law E.starkFailure ≤ starkTerm Q k + shaTerm Q ∧
    ∀ s, E.honestAttempt s
  noDoubleSpend : ∀ s, E.unique s
  conservation : ∀ s, E.conserved s
  authorisation : ∀ s, E.custody s
  resistance : mass E.law E.redirect ≤
    starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k)
  privacy : (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    Close E.observed E.simulated privacyLimit ∧
    620900 / 10^45 < privacyLimit ∧ privacyLimit < 620901 / 10^45 ∧ privacyLimit < dy 130

end Experiment

theorem compose_of_serial (E : Experiment R I V h m Q k)
    (vf : VerifierRefinesModel5) (hp : ProverRefinesModel5)
    (rt : E.Runtime) (C : E.Coupling) (A : E.SerialReduction t)
    (crypto : E.GamesFor A) : E.Security t := by
  have funds := fun s => funds_pin5_w24_joint rt.sdk rt.joint (rt.history s)
  refine ⟨⟨E.sound vf rt,?_⟩,?_,?_,?_,E.redirect_serial_le vf rt A crypto,⟨C.asks,E.privacy C⟩⟩
  · intro s q i auth stmt proof issued bytes
    have layout := Fixture.issued_layout hp.withdrawal issued
    refine ⟨layout,V2.Prover7.Withdrawal.size layout,?_⟩
    intro good
    obtain ⟨w,ext⟩ := E.extract_of_authorised vf rt auth good
    rw [bytes,← stmt]
    refine ⟨w,ext,?_⟩
    obtain ⟨_,_,_,_,_,air,_⟩ := ext
    exact air
  · intro s
    have f := (funds s).1
    exact ⟨f.unique,f.retained,fun q mem => ⟨f.fresh q mem,f.occupied q mem⟩⟩
  · intro s
    exact ⟨(funds s).1.balance,fun _ _ => note_balance rt.sdk (rt.history s)⟩
  · intro s
    refine ⟨E.authorised_of_spend rt s,?_,fun q mem => ((funds s).2 q mem).2⟩
    intro drop
    obtain ⟨q,mem,pos,_⟩ := payout_requires_proof_w24 rt.sdk (rt.history s) drop
    obtain ⟨i,auth⟩ := E.authorised_of_spend rt s q mem
    exact ⟨q,i,pos,auth,E.extract_of_authorised vf rt auth⟩

theorem compose_of_refinements (E : Experiment R I V h m Q k)
    (vf : VerifierRefinesModel5) (hp : ProverRefinesModel5)
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t)
    (crypto : E.CryptoAssumptionsD1 t) : E.Security t :=
  compose_of_serial E vf hp rt C (E.ofOpening A)
    ⟨crypto.pre,crypto.prf,crypto.nullifier A.code A.salt A.cost⟩

theorem v2_composed_security_pin5 (E : Experiment R I V h m Q k)
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t)
    (crypto : E.CryptoAssumptionsD1 t) : E.Security t :=
  compose_of_refinements E verifier_checked prover_checked rt C A crypto

#print axioms v2_composed_security_pin5
end V2.Compose
