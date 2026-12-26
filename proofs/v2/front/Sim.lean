import d1campaign.Shared

noncomputable section
namespace V2Model.D1Route.Concrete
open V2.SimSound3 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/- Adapted from Priv3.Priv.P16.SimTape. Tape padding has no SHA client.
Retain each published transaction query and every Merkle query, including
cache hits. Client requests already have their own trace. -/
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
def dialogue {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment) :
    {n r : ℕ} → Client I V n r → (Fin n → SimStep) →
    (Q : ℕ) → r + 1124 * n ≤ Q → Words Q →
    Exchange.Trace → Store → Exchange.Trace → List I → List Digest → Exchange.Trace → SimExec I × Exchange.Trace
  | _, _, .done _, _, Q, _, w, tr_pure, P_tx, tr_ask, qs, txParents, log =>
    (⟨tr_ask, qs, tr_pure, padDummies Q tr_pure w, P_tx, txParents⟩,log)
  | _, _, .ask b k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents, log =>
    match P_tx b with
    | some d =>
      dialogue e family (k d) ω Q (by omega) w tr_pure P_tx ((b, d) :: tr_ask) qs txParents log
    | none =>
      let tw := tailWords (by omega) w
      let y := (tr_pure.lookup b).getD tw.1
      dialogue e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents log
  | _, _, .pay i k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents, log =>
    let step := ω 0
    let ω' := Fin.tail ω
    match step.1 with
    | .inr isScan =>
      dialogue e family (k (serialise (failed [] isScan))) ω' Q (by omega) w
        tr_pure P_tx tr_ask (i :: qs) txParents log
    | .inl (rs, z, b, y) =>
      let att := Fin.ofNat 8 rs.length
      match sampleOfZ e z with
      | none =>
        dialogue e family (k .failedScan) ω' Q (by omega) w
          tr_pure P_tx tr_ask (i :: qs) txParents log
      | some s =>
        let x₀ := tape step.2 z
        let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
        let vs := disclosedVerts s
        have hvs : vs.length ≤ 1124 := disclosedVerts_length_le s
        let res := execMerkle val att vs x₀ tr_pure Q (by omega) w
        let o := V2.ZK3.Campaign.Seeded.Online.Outcome.published att s (release (publicLog res.1 val e (statement (family i))) att s)
        let P_tx' := publishTx (traceStore res.2.1) P_tx o
        let txParents' := txParentsOf e res.1 att ++ txParents
        dialogue e family (k (serialise o)) ω' (Q - vs.length) (by omega) res.2.2
          res.2.1 P_tx' tr_ask (i :: qs) txParents'
          ((List.finRange 245).filterMap (fun j => releasedTx o (.inr (att,j))) ++
            res.2.1.take vs.length ++ log)

variable {I V : Type} {n r k : ℕ}

theorem dialogue_eq (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (t : Client I V n r) (ω : Fin n → SimStep) (Q : ℕ) (hq : r + 1124*n ≤ Q)
    (w : Words Q) (tr : Exchange.Trace) (p : Store) (a : Exchange.Trace)
    (qs : List I) (ps : List Digest) (log : Exchange.Trace) :
    (dialogue e family t ω Q hq w tr p a qs ps log).1 =
      execSim e family t ω Q hq w tr p a qs ps := by
  induction t generalizing Q tr p a qs ps log with
  | done => rfl
  | ask b f ih =>
    simp only [dialogue,execSim]
    cases p b <;> apply ih
  | pay i f ih =>
    simp only [dialogue,execSim]
    cases (ω 0).1 with
    | inr => apply ih
    | inl t =>
      obtain ⟨rs,z,b,y⟩ := t
      dsimp only
      cases sampleOfZ e z <;> apply ih

def simulate (b : Live.Plan I V n r k) (t : Live.Tape n r) :=
  dialogue v2EquivF_comp b.family b.client t.1 _ le_rfl t.2 [] start [] [] [] []

theorem simulate_eq (b : Live.Plan I V n r k) (t : Live.Tape n r) :
    (simulate b t).1 = Live.sim b.family b.client t := dialogue_eq ..

def transcript (k : ℕ) (tr : Exchange.Trace) : List (Work.Call k) :=
  tr.map fun p => .sha .outside p.1 p.2

theorem replay (tr : Exchange.Trace) :
    (transcript k tr).filterMap Work.requestOf = tr := by
  induction tr <;> simp_all [transcript,Work.requestOf]

#print axioms dialogue_eq
#print axioms simulate_eq
#print axioms replay
end V2Model.D1Route.Concrete
