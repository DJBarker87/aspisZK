import OrderedCalls
noncomputable section
namespace V2.Campaign
open V2.SimSound V2.Cost2 V2.Sound.Geom V2.Sound.GeomDec
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.Refine V2.Refine.Fwd8 V2.Refine.OnlineProof V2.Redirect V2.Cost2.Security

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment) (client : Client I V n Q)
local notation "E" => v2EquivF_comp
local notation "T" => Q + 1124*n

private theorem programmed {P a m} (h : TraceEmbed P a m) {x d b}
    (tx : P x = some b) (mem : (x,d) ∈ a) : d = b := by
  induction h with
  | nil => cases mem
  | cons_merkle _ _ _ ih => exact ih mem
  | cons_tx hp _ ih =>
    rcases List.mem_cons.mp mem with e | e
    · cases e
      exact Option.some.inj (hp.symm.trans tx)
    · exact ih e
  | cons_both hp _ _ ih =>
    rcases List.mem_cons.mp mem with e | e
    · cases e
      simp [hp] at tx
    · exact ih e

theorem seen_consistent (sw : Tape n Q) : TraceConsistent (seen family client sw).1 := by
  have inv := execSim_invariants E family client sw.1 sw.2
  have cons : TraceConsistent (sim family client sw).tr_pure_final := by
    rw [show (sim family client sw).tr_pure_final =
        byteRun (simUser E family client sw.1) T [] sw.2 from
      execSim_tr_pure_eq_byteRun E family client sw.1 sw.2]
    exact byteRun_consistent _ _ _
  intro x d e hd he
  cases eq : (sim family client sw).P_tx x with
  | some b => exact (programmed inv.embed eq hd).trans (programmed inv.embed eq he).symm
  | none =>
    have lift : ∀ {v}, (x,v) ∈ (seen family client sw).1 →
        (x,v) ∈ (sim family client sw).tr_pure_final := by
      intro v hv
      have mid := traceEmbed_merkle_mem inv.embed eq hv
      rw [← inv.final_drop] at mid
      exact List.mem_of_mem_drop mid
    exact cons (lift hd) (lift he)

theorem seen_consistent_pin3 (sw : Tape n Q) :
    TraceConsistent (Pin3Wire.mapTrace (seen family client sw).1) := by
  have hc : TraceConsistent (seen family client sw).1 := seen_consistent family client sw
  intro k d₁ d₂ h₁ h₂
  have hm₁ := List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) h₁
  have hm₂ := List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) h₂
  change (Pin3Wire.swapHeader k, d₁) ∈ Pin3Wire.mapTrace (Pin3Wire.mapTrace (seen family client sw).1) at hm₁
  change (Pin3Wire.swapHeader k, d₂) ∈ Pin3Wire.mapTrace (Pin3Wire.mapTrace (seen family client sw).1) at hm₂
  rw [Pin3Wire.mapTrace_involutive] at hm₁ hm₂
  exact hc hm₁ hm₂

def newInput (v : View I) (c : Call) :=
  ∀ i ∈ v.2, publicBytes c.pay c.env ≠ publicBytes (family i).data (family i).envelope

def executions (k : ℕ) (sw : Tape n Q) :=
  ∀ j ≤ k, ∀ cs : Fin j → Call,
    (∀ i, scheduled (Pin3Wire.mapTrace (seen family client sw).1) (cs i) ∧
      newInput family (seen family client sw) (cs i)) →
    ∃ b : Fin j → Offer, (∀ i, sameInput (cs i) (b i)) ∧
      Pin3.recovered T (sim family client sw).tr_pure_final b

theorem on_shared_tape (res : ExactReservations) (sw : Tape n Q)
    (avoid : ¬ TxDigestHit (sim family client sw).toSimState)
    (complete : ¬ Pin3.missing family client sw) : executions family client k sw := by
  intro j _ cs runs
  have clean : Pin3.covered (simUser E family client sw.1) T (sim family client sw).tr_pure_final := by
    rw [show (sim family client sw).tr_pure_final =
        byteRun (simUser E family client sw.1) T [] sw.2 from
      execSim_tr_pure_eq_byteRun E family client sw.1 sw.2]
    exact Classical.byContradiction complete
  have ready : ∀ i, selected family (seen family client sw) (cs i) := by
    intro i
    have ok := returned_of_scheduled (seen_consistent_pin3 family client sw) (runs i).1
    exact ⟨ok,Links.linked ok,(runs i).2⟩
  choose b same acc using fun i =>
    transferCall family client res sw avoid clean (cs i) (ready i)
  exact ⟨b, same, Pin3.recoverBatch clean b acc⟩

#print axioms seen_consistent
#print axioms on_shared_tape
end V2.Campaign
