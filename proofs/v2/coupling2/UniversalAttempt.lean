import Window
import UniversalPrefix
import UniversalReplay
import UniversalFrames

noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ProverRefine5 Prover8.Term
open aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

variable (H : MultiRho3.Hash) (s : Digest) (i : Fin 8) (e : Fin orderF ≃ F)
  (x : Wire.PublicPayment) (pub : PairForestTerminalStatement24)
  (a : Prover7.Rows) (t : Tables)
local notation "P₀" => (Input.bytes (Wire.statement x))
local notation "inst" => (pureDigest32 (block ∘ H))

def replayCall := continueAt (helpersAt H s i pub a t)
  (OpenHash.V2.ProverRefine4.replayInput (host H) (fast H) inst () pub t.lo t.hi)

def pad (r : ReplayIn) (size : r.buf.val.length = 64472) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (r.buf.val ++ List.replicate 900 0#u8)
    (by rw [List.length_append,List.length_replicate,size]; exact usize_max_ge_big _ (by decide))

theorem paddedSize (r : ReplayIn) (size) : (pad r size).val.length = 65372 := by
  rw [pad,alloc.vec.Vec.from_val,List.length_append,List.length_replicate,size]

def index (r : ReplayIn) (j : Fin 21) :=
  (r.queries.val[j.val]'(by rw [r.queries.property]; exact j.isLt)).val

def Padded (r : ReplayIn) :=
  ∃ size : r.buf.val.length = 64472,
    (∀ j, index r j < 2^21) ∧
    ∀ v, f5w24_one_tx.compute_geometry_hints_f5 r.queries = .ok (.Ok v) →
      ∃ rel query, Replay.Arithmetic (pad r size) (paddedSize r size) (block ∘ H) pub v r rel query

attribute [local irreducible] Mask.Runs Wire.Joint.realTrace
  OpenHash.AspisV2Prover.beforeHelpers TraceStateRefines

theorem replay (lib : Prover11.Pinned11)
    (h : ∀ r, replayCall H s i pub a t = .ok (.Ok r) → Padded H pub r) :
    ReplayAt inst pub () (replayCall H s i pub a t) := by
  generalize replayCall H s i pub a t = run at *
  cases run with
  | div => trivial
  | vis => trivial
  | ret res =>
    cases res with
    | Err => trivial
    | Ok r =>
      obtain ⟨size,small,ar⟩ := h r rfl
      let lines := fun j => Exchange.line.symm ⟨index r j,small j⟩
      have ord : ∀ j, (Exchange.line (lines j)).val = index r j := by
        intro j; simp only [lines,Equiv.apply_symm_apply]
      obtain ⟨v,run,_,inv⟩ := compute_geometry_hints_f5_refines lib.isErr_eq r.queries lines ord
      obtain ⟨rel,query,check⟩ := ar v run
      exact ⟨rel,query,Replay.replay (pad r size) (paddedSize r size) _ pub lib r
        (by simp [pad,alloc.vec.Vec.deref]) lines ord v inv check⟩

def Residual :=
  Mask.available (block ∘ H) (legacySeed H P₀ s i) ∧
  ∀ r, replayCall H s i pub a t = .ok (.Ok r) → Padded H pub r

theorem execution (lib : Prover11.Pinned11) (f : PublicFields x pub)
    (w : Online.Witness (Wire.statement x)) (eq : w.2.1.1 = logical a)
    (ok : (MultiRho3.permSeed MultiRho3.traceOrder e P₀ (H (List.ofFn (P₀).bytes)) H s).ok i = true)
    (extra : Residual H s i x pub a t) :
    Nonempty (Execution H P₀ s i (pair pub a) t e (Wire.Attempted.coeffWitness w.2.1.1)) := by
  obtain ⟨m,built⟩ := construct H P₀ s i e lib f.fingerprints ok
    ((Mask.exactSchedule _ _).mpr extra.1)
  obtain ⟨z,hit,data⟩ := through H s i e x pub a t lib f ok m built
  have zero := conditions (Wire.statement x) w eq data
  rw [eq,correspondence]
  refine ⟨⟨Prover7.terminal x.data.toStatement,payment_terminal _ _ f.fields f.valid f.transition,
    m,_,built,?_,?_,?_⟩⟩
  · exact state H s i e x pub a t lib f ok m built
  · exact ⟨z,hit,zero⟩
  · exact replay H s i pub a t lib extra.2

#print axioms replay
#print axioms execution
end V2.Coupling.Universal
