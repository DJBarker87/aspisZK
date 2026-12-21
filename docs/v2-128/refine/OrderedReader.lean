import SourceNodes

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open V2.Sound.IOP
variable {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {att : Attempt D Q}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

structure TraceConditions (t : Trace) (Q : ℕ) : Prop where
  separate : ∀ {x y d}, (x,d) ∈ t → (y,d) ∈ t → StateKey x → Eligible y → x = y
  earlier : ∀ {a b : Fin Q} {x y d}, Fresh t a x (digest y 0) → Fresh t b y d →
    StateKey x → Consumer y → a < b
  unique : Uncontested basisF t Q

theorem ordered_history (h : TraceConditions (Refine.history H ks) ks.reverse.length) :
    OrderedStates (Refine.history H ks) ks.reverse.length :=
  ⟨by simp [Refine.history],fun hit => issued_first hit,h.separate,h.earlier⟩

def Requests (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (H : Bytes → Block) :=
  callsOf (Observed.verify_unobserved_with_slices pub o b s) H

structure Reader (H : Bytes → Block) (ks : List Bytes) (x data : Bytes) (r : Values)
    (l : List (Fin (pin3Ks ks).reverse.length))
    (log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l)
    (stops : Stops) (z : Digest) : Prop where
  bound : l.length ≤ 91
  parsed : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
    (Pin3Wire.swapMagic x) r.claims stops data = some z
  valid : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) (script log) stops
  scan : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
    (absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34)
    stops.scan r.p.queries

theorem emitted_reads (h : SHA H) (packing : Packing (v2 basisF) (Game D m))
    {data : Bytes} (inputs : PublicMatch pub o data)
    (trace : TraceConditions (Refine.history (pin3H H) (pin3Ks (Requests pub o b s H)))
      (pin3Ks (Requests pub o b s H)).reverse.length)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) data r l log stops z ∧
        ∀ i, (Online.readCoins basisF D packing (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome := by
  obtain ⟨ps,v,ev,eq,src,l,log,stops,z,short,parse,valid,scan⟩ := source_log h inputs ok
  change ps.map keyBytes = Requests pub o b s H at eq
  rw [← eq] at trace
  exact ⟨ps,v,ev,eq,src,l,log,stops,z,⟨short,parse,valid,scan⟩,
    reservations_read (ordered_history trace) trace.unique parse valid D packing⟩

#print axioms ordered_history
#print axioms emitted_reads
end
end V2.Refine.OnlineProof
