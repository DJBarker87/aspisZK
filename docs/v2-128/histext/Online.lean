import histext.Batch

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.GeomDec V2.Refine.Fwd8 V2.Cost2
local notation "D" => v2Geometry
local notation "L" => v2ScaledLayout
local notation "E" => v2EquivF_comp
local notation "X" => Raw (v2 E)
local notation "M₀" => Record.excluded
local notation "S" => IOP.Game D M₀

abbrev packing := inRounds E D v2Packing_comp
abbrev sampler := grouped (v2 E) S packing
abbrev Aux := Auxiliary D X
abbrev reader (aux : Aux) := scaledReadPrefix D L sampler Exchange.Payload.decode aux
abbrev registry (aux : Aux) := Exchange.book D v2Codes (reader aux)

def inOrder (w : Coins D M₀) (ord : Fin 21 → Line₁) :=
  (∀ j, ord j ∈ (w .queries : V2.Sound.Sample).val) ∧
    (∀ y ∈ (w .queries : V2.Sound.Sample).val, ∃ j, ord j = y)

/-- Verifier conditions on the offered leaves, and registration of the
ordered tests for the prefix reader. The reader is fixed before the draw. -/
def online (aux : Aux) (u : User) (q : ℕ) (z : Exchange.Trace) (a : Offer) :=
  ∃ (positions : List (Fin q)) (rec : Run.Recorded z E positions)
    (ok : ∀ i, (Online.readCoins E D v2Packing_comp z rec i).isSome)
    (leaves : Leaves Exchange.Bytes) (other : IOP.Air F G),
    parseProof z (Run.script rec) a.proof a.claims a.counters (publicBytes a.pay a.env) ≠ none ∧
    let att := Online.attempt E D v2Packing_comp z rec ok leaves
    let c := scaledClaim D L z att
    let A := equations a.pay.toStatement other
    (∃ perm c₁ c₂ wv, Run.Nodes D z att a.proof perm c₁ c₂ wv) ∧
    inOrder att.w a.order ∧
    OrderedAccept D A M₀ (scaledFill L c.messages leaves) att.w a.order ∧
    ∀ {l : Log Exchange.Bytes X} (v : Lift E u q z l),
      let sub := Strict.submission D c v a.pay.toStatement
      ∃ bits links, V2.Refine.Fwd8.Pin3.OrderedTables D A M₀ (scaledCompleted D L sub) att.w
        (Exchange.combine D (reader aux) (Strict.calls D c v)) bits links a.order

private theorem convert {q : ℕ} (geo : Geometry M F G)
    (ly : ScaledLayout M F G Bytes) (z : Exchange.Trace) (att : Attempt geo q)
    (op : Strict.opened geo ly.pathsLayout z (Sequential.claim geo ly.pathsLayout z att)) :
    Strict.opened geo ly.pathsLayout z (scaledClaim geo ly z att) := op

private theorem finish {l : Log Exchange.Bytes X} {bad : Fault Bytes X}
    (A : IOP.Air F G) (w : Coins D M₀) (T : Messages M F G) (roots : Roots Bytes X)
    (leaves : Leaves Bytes) (ord : Fin 21 → Line₁) (p : Strategy S)
    (ordOK : inOrder w ord)
    (clean : Clean bad l) (paths : RO.Paths D M₀ w v2ScaledLayout.pathsLayout roots leaves l)
    (acc : OrderedAccept D A M₀ (scaledFill L T leaves) w ord)
    (tables : ∃ bits links, V2.Refine.Fwd8.Pin3.OrderedTables D A M₀
      (scaledFill L T (RO.complete v2ScaledLayout.pathsLayout roots)) w p bits links ord)
    (outside : ∀ i, w ∉ rowEvent S (register D M₀ v2Codes
      (Exchange.constant D (scaledFill L T (RO.complete v2ScaledLayout.pathsLayout roots))) p) i) :
    ∃ vv, Solution D A M₀ (scaledFill L T (RO.complete v2ScaledLayout.pathsLayout roots)) w vv := by
  have full := orderedScaledReplace D A M₀ w L T roots leaves ord ordOK.1 clean paths acc
  obtain ⟨bits,links,registered⟩ := tables
  exact V2.Refine.Fwd8.Pin3.ordered_sound D A M₀ _ w (bits := bits) (layout := links)
    ordOK.2 v2Codes (Exchange.constant D _) (Exchange.playback D _ w).symm registered full outside

set_option maxHeartbeats 800000 in
theorem decodeOnline {aux : Aux} {u : User} {q : ℕ} {z : Exchange.Trace}
    {l : Log Exchange.Bytes X} (v : Lift E u q z l)
    (ok : Clean (fault S sampler (registry aux)) l)
    (a : Offer) (accept : online aux u q z a) : decoded v a := by
  obtain ⟨ps,rec,succ,leaves,other,parsed,⟨_,_,_,_,nodes⟩,ordOK,acc,tables⟩ := accept
  let att := Online.attempt E D v2Packing_comp z rec succ leaves
  let c := scaledClaim D L z att
  let sub := Strict.submission D c v a.pay.toStatement
  let A := equations a.pay.toStatement other
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp parsed
  have read := Run.read E D packing v2ScaledLayout.pathsLayout z att (Run.orderSpec E D v2Packing_comp)
    (Online.execution E D v2Packing_comp z rec succ leaves) a.proof a.claims _ a.counters d hd
  have hr : Read E D packing z c := (read_scaledClaim_iff D E L packing z att).mpr read.1
  have hop := Run.openings D v2ScaledLayout.pathsLayout z att v2ScaledLayout_paths nodes
  have paths := Strict.paths D packing v2ScaledLayout.pathsLayout a.pay c v hr (convert D L z att hop)
  have wire := Strict.wiring D packing c v a.pay.toStatement hr
  have dec := scaledDecodeWire D L sampler Exchange.Payload.decode aux l sub
    (Strict.calls D c v) wire
  have clean := RO.unmarked ok
  have restored := Exchange.reconstruct D sampler (reader aux) (Strict.calls D c v) l
    (scaledCompleted D L sub) att.w v2Codes clean dec
  have outside := RO.outside D M₀ sampler (registry aux) l att.w _ ok restored
  obtain ⟨vv,sol⟩ := finish A att.w c.messages sub.roots leaves a.order
    (Exchange.combine D (reader aux) (Strict.calls D c v)) ordOK clean paths acc
    (tables v) outside
  exact ⟨ps,rec,succ,leaves,parsed,paths,other,vv,sol⟩

#print axioms decodeOnline
end V2Model.B3.Hist
