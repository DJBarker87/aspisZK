import model4.Transcript

noncomputable section
namespace V2Model.Withdrawal
open V2 V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.Geom V2.Sound.GeomDec V2.Cost2 V2.Campaign
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Redirect V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

def order (i : Fin 21) : Line₁ :=
  Exchange.line.symm ⟨positions.getD i.val 0 % (2^21),Nat.mod_lt _ (by decide)⟩

def counters : Stops := ⟨fun _ => 0,2⟩

def offer : Offer := ⟨pay,envelope,proofBytes,claimsBytes.data,order,counters⟩

def askAll (z : Exchange.Trace) : Client Unit V2.ZK3.Campaign.Seeded.Online.Wire.Result 1 z.length :=
  match z with
  | [] => once
  | q::qs => .ask q.1 fun _ => askAll qs

def observer : Client Unit V2.ZK3.Campaign.Seeded.Online.Wire.Result 1 1287 :=
  frozenLog.size ▸ askAll frozenLog.data

def plan : Live.Plan Unit V2.ZK3.Campaign.Seeded.Online.Wire.Result 1 1287 1 := ⟨family,observer,fun _ _ => offer⟩
-- The client asks in chronological order. The recorder prepends each reply.
def view : View Unit := (frozenLog.data.reverse,[()])

def schedule : Schedule 1 1 where
  idx := id
  salt _ i := opening wTraceLog ⟨10+i.val,by omega⟩

def testKeys : Keys 1 := fun _ => keyPart (opening wTraceLog)

theorem fixedLink : opening wTraceLog = input schedule testKeys 0 := by
  funext i
  unfold Redirect2.input
  split
  · rfl
  · change _ = opening wTraceLog ⟨10+(i.val-10),by omega⟩
    congr 1
    exact Fin.ext (by dsimp; omega)

theorem noConstantLink {h m : ℕ} (s : Schedule h m) (y : Input20) :
    ¬ ∀ x, ∃ j, y = input s x j := by
  intro all
  obtain ⟨j,hj⟩ := all (fun _ _ => 0)
  obtain ⟨k,hk⟩ := all (fun _ _ => 1)
  have eq := congrArg keyPart (hj.symm.trans hk)
  rw [keyPart_input,keyPart_input] at eq
  exact zero_ne_one (α:=M) (congrFun eq 0)

attribute [local irreducible] frozenLog proofBytes honest wTraceLog

theorem structural :
    format offer.proof ∧ offer.claims.length = 80 ∧ view.1.length = 1287 ∧
    Payment.validate offer.pay = some stmt ∧ NonEmptySentinel offer.pay.change ∧
    (offer.pay.transfer = true → NonEmptySentinel offer.pay.recipient) :=
  ⟨fullFormat,claimsBytes.size,List.length_reverse.trans frozenLog.size,(Payment.validated pay stmt).mpr ⟨publicValid,rfl⟩,
   by change (1769567162 : M) ≠ 0; decide,
   fun h => absurd h (by decide)⟩

/-- The remaining ordered verifier obligations for this exact submission. -/
def replay : Prop :=
  ∃ (l : List (Fin 1287)) (log : Run.Recorded view.1 v2EquivF_comp l)
    (success : ∀ i, (Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp view.1 log i).isSome)
    (lv : Leaves Bytes),
    V2.Refine.Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry v2EquivF_comp v2Packing_comp
      v2ScaledLayout view.1 log success lv pay envelope proofBytes claimsBytes.data counters order

theorem acceptance : V2.Campaign.Pin3.accepts 1287 view.1 offer ↔ replay :=
  ⟨fun h => h.1.2,fun h =>
    ⟨⟨structural.2.2.2.1,h⟩,structural.2.2.2.2⟩⟩

#print axioms fixedLink
#print axioms noConstantLink
#print axioms structural
#print axioms acceptance
end V2Model.Withdrawal
