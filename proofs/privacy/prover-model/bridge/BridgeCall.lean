import BridgePreludeOperands
import BridgeRoots

set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Round84
attribute [local instance] Classical.propDecidable

/-- Retains the whole finite per-attempt tape as DATA, including unused suffix.
This is not a consumed-byte or entropy-provider claim. -/
def coinBytes (coins : Coins) : Bytes := bytes coins.1 ++
  (List.finRange 16).flatMap (fun i => bytes (coins.2 i).1 ++ bytes (coins.2 i).2)

/-- Inverse of the model's absolute-reference relocation. -/
def restore (n : Nat) : SEvent → SEvent
  | .buildNode id t l i le re a b v p c o => .buildNode id t l i (le-n) (re-n) a b v p c o
  | .treeBuilt id t h j r => .treeBuilt id t h (j-n) r
  | e => e

theorem restore_relocate (n : Nat) (e : SEvent) : restore n (relocate n e) = e := by
  cases e <;> simp [restore,relocate]

/-- ExtraFrame reads have no SEvent constructor. They stay in the full Program
log below. The SRun projection retains only structured events, restoring their
absolute references; no tagged read is silently encoded as an OwnFrame. -/
def projected (n : Nat) (j : Joined) : SRun :=
  ⟨coinBytes j.coins,j.events.filterMap (fun e => match e with
    | .read _ => none | .structured s => some (restore n s)),none⟩

def joinedReads (x : Public) (H : Hash) (j : Joined) : List (Bytes × State) :=
  j.events.flatMap (PreludeJoin.eventReads x H)

def afterReads (h : History) (rs : List (Bytes × State)) : (Bytes → Option State) :=
  rs.foldl (fun tab av addr => if addr = av.1 then some av.2 else tab addr) h.table

/-- Explicit pointwise mapping to the exact consumer return type. Reply remains
bottom because Joined is a prefix. Reservations/outcomes remain in Joined;
CallRecord has no store/outcome fields. No source-observer transport is claimed. -/
def toCall (x : Public) (h : History) (H : Hash) (n : Nat) (j : Joined) : JointCall SRun :=
  { reply := none, table := afterReads h (joinedReads x H j), log := joinedReads x H j,
    programmed := [], conflict := false, privateRun := projected n j }

/-- A finite snapshot Program of THIS run. Actual answers are asked in order.
The returned snapshot is fixed data; this is not a causal honest-prover code
quantified over every oracle by Round95.HonestRunsClassified. -/
def askReads (rs : List (Bytes × State)) (call : JointCall SRun) : Program Bytes State (JointCall SRun) :=
  match rs with
  | [] => .done call
  | av :: rest => .ask av.1 (fun _ => askReads rest call)

def snapshot (x : Public) (h : History) (H : Hash) (n : Nat) (j : Joined) :
    Program Bytes State (JointCall SRun) := askReads (joinedReads x H j) (toCall x h H n j)

theorem askReads_eval (H : Hash) (rs : List (Bytes × State)) (call : JointCall SRun)
    (sound : ∀ q ∈ rs, q.2 = H q.1) : eval H (askReads rs call) = (rs,call) := by
  induction rs with
  | nil => simp [askReads,eval]
  | cons q qs ih =>
    have value := sound q (by simp)
    have tail := ih (fun r hr => sound r (by simp [hr]))
    simp [askReads,eval,tail,← value]

theorem join_read_sound (x : Public) (H : Hash) (a : Nat) (coins : Coins) (p : Prelude.Result) :
    ∀ q ∈ joinedReads x H (join x H a coins p 18), q.2 = H q.1 := by
  intro q hq
  obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hq
  exact join_hash x H a coins p 18 e he q hq

theorem snapshot_eval (x : Public) (h : History) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) :
    eval H (snapshot x h H p.trace.length (join x H a coins p 18)) =
      (joinedReads x H (join x H a coins p 18),toCall x h H p.trace.length (join x H a coins p 18)) :=
  askReads_eval H _ _ (join_read_sound x H a coins p)

theorem read_projection (n : Nat) (fs : List ExtraFrame) :
    (fs.map EEvent.read).filterMap (fun e => match e with
      | .read _ => none | .structured s => some (restore n s)) = [] := by
  induction fs with
  | nil => simp only [List.map_nil,List.filterMap_nil]
  | cons f fs ih => simp only [List.map_cons,List.filterMap_cons,ih]

theorem structured_projection (n : Nat) (es : List SEvent) :
    (es.map (fun e => EEvent.structured (relocate n e))).filterMap (fun e => match e with
      | .read _ => none | .structured s => some (restore n s)) = es := by
  induction es with
  | nil => simp only [List.map_nil,List.filterMap_nil]
  | cons e es ih => simp only [List.map_cons,List.filterMap_cons,restore_relocate,ih]

theorem projection_events (x : Public) (H : Hash) (a : Nat) (coins : Coins)
    (p : Prelude.Result) :
    (projected p.trace.length (join x H a coins p 18)).events =
      match p.outcome with
      | .Rejected _ => []
      | .Accepted r => (PModel.run x H (input a r) 18).events := by
  simp only [projected,join,List.filterMap_append,read_projection,List.nil_append,List.length_map]
  cases hp : p.outcome with
  | Rejected why => simp only [List.filterMap_nil]
  | Accepted r => exact structured_projection p.trace.length _

/-- Exact restriction being delivered: frame census of this finite prefix,
with kind uniqueness. It omits ownership and universally quantified code;
it is NOT Round95.HonestRunsClassified or Round89.HonestReadsClassified. -/
def PrefixFrames (x : Public) (log : List (Bytes × State)) : Prop :=
  ∀ (i : Nat) (a : Bytes) (v : State), log[i]? = some (a,v) → ∃! k, Frame x k a

theorem prefix_frames (x : Public) (pub : SourcePublic x) (H : Hash) (a : Nat)
    (coins : Coins) (p : Prelude.Result) (operands : PreludeOperands x p) (widths : C1Widths p) :
    PrefixFrames x (joinedReads x H (join x H a coins p 18)) := by
  intro i addr v hit
  have mem := List.mem_of_getElem? hit
  obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk⟩ := joined_frames x pub H a coins p operands widths e he (addr,v) hq
  exact ⟨k,hk,fun j hj => signatures_separate j k addr (frame_signature hj) (frame_signature hk)⟩

theorem actual_prefix_frames (st : Statement) (pub : SourcePublic st.pub) (w : Witness)
    (coins : Coins) (H : Hash) (enc : Encoder) (available : Fin 16 → Bool) (store : Store)
    (a : Nat) (widths : C1Widths (prelude st w coins H enc available store)) :
    PrefixFrames st.pub (joinedReads st.pub H (runAttempt st w coins H enc available store a)) :=
  prefix_frames st.pub pub H a coins _ (prelude_operands st w coins H enc available store) widths

/-- Singleton chronological ownership is exactly the consumer clause. This
says nothing about two calls or the slice-7 retry/allocator attachment. -/
theorem singleton_instance (x : Public) (h : History) (H : Hash) (n : Nat) (j : Joined) :
    AspisRR.Round95.InstancePerCall [⟨x,h,toCall x h H n j,[]⟩] :=
  AspisRR.Round95.singleton_satisfier _

#print axioms restore_relocate
#print axioms askReads_eval
#print axioms join_read_sound
#print axioms snapshot_eval
#print axioms read_projection
#print axioms structured_projection
#print axioms projection_events
#print axioms prefix_frames
#print axioms actual_prefix_frames
#print axioms singleton_instance
end PVSim.ConsumerBridge
end
