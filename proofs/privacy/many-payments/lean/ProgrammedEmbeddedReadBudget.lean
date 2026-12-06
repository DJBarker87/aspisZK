import ProgramFoldBudget
import NativeOperationalJoin
import ProviderCapacity

/-! Native programs in a programmed oracle keep the patch table fixed.
The native read envelope therefore applies to every hybrid's effective oracle. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]

theorem runFrom_embed_effective (H : Q → A) (T : Trace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A,
      ((embed T).runFrom H s).result = (T.run (effective s.patches H)).1 ∧
      entries ((embed T).runFrom H s).journal = (T.run (effective s.patches H)).2 ∧
      ((embed T).runFrom H s).final.patches = s.patches := by
  induction T with
  | done r => intro s; exact ⟨rfl,rfl,rfl⟩
  | read o q next ih =>
    intro s
    obtain ⟨h1,h2,h3⟩ := ih (effective s.patches H q) {s with reads := (q,o)::s.reads}
    cases hp : findPatch s.patches q <;>
      simp only [embed,PTrace.runFrom,Trace.run,entries_inl,entries_append,hp,
        entries_inr,entries_nil,List.nil_append,h1,h2,h3,and_self]
  | mark e next ih =>
    intro s
    obtain ⟨h1,h2,h3⟩ := ih s
    simp only [embed,PTrace.runFrom,Trace.run,entries_inl,h1,h2,h3,and_self]

end HonestCall.RevPublic

namespace ManySpend.FiniteTree
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx : Type}

theorem readCount_append (xs ys : List (Entry Public Request Publication Q A Ctx)) :
    readCount (xs ++ ys) = readCount xs + readCount ys := by
  induction xs with
  | nil => simp only [List.nil_append,readCount,Nat.zero_add]
  | cons e es ih => cases e <;> simp only [List.cons_append,readCount,ih,Nat.add_assoc]

theorem readCount_map_reads (origin : Origin) (rs : List (Q × A)) :
    readCount (rs.map (fun qa => (Entry.read origin qa.1 qa.2 : Entry Public Request Publication Q A Ctx))) =
      rs.length := by
  induction rs with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,readCount,List.length_cons,ih,Nat.add_comm]

end ManySpend.FiniteTree

namespace ManySpend.Capacity
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.FiniteTree
open ManySpend.OperationalJoin
variable {C D R Public Request Publication Ctx : Type}

/-- Fixed bound for the native receipt fold, even with arbitrary previously
installed patches and previously read addresses. No no-bad premise is needed. -/
theorem native_effective_read_envelope [DecidableEq Bytes]
    (input : CallInputs21 C D) (store : Store) (H : Bytes → State)
    (state : OracleState Bytes State) (origin : Origin)
    (f : List (Bytes × State) × CallResult21 → R) :
    readCount (entries ((embed (HonestCall.lift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) origin
      ((convert (PVSim.Causal.record (honestCallGuarded21 input store))).bind
        (fun z => .done (f z))))).runFrom H state).journal) ≤ providerReadCap := by
  rw [(runFrom_embed_effective H _ state).2.1,run_receipt,readCount_map_reads]
  exact native_read_envelope (effective state.patches H) input store

end ManySpend.Capacity
#print axioms HonestCall.RevPublic.runFrom_embed_effective
#print axioms ManySpend.FiniteTree.readCount_append
#print axioms ManySpend.FiniteTree.readCount_map_reads
#print axioms ManySpend.Capacity.native_effective_read_envelope
