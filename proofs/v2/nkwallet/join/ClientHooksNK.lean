import nkwallet.join.SessionsNK
import nkwallet.join.Hooks15NK
import nkwallet.join.CopyClassesNK
import Durable
import Rows

noncomputable section
namespace V2.ClientProof.Runtime.NK
open Aeneas Aeneas.Std Coupling.NK Coupling.NK.Fourteen.Worker Coupling.NK.Fifteen
open Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded
open ZK3.Honest ZK3.Campaign.Seeded.Online Wire.Joint MultiRho3
open V2Model.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def toNKPhase : Coupling.Fourteen.Worker.Phase → Phase
  | .c1 => .c1 | .c2 => .c2 | .folded => .folded

def fromNKPhase : Phase → Coupling.Fourteen.Worker.Phase
  | .c1 => .c1 | .c2 => .c2 | .folded => .folded

def toNKSweep {p : Coupling.Fourteen.Worker.Phase} (j : Coupling.Fourteen.Worker.Sweep p) :
    Sweep (toNKPhase p) :=
  match p, j with
  | .c1, j => ⟨j.sequential, j.part, j.same⟩
  | .c2, j => ⟨j.sequential, j.part, j.same⟩
  | .folded, j => ⟨j.sequential, j.part, j.same⟩

def fromNKSweep {p : Phase} (j : Sweep p) :
    Coupling.Fourteen.Worker.Sweep (fromNKPhase p) :=
  match p, j with
  | .c1, j => ⟨j.sequential, j.part, j.same⟩
  | .c2, j => ⟨j.sequential, j.part, j.same⟩
  | .folded, j => ⟨j.sequential, j.part, j.same⟩

def toNKSession : Coupling.Fourteen.Worker.Session → Session
  | .stop a => .stop a
  | .submit p j cont => .submit (toNKPhase p) (toNKSweep j) (fun buf => toNKSession (cont buf))

theorem serial_toNKSession (s : Coupling.Fourteen.Worker.Session) :
    serial (toNKSession s) = Coupling.Fourteen.Worker.serial s := by
  induction s with
  | stop a => rfl
  | submit p j cont ih =>
    cases p <;> exact ih j.sequential

def fromNKPlan (plan : Plan) : Coupling.Fourteen.Worker.Plan := fun p j =>
  match p, j with
  | .c1, j => let o := plan .c1 (toNKSweep j); ⟨o.previous, o.done, o.complete⟩
  | .c2, j => let o := plan .c2 (toNKSweep j); ⟨o.previous, o.done, o.complete⟩
  | .folded, j => let o := plan .folded (toNKSweep j); ⟨o.previous, o.done, o.complete⟩

def toNKInput (x : Coupling.InputPair) : Coupling.NK.InputPair := ⟨x.pub, x.trace⟩

variable {I : Type} (H : MultiRho3.Hash) (io : Store.DurableStorage)
  (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (args : I → ClientProof.NK.ArgsNK) (st : I → CPublic) (tr : I → CTrace)
  (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
  (plans : I → Digest → Client.Disk → PMF (Fin 8 → Plan))

def inputNK (j : I) : Coupling.NK.InputPair := ⟨statement (st j), trace (tr j)⟩

def scheduleAtNK (parallel : Bool) : Client.Jobs I := fun j s d i =>
  toNKSession (Dispatch.NK.stagesNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)) parallel)

def hooksNK : Client.Hooks I where
  buildInput j := Std.bind (ClientProof.NK.callNK (args j)) fun ret => .ok ((decode ret).map toNKInput)
  store := Store.browser H io (some mode)
  plans := plans
  attempt j s d i plan := .ok (Fourteen.Worker.run plan (scheduleAtNK H st tr alloc true j s d i))

def ColumnsNK (t : CTrace) := ∀ c, (clientColumn t c).val.length = 1024 ∧
  ∀ x ∈ (clientColumn t c).val, x.val < 2147483647

theorem cellsNK (t : CTrace) (h : ColumnsNK t) (c : Fin 27) (r : Fin 1024) :
    ∃ x, (clientColumn t c).val[r.val]? = some x ∧
      x.val < 2147483647 ∧ (x.val : M) = actual t c r := by
  have lt : r.val < (clientColumn t c).val.length := by rw [(h c).1]; exact r.isLt
  refine ⟨_, List.getElem?_eq_getElem lt, (h c).2 _ (List.getElem_mem lt), ?_⟩
  simp only [actual, words, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]

def physicalNK (t : I → CTrace) (j : I) : Coupling.R3.Witness.Rows :=
  fun c r => actual (t j) c r

local notation "A" => hooksNK H io mode args st tr alloc plans

theorem builtNK (pay : I → Wire.PublicPayment)
    (success : ∀ j, ClientProof.NK.callNK (args j) = .ok (.Ok (tr j, st j)))
    (enc : ∀ j, ∃ b, (st j).encode_public_bytes = .ok (.Ok b) ∧
      ProverRefine2.bytes b.val = List.ofFn (Wire.statement (pay j)).bytes.bytes)
    (cols : ∀ j, ColumnsNK (tr j)) :
    Client.built A pay (physicalNK tr) (inputNK st tr) := by
  intro j
  obtain ⟨b, hb, eb⟩ := enc j
  refine ⟨⟨some (inputNK st tr j), ?_, rfl⟩, ⟨b, ?_, eb⟩, ?_⟩
  · change Std.bind (ClientProof.NK.callNK (args j)) (fun ret => Result.ok ((decode ret).map toNKInput)) = _
    rw [success, bind_ok]; rfl
  · rw [inputNK, encode]; exact hb
  intro c
  refine ⟨(cols j c).1, ?_⟩
  intro r
  simp only [inputNK, column_eq, physicalNK]
  exact cellsNK _ (cols j) c r

theorem storedNK : Client.stored H A (Store.Valid H) := by
  have h := Store.implemented H io (some mode)
  exact ⟨h.1, fun file ok k => by
    obtain ⟨b, out, hr, hv⟩ := h.2 file ok k
    exact ⟨b, out, hr, hv⟩⟩

variable (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

theorem linkedNK
    (ready : ∀ j s d i, Dispatch.NK.preparedNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)))
    (serialEq : ∀ j s d i,
      Coupling.Fourteen.Worker.serial
        (Dispatch.NK.stagesNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)) false) =
      Coupling.NK.trial H (statement (st j)) (trace (tr j)) s lo hi i) :
    Client.linked H A (inputNK st tr) lo hi (scheduleAtNK H st tr alloc false) := by
  intro j s d i
  refine ⟨?_, ?_⟩
  · intro plan
    refine ⟨_, rfl, ?_⟩
    change Fourteen.Worker.run plan (scheduleAtNK H st tr alloc true j s d i) =
      Fourteen.Worker.run plan (scheduleAtNK H st tr alloc false j s d i)
    rw [session plan, session plan, scheduleAtNK, scheduleAtNK,
      serial_toNKSession, serial_toNKSession,
      ← Coupling.Fourteen.Worker.session (fromNKPlan plan)]
    exact Dispatch.NK.sequentialNK _ _ _ _ _ (fromNKPlan plan) (ready j s d i)
  · simp only [scheduleAtNK, serial_toNKSession]
    exact serialEq j s d i

#print axioms builtNK
#print axioms linkedNK
#print axioms storedNK
end V2.ClientProof.Runtime.NK
