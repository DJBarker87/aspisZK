import Sessions
import Durable
import Rows
noncomputable section
namespace V2.ClientProof.Runtime
open Aeneas Aeneas.Std Coupling Coupling.Fourteen.Worker Coupling.Fifteen
open Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded
open ZK3.Honest ZK3.Campaign.Seeded.Online Wire.Joint MultiRho3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {I : Type} (H : MultiRho3.Hash) (io : Store.DurableStorage)
  (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (args : I → Args) (st : I → CPublic) (tr : I → CTrace)
  (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
  (plans : I → Digest → Client.Disk → PMF (Fin 8 → Plan))

def input (j : I) : InputPair := ⟨statement (st j),trace (tr j)⟩
def scheduleAt (parallel : Bool) : Client.Jobs I := fun j s d i =>
  Dispatch.stages H (alloc j s d i) (st j) (tr j) (block (attemptSeed H s i)) parallel

def hooks : Client.Hooks I where
  buildInput j := Std.bind (call (args j)) fun ret => .ok (decode ret)
  store := Store.browser H io (some mode)
  plans := plans
  attempt j s d i plan := .ok (Fourteen.Worker.run plan (scheduleAt H st tr alloc true j s d i))

def Columns (t : CTrace) := ∀ c, (clientColumn t c).val.length = 1024 ∧
  ∀ x ∈ (clientColumn t c).val, x.val < 2147483647

theorem cells (t : CTrace) (h : Columns t) (c : Fin 27) (r : Fin 1024) :
    ∃ x, (clientColumn t c).val[r.val]? = some x ∧
      x.val < 2147483647 ∧ (x.val : M) = actual t c r := by
  have lt : r.val < (clientColumn t c).val.length := by rw [(h c).1]; exact r.isLt
  refine ⟨_,List.getElem?_eq_getElem lt,(h c).2 _ (List.getElem_mem lt),?_⟩
  simp only [actual,words,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]

variable (D : Geometry M F G) (pay : I → Wire.PublicPayment)
  (valid : ∀ j, IOP.Valid (Payment.Pin3.relation (Wire.statement (pay j)).statement D)
    (R3.Witness.logical (actual (tr j))))

def witness (j : I) : ValidTrace (Payment.Pin3.relation (Wire.statement (pay j)).statement D) :=
  ⟨_,valid j⟩

local notation "A" => hooks H io mode args st tr alloc plans

theorem built (success : ∀ j, call (args j) = .ok (.Ok (tr j,st j)))
    (enc : ∀ j, ∃ b, (st j).encode_public_bytes = .ok (.Ok b) ∧
      ProverRefine2.bytes b.val = List.ofFn (Wire.statement (pay j)).bytes.bytes)
    (cols : ∀ j, Columns (tr j)) :
    Client.built A pay (physical pay D (witness tr D pay valid)) (input st tr) := by
  intro j
  obtain ⟨b,hb,eb⟩ := enc j
  refine ⟨⟨some (input st tr j),?_,rfl⟩,⟨b,?_,eb⟩,?_⟩
  · change Std.bind (call (args j)) (fun ret => Result.ok (decode ret)) = _
    rw [success,bind_ok]; rfl
  · rw [input,encode]; exact hb
  intro c
  refine ⟨(cols j c).1,?_⟩
  intro r
  simp only [input,column_eq,physical,witness,R3.Witness.logical,Equiv.apply_symm_apply]
  exact cells _ (cols j) c r

theorem stored : Client.stored H A (Store.Valid H) :=
  Store.implemented H io (some mode)

variable (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

theorem linked
    (ready : ∀ j s d i, Dispatch.prepared H (alloc j s d i) (st j) (tr j) (block (attemptSeed H s i)))
    (serialEq : ∀ j s d i, Fourteen.Worker.serial (scheduleAt H st tr alloc false j s d i) =
      trial H (statement (st j)) (trace (tr j)) s lo hi i) :
    Client.linked H A (input st tr) lo hi (scheduleAt H st tr alloc false) := by
  intro j s d i
  refine ⟨?_,serialEq j s d i⟩
  intro plan
  refine ⟨_,rfl,?_⟩
  change Fourteen.Worker.run plan (scheduleAt H st tr alloc true j s d i) =
    Fourteen.Worker.run plan (scheduleAt H st tr alloc false j s d i)
  rw [session plan (scheduleAt H st tr alloc false j s d i)]
  exact Dispatch.sequential _ _ _ _ _ _ (ready j s d i)

#print axioms built
#print axioms linked
#print axioms stored
end V2.ClientProof.Runtime
