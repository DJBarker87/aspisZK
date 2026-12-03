import ProgrammedReadShape

/-! Calls alone contain no requester, own-prover or verifier reads.
This covers real and simulated phases, public-check failures and bottom. -/
set_option autoImplicit false
namespace ManySpend.ReadShape
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type}

theorem plift_reads (P : Origin → Q → Prop) (o : Origin) (p : Program Q A R)
    (ho : ∀ q, P o q) : ReadsOnly P (plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => trivial
  | ask q next ih => exact ⟨ho q,ih⟩

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem checked_not_caller (world : World) (d : Draw Secrets Q A Seed) (i : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    ReadsOnly (fun o _ => callerOrigin o = false) (pcheckedCall RP world d i c r st ss) := by
  cases world with
  | real =>
    unfold pcheckedCall checkedCall
    dsimp only
    split
    · simp only [embed,embed_bind,phaseCall]
      apply bind_reads
      · apply bind_reads
        · exact plift_reads _ _ _ (fun _ => rfl)
        · intro z; exact plift_reads _ _ _ (fun _ => rfl)
      · intro z; trivial
    · trivial
  | simulated =>
    unfold pcheckedCall
    dsimp only
    split
    · apply bind_reads
      · unfold simPhaseCall
        apply bind_reads
        · exact plift_reads _ _ _ (fun _ => rfl)
        · intro z
          apply bind_reads
          · exact plift_reads _ _ _ (fun _ => rfl)
          · intro w; trivial
      · intro z; trivial
    · trivial

theorem repeated_not_caller (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed) (r : Request)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    ReadsOnly (fun origin _ => callerOrigin origin = false)
      (pscheduled RP E mode d (.call r true (fun _ => .call r true (fun _ => .stop false)))
        c st ss i j o) := by
  dsimp only [pscheduled]
  apply bind_reads
  · exact checked_not_caller RP _ _ _ _ _ _ _
  · intro z
    apply bind_reads
    · exact checked_not_caller RP _ _ _ _ _ _ _
    · intro z; trivial

variable [DecidableEq Q]
/-- The refined PrivateReuse charge of the actual repeated request is zero
on EVERY schedule, in particular cutoffs 0,1,2. -/
theorem repeated_private_zero (points : Request → Q → Prop)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (r : Request) (c : Ctx) (law : Law (Draw Secrets Q A Seed)) (k : Nat) :
    law.mass (fun d => HonestCall.RevPublic.PrivateReuse points RP.exposed k
      (entries (pscheduledExecution RP E mode c
        (.call r true (fun _ => .call r true (fun _ => .stop false))) d).journal)) = 0 := by
  have absent : ∀ d, ¬ HonestCall.RevPublic.PrivateReuse points RP.exposed k
      (entries (pscheduledExecution RP E mode c
        (.call r true (fun _ => .call r true (fun _ => .stop false))) d).journal) := by
    intro d h
    obtain ⟨p,t,origin,other,q,a,b,hp,hi,ht,hc,_⟩ := h
    have shapes := repeated_not_caller RP E mode d r c RP.base.initial RP.base.simInitial 0 0 0
    have no := run_reads _ _ shapes d.oracle OracleState.empty other q b (List.mem_of_getElem? ht)
    simp [hc] at no
  classical
  have zeroSum : ∀ l : List (Draw Secrets Q A Seed × ℚ),
      (l.map (fun _ => (0 : ℚ))).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons z zs ih => simpa only [List.map_cons,List.sum_cons,zero_add] using ih
  simpa only [Law.mass,absent,if_false] using zeroSum law.weights

end ManySpend.ReadShape
#print axioms ManySpend.ReadShape.plift_reads
#print axioms ManySpend.ReadShape.checked_not_caller
#print axioms ManySpend.ReadShape.repeated_not_caller
#print axioms ManySpend.ReadShape.repeated_private_zero
