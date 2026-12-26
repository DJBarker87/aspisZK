import Client15
import AspisV2Client.Funs

noncomputable section
namespace V2.ClientProof.Store
open Aeneas Aeneas.Std Coupling Coupling.R3 Coupling.Fourteen Coupling.Fifteen.Client
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable (H : MultiRho3.Hash)

-- A clean log starts empty. Each append records the old length and a fresh pair.
inductive Valid : Disk → Prop where
  | empty : Valid []
  | push {d} (k : Key) : Valid d → ¬ has d k → Valid (d ++ [record80 H d.length k])

theorem invariant (d : Disk) (h : Valid H d) :
    d.flatten.length = d.length * 80 ∧ (scan d).Nodup ∧
    ∀ i r, d[i]? = some r → ∃ k, r = record80 H i k := by
  induction h with
  | empty => simp [scan]
  | @push d k _ fresh ih =>
    refine ⟨?_,?_,?_⟩
    · simp [List.flatten_append,(sizes H d.length k).2.2,ih.1,Nat.add_mul]
    · rw [Fourteen.append,List.nodup_cons]
      exact ⟨fresh,ih.2.1⟩
    intro i r hr
    by_cases lt : i < d.length
    · rw [List.getElem?_append_left lt] at hr
      exact ih.2.2 i r hr
    rw [List.getElem?_append_right (by omega)] at hr
    cases e : i - d.length with
    | zero =>
      rw [e] at hr
      have eq : i = d.length := by omega
      subst i
      exact ⟨k,(Option.some.inj hr).symm⟩
    | succ j => simp [e] at hr

-- Reconstruct the two components of the set key from a scanned record.
def lookup (d : Disk) (k : Key) : Bool :=
  d.any fun r => r.take 32 == octets k.1 && (r.drop 32).take 32 == octets k.2

theorem member (d : Disk) (k : Key) : lookup d k = true ↔ has d k := by
  simp only [lookup,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,has,scan,
    List.mem_reverse,List.mem_map,Fourteen.pair]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  have len : (octets k.1).length = 32 := by simp [octets]
  constructor
  · rintro ⟨a,b⟩
    have e := List.take_append_drop 32 (r.take 64)
    rw [List.take_take,List.drop_take] at e
    rw [← a,← b]
    exact e.symm
  · intro h
    have a := congrArg (List.take 32) h
    have b := congrArg (List.drop 32) h
    rw [List.take_take,show min 32 64 = 32 by decide,← len,List.take_left,len] at a
    rw [List.drop_take,← len,List.drop_left,len] at b
    exact ⟨a,b⟩

-- The exclusive, successful JS path, with exact natural-number offsets.
def operation (input : Disk × Key) : Result (Bool × Disk × List Bytes) :=
  let (d,k) := input
  if lookup d k then .ok (false,d,[]) else
  let offset := d.flatten.length
  let body := octets k.1 ++ octets k.2 ++ ProverRefine2.le64 (offset / 80)
  let frame := body ++ (octets (H body)).take 8
  .ok (true,d ++ [frame],[body])

theorem implements : reservation H Prod.mk (operation H) id (Valid H) := by
  refine ⟨.empty,?_⟩
  intro d hd k
  refine ⟨reserve H d k,?_,rfl,?_⟩
  · simp only [operation,member,(invariant H d hd).1,Nat.mul_div_cancel _ (by decide : 0 < 80),
      Fifteen.Client.reserve,record80,payload,Fourteen.pair]
    split <;> rfl
  · simp only [id,Fifteen.Client.reserve]
    split
    · exact hd
    · exact .push k hd (by assumption)

theorem execute_log (n : Nat) (x : Fin n → Step) (d : Disk) (ok : Valid H d) :
    execute (fun file k => operation H (file,k)) n x d = .ok (reserveRun H n x d) := by
  simpa only [id,Std.bind_pure] using Fifteen.Client.reserved H (implements H) n x d ok

-- No pure call whose argument ignores the disk can implement both outcomes.
theorem needs_state {A B : Type} (args : Key → A) (call : A → Result B)
    (decode : B → Bool × Disk × List Bytes) (valid : Disk → Prop) (k : Key) :
    ¬ reservation H (fun _ => args) call decode valid := by
  intro h
  obtain ⟨x,hx,ex,next⟩ := h.2 [] h.1 k
  rw [ex] at next
  have fresh : ¬has [] k := by simp [has,scan]
  simp only [Fifteen.Client.reserve,fresh,ite_false] at next ex
  obtain ⟨y,hy,ey,_⟩ := h.2 _ next k
  have same : x = y := Result.ok_injective (hx.symm.trans hy)
  have dup : has ([] ++ [record80 H ([] : Disk).length k]) k := by
    rw [has,Fourteen.append]
    exact List.mem_cons_self
  rw [← same,ex,Fifteen.Client.reserve,ite_eq_left dup] at ey
  simp at ey

#print axioms invariant
#print axioms member
#print axioms implements
#print axioms execute_log
#print axioms needs_state
end V2.ClientProof.Store

namespace V2.ClientProof.Store
open Aeneas Aeneas.Std Coupling Coupling.R3 Coupling.Fifteen.Client
open Sound.RO Sound.RO.Exchange ZK3 AspisV2Client.f5w24_prover.wallet_driver

theorem external_needs_state (H : MultiRho3.Hash)
    (args : R3.Key → Array U8 32#usize)
    (decode : core.result.Result (Option Selected) AspisV2Client.verifier.Error →
      Bool × Disk × List Bytes) (valid : Disk → Prop) :
    ¬ reservation H (fun _ => args) reserve_seed decode valid :=
  needs_state H args reserve_seed decode valid (0,0)

#print axioms external_needs_state
end V2.ClientProof.Store
