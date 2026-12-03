import RplB2cPublished
import RplB2cSlots

/-! Fixed-before-oracle target lists: retain all eight attempt tapes. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeReplayX PTOP.ComposeReadback50P PTOP.ComposeFactor33P
open PTOP.ProtocolRecords PTOP.ComposeArithmetic22P PTOP.LateRowsPivot
open V1Close

def queryPositions (qs : List Nat) (t : Fin 3) : List Nat :=
  List.ofFn fun i : Fin 22 => if t = 0 then qs.getD i.val 0
    else if t = 1 then qs.getD i.val 0 else qs.getD i.val 0 / 4

theorem pub_positions {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (qs : List Nat)
    (tr : TreeReader) (D : Full F E 10 64 22) (t : Fin 3) :
    positions (pubOf50 g rep ext qs tr D) t = queryPositions qs t := by
  change (openingsOf50 rep ext qs tr D).map _ = _
  rw [openingsOf50, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  unfold opening
  split_ifs <;> rfl

def attemptTargets (qs : List Nat) (tr : TreeReader) (t : Fin 3) : List State :=
  siblingTargets (queryPositions qs t) (labels tr t) treeHeightX

def allTreeTargets (qs : Fin PTOP.CallLawPivot.K → List Nat)
    (readers : Fin PTOP.CallLawPivot.K → TreeReader) (t : Fin 3) : List State :=
  (List.finRange PTOP.CallLawPivot.K).flatMap fun i => attemptTargets (qs i) (readers i) t

def allCallTargets (qs : Fin PTOP.CallLawPivot.K → List Nat)
    (readers : Fin PTOP.CallLawPivot.K → TreeReader) : List State :=
  (List.finRange 3).flatMap fun t => allTreeTargets qs readers t

theorem flatMap_length_const {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
    omega

theorem attemptTargets_length (qs : List Nat) (tr : TreeReader) (t : Fin 3) :
    (attemptTargets qs tr t).length = 396 := by
  rw [attemptTargets, siblingTargets_length]
  simp only [queryPositions, List.length_ofFn, treeHeightX]

theorem allTreeTargets_length (qs : Fin PTOP.CallLawPivot.K → List Nat)
    (readers : Fin PTOP.CallLawPivot.K → TreeReader) (t : Fin 3) :
    (allTreeTargets qs readers t).length = 3168 := by
  rw [allTreeTargets, flatMap_length_const _ _ 396 (fun i _ => attemptTargets_length _ _ _)]
  simp only [List.length_finRange, PTOP.CallLawPivot.K]

theorem allCallTargets_length (qs : Fin PTOP.CallLawPivot.K → List Nat)
    (readers : Fin PTOP.CallLawPivot.K → TreeReader) : (allCallTargets qs readers).length = 9504 := by
  rw [allCallTargets, flatMap_length_const _ _ 3168 (fun t _ => allTreeTargets_length _ _ _)]
  simp only [List.length_finRange]

theorem attemptTargets_subset (qs : Fin PTOP.CallLawPivot.K → List Nat)
    (readers : Fin PTOP.CallLawPivot.K → TreeReader) (i : Fin PTOP.CallLawPivot.K) (t : Fin 3) :
    ∀ d ∈ attemptTargets (qs i) (readers i) t, d ∈ allCallTargets qs readers := by
  intro d hd
  exact List.mem_flatMap.mpr ⟨t,List.mem_finRange t,
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hd⟩⟩

#print axioms pub_positions
#print axioms flatMap_length_const
#print axioms attemptTargets_length
#print axioms allTreeTargets_length
#print axioms allCallTargets_length
#print axioms attemptTargets_subset
end ManySpend.Rpl.B2c
