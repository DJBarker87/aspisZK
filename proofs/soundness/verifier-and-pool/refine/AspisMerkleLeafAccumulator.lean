import AspisMerkleSortedModel
import AspisMerkleBuffers

/-! Forward live-prefix semantics of the existing duplicate-leaf program.
The equality is of oracle programs, including every repeated leaf query and
immediate rejection, rather than only of final successful values. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- One leaf appends a new index, keeps an equal duplicate, or rejects an
unequal duplicate. The source stores live in forward order. -/
def leafAccStep (i : Nat) (d : State) (live : Live) : Option Live :=
  match live.reverse with
  | [] => some [(i,d)]
  | (j,v)::_ => if i = j then
      if d = v then some live else none
    else some (live ++ [(i,d)])

/-- Same asks as hashLeaves, with a forward accumulator. -/
def hashLeavesForward (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    List Nat → Live → Program Bytes State (Option Live)
  | [], live => .done (some live)
  | pos::rest, live => .ask (leaf p kind pos) fun d =>
      match leafAccStep (index q kind pos) d live with
      | none => .done none
      | some next => hashLeavesForward p q kind rest next

/-- Exact program equality: preserves early rejection and oracle query order. -/
theorem hashLeaves_forward (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind : Nat) (positions : List Nat) (live : Live) :
    hashLeavesForward p q kind positions live =
      hashLeaves p q kind positions live.reverse := by
  induction positions generalizing live with
  | nil => simp [hashLeavesForward, hashLeaves]
  | cons pos rest ih =>
    simp only [hashLeavesForward, hashLeaves]
    congr 1
    funext d
    cases hr : live.reverse with
    | nil =>
      have hl : live = [] := by simpa using congrArg List.reverse hr
      subst live
      simpa [leafAccStep] using ih [(index q kind pos,d)]
    | cons last tail =>
      rcases last with ⟨j,v⟩
      simp only [leafAccStep, hr]
      by_cases hi : index q kind pos = j
      · by_cases hd : d = v
        · simpa only [hi, hd, ↓reduceIte, hr] using ih live
        · simp only [hi, hd, ↓reduceIte]
      · simpa only [hi, ↓reduceIte, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append, hr]
          using ih (live ++ [(index q kind pos,d)])

def stateOf (v : DigestBytes) : State := fun i =>
  byteOf (v.val[i.val]'(by have h := i.isLt; simpa using h))

/-- Forward prefixes represented by the source's two fixed-width buffers. -/
def livePrefix (idx : Array U32 22#usize)
    (vals : Array DigestBytes 22#usize) (n : Nat) : Live :=
  ((idx.val.take n).zip (vals.val.take n)).map
    (fun x => (x.1.val, stateOf x.2))

/-- The source's two writes extend exactly the model's forward accumulator. -/
theorem livePrefix_append (idx : Array U32 22#usize)
    (vals : Array DigestBytes 22#usize) (n : Nat) (i : U32) (v : DigestBytes)
    (bound : n < 22) :
    livePrefix (Array.from (idx.val.set n i) (by simp [idx.property]))
      (Array.from (vals.val.set n v) (by simp [vals.property])) (n+1) =
      livePrefix idx vals n ++ [(i.val, stateOf v)] := by
  unfold livePrefix
  simp only [Array.from_val]
  rw [write_appends_prefix idx.val n i (by simpa using bound),
    write_appends_prefix vals.val n v (by simpa using bound)]
  rw [List.zip_append]
  · simp
  · simp [idx.property, vals.property]

#print axioms hashLeaves_forward
#print axioms livePrefix_append
end AspisRefine.Merkle
end
