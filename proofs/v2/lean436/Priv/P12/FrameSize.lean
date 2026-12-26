import Priv.P12.Assembly
import Priv.P12.Capacity

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def bytesIn (r n : ℕ) :=
  if r = 4 then 32 else if r = 31 then 40 else if r = 33 then 272 else n/4*4

variable (x : AllWords) (v : Fields) (e : Fin orderF ≃ F) (a : Online.Input)
  (i : Fin 8) (s : Sound.Sample)
local notation "log₀" => publicLog x v e a
local notation "paths" => release log₀ i s

theorem lengthContents (r n : ℕ) : (contents x v i r n).length = bytesIn r n := by
  have w (k) : (rowWords v r k).length = k*4 := lengthOf _ 4 (fun _ => rfl)
  simp only [contents,bytesIn,apply_ite List.length,List.length_append,octets,
    List.length_ofFn,List.length_replicate,w]

def segment (r off : ℕ) :=
  ((shape r).map fun q => 38 + q.1.length + bytesIn r q.2 - off).getD 0

attribute [local irreducible] replies root contents stops
theorem frameSize (j r off : ℕ) (h : ∀ u, operation u (j%245) = .absorb r) :
    (frame paths i j off).length = segment r off := by
  have seen : disclose i s (.inr (i,Fin.ofNat 245 j)) := rfl
  have op : ∀ u, operation u (Fin.ofNat 245 j).val = .absorb r := h
  simp only [frame,keyAt,release,if_pos seen,publicLog,absorb,op,segment]
  cases shape r with
  | none => simp
  | some q =>
    simp only [Option.map_some,Option.getD_some,List.length_drop,List.length_append,octets,
      List.length_ofFn,List.length_cons,List.length_nil,lengthContents]
    have h32 : (le32 q.2).length = 4 := rfl
    rw [h32]; omega

theorem combined (l : List ℕ) (f : ℕ → Bytes) (g : ℕ → ℕ)
    (h : ∀ j ∈ l, (f j).length = g j) : (l.flatMap f).length = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,h _ List.mem_cons_self,ih
      (fun j hj => h _ (List.mem_cons_of_mem _ hj)),List.map_cons,List.sum_cons]

theorem rows :
    (semantic paths i).length = 7992 ∧ (folding paths i).length = 4912 ∧
    (certificate paths i).length = 480 := by
  refine ⟨?_,?_,?_⟩
  · refine (combined _ _ (fun j => segment j 34) ?_).trans (by decide)
    intro j hj
    apply frameSize
    intro u
    have lt := List.mem_range.mp hj
    interval_cases j <;> rfl
  · let row := fun j : ℕ => if j = 133 then 30 else if j = 193 then 31
      else if j = 196 then 32 else if j = 200 then 33 else 34
    refine (combined _ _ (fun j => segment (row j) 38) ?_).trans (by decide)
    intro j hj
    apply frameSize
    intro u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl
  · refine (combined _ _ (fun j => segment (50+j) 38) ?_).trans (by decide)
    intro j hj
    apply frameSize
    intro u
    have lt := List.mem_range.mp hj
    interval_cases j <;> rfl

#print axioms lengthContents
#print axioms frameSize
#print axioms rows
end V2.ZK.Campaign.Seeded.Online.Wire
