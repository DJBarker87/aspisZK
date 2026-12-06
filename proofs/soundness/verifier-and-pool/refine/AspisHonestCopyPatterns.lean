import R0P.Copy

/-! Symbolic formulas for the fourteen small endpoint descriptors.
Only descriptor indices are reduced; trace values stay arbitrary. -/
set_option autoImplicit false
namespace AspisRefine.HonestCopyPatterns
open R0P
variable {K : Type} [Field K]

theorem pattern0 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 0) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => A (j.castAdd 13) b) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern0]

theorem pattern1 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 1) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern1]

theorem pattern2 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 2) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 6 then A ⟨2+j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern2]

theorem pattern3 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 3) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 6 then A ⟨j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern3]

theorem pattern4 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 4) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 2 then A ⟨j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern4]

theorem pattern5 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 5) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 2 then A ⟨6+j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern5]

theorem pattern6 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 6) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 0 b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern6]

theorem pattern7 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 7) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 10 b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern7]

theorem pattern8 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 8) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 1 b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern8]

theorem pattern9 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 9) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if j = 0 then A 2 b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern9]

theorem pattern10 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 10) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨8+j.val, by omega⟩ b + (if j.val = 7 then 1051521018 else 0) else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern10]

theorem pattern11 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 11) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨2+j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern11]

theorem pattern12 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 12) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨1+j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern12]

theorem pattern13 (A : Trace K) (b : Fin 1024) :
    copyPatternTuple (copyPatterns 13) (fun c => A (Fin.castLE (by omega) c) b) =
      (fun j => if h : j.val < 8 then A ⟨8+j.val, by omega⟩ b else 0) := by
  funext j
  fin_cases j <;> simp [copyPatternTuple, copyPatterns, copyPattern13]

#print axioms pattern0
#print axioms pattern1
#print axioms pattern2
#print axioms pattern3
#print axioms pattern4
#print axioms pattern5
#print axioms pattern6
#print axioms pattern7
#print axioms pattern8
#print axioms pattern9
#print axioms pattern10
#print axioms pattern11
#print axioms pattern12
#print axioms pattern13
end AspisRefine.HonestCopyPatterns
