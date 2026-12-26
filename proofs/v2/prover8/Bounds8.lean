import Draw8
import Expansion8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3
open scoped Classical V2.Sound.Concrete
noncomputable section

/-- Interpret the 32 bytes of a recorded digest in little-endian order. -/
def unpack (d : ℕ) : Bytes := (List.range 32).map fun i => (d >>> (8*i)).toUInt8
def wordOK (d : ℕ) (i : Fin 8) := (Payload.word (unpack d) (4*i.val) % 2^31 < p)
def fieldOK (d : ℕ) := (digest (unpack d) 0).val < radix - radix % p^5

def allWords (d : ℕ) := ∀ i, wordOK d i
def headWord (d : ℕ) := wordOK d 0

def Valid (test : ℕ → Prop) (xs : List ℕ) (n : ℕ) :=
  xs.length = n ∧ ∀ d ∈ xs, test d

theorem check {test : ℕ → Prop} (f : ℕ → Bool) (hf : ∀ d, f d = true ↔ test d)
    {xs : List ℕ} {n : ℕ} (len : xs.length = n) (ok : xs.all f = true) : Valid test xs n :=
  ⟨len,fun d hd => (hf d).mp (List.all_eq_true.mp ok d hd)⟩

theorem append {test : ℕ → Prop} {xs ys : List ℕ} {n m : ℕ}
    (a : Valid test xs n) (b : Valid test ys m) : Valid test (xs ++ ys) (n+m) := by
  refine ⟨by rw [List.length_append,a.1,b.1],?_⟩
  intro d hd
  exact (List.mem_append.mp hd).elim (a.2 d) (b.2 d)

def testMask (d : ℕ) : Bool := decide (∀ i : Fin 8, Payload.word (unpack d) (4*i.val) % 2^31 < p)
def testNoise (d : ℕ) : Bool := decide (Payload.word (unpack d) 0 % 2^31 < p)
def testColumn (d : ℕ) : Bool := decide ((digest (unpack d) 0).val < radix - radix % p^5)

theorem mask_check {xs : List ℕ} {n : ℕ} (len : xs.length = n)
    (ok : xs.all testMask = true) : Valid allWords xs n :=
  check testMask (fun _ => by unfold testMask; rw [decide_eq_true_eq]; rfl) len ok
theorem noise_check {xs : List ℕ} {n : ℕ} (len : xs.length = n)
    (ok : xs.all testNoise = true) : Valid headWord xs n :=
  check testNoise (fun _ => by unfold testNoise; rw [decide_eq_true_eq]; rfl) len ok
theorem column_check {xs : List ℕ} {n : ℕ} (len : xs.length = n)
    (ok : xs.all testColumn = true) : Valid fieldOK xs n :=
  check testColumn (fun _ => by unfold testColumn; rw [decide_eq_true_eq]; rfl) len ok

def Matches (xs : List ℕ) (k : ℕ) (b : Block) :=
  ∃ d, xs[k]? = some d ∧ bytes b.val = unpack d

theorem match_test {xs : List ℕ} {n k : ℕ} {test : ℕ → Prop} (v : Valid test xs n)
    {b : Block} (h : Matches xs k b) : ∃ d, bytes b.val = unpack d ∧ test d := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨d,he,v.2 _ (List.mem_of_getElem? hd)⟩

#print axioms check
#print axioms append
#print axioms match_test
end
end V2.Prover8
