import Queries10
import Certificate9

namespace V2.Prover10.Frames
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Prover9 V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover8.Witness
open V2.ZK3.Honest.Trial V2.ZK3.StrictRank
open aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
attribute [local irreducible] fm atLine cert certSumcheckTrace

abbrev Series := ℕ → G

def encodeG (x : G) : Bytes :=
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).1 i).val)).flatten ++
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).2 i).val)).flatten

def msg (k : ℕ) (f u : Series) : Bytes :=
  let n := 32 / 2^k
  encodeG (∑ m ∈ Finset.range n, f (2*m) * u (2*m)) ++
    encodeG (∑ m ∈ Finset.range n, (f (2*m+1) - f (2*m)) * (u (2*m+1) - u (2*m)))

def fold (r : F) (f : Series) : Series :=
  fun m => f (2*m) + (f (2*m+1) - f (2*m)) * algebraMap F G r

def absorb (s : Block) (j : ℕ) (m : Bytes) :=
  octets (value s) ++ [0, (160+j).toUInt8] ++ le32 80 ++ m

def child (d : Block) (b : UInt8) := octets (value d) ++ [b]

structure Record where
  state : ℕ → Block
  digest : ℕ → Block
  coin : ℕ → Block
  claims : Bytes

def part : ℕ → Bytes
  | 0 => certPart0
  | 1 => certPart1
  | 2 => certPart2
  | 3 => certPart3
  | 4 => certPart4
  | _ => certPart5

variable (a : Record)

def key (j : ℕ) := absorb (a.state j) (49+j) (if j = 0 then a.claims else part (j-1))

def Reads (O : Oracle) := ∀ j < 6, O (key a j) = a.digest j ∧
  O (child (a.digest j) 1) = a.coin j ∧ O (child (a.digest j) 2) = a.state (j+1)

def Needs (k : Bytes) := ∃ j < 6, k = key a j ∨
  k = child (a.digest j) 1 ∨ k = child (a.digest j) 2

theorem reads_iff {O P : Oracle} (h : Reads a O) : Reads a P ↔ Agrees (Needs a) O P := by
  constructor
  · rintro r _ ⟨j,hj,rfl|rfl|rfl⟩
    · exact (h j hj).1.trans (r j hj).1.symm
    · exact (h j hj).2.1.trans (r j hj).2.1.symm
    · exact (h j hj).2.2.trans (r j hj).2.2.symm
  · intro eq j hj
    rw [← eq _ ⟨j,hj,.inl rfl⟩,← eq _ ⟨j,hj,.inr (.inl rfl)⟩,← eq _ ⟨j,hj,.inr (.inr rfl)⟩]
    exact h j hj

def draw (j : ℕ) : F := RO.reduce sampleBasis (value (a.coin j))
def folded (f : Series) : ℕ → Series
  | 0 => f
  | k+1 => fold (draw a (k+1)) (folded f k)

def chunk (f u : Series) (k : ℕ) := msg k (folded a f k) (folded a u k)
def Checks (f u : Series) := ∀ k < 6, chunk a f u k = part k

def written : ℕ → Bytes
  | 0 => []
  | k+1 => written k ++ part k

theorem size (k : ℕ) : (part k).length = 80 := by
  unfold part
  split
  · exact certPart0_len
  · exact certPart1_len
  · exact certPart2_len
  · exact certPart3_len
  · exact certPart4_len
  · exact certPart5_len

theorem msg_len (k : ℕ) (f u : Series) : (msg k f u).length = 80 := by
  have enc (x : G) : (encodeG x).length = 40 := by
    have l (w : Fin 5 → ℕ) : (List.ofFn (fun i => le32 (w i))).flatten.length = 20 := by
      simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.length_append,
        List.length_nil,show ∀ m, (le32 m).length = 4 from fun _ => rfl]
    rw [encodeG,List.length_append,l,l]
  rw [msg,List.length_append,enc,enc]

attribute [local irreducible] written folded
theorem step (O : Oracle) (f u : Series) (s : Block) (k : ℕ) (h : k+1 ≤ 6) :
    certSumcheckTrace O f u s (k+1) h =
      let z := certSumcheckTrace O f u s k (by omega)
      let m := msg k z.2.2.1 z.2.2.2
      let d := O (absorb z.1 (50+k) m)
      let r := RO.reduce sampleBasis (value (O (child d 1)))
      (O (child d 2), z.2.1 ++ m, fold r z.2.2.1, fold r z.2.2.2) := by
  rw [certSumcheckTrace_succ]
  generalize certSumcheckTrace O f u s k _ = z
  rcases z with ⟨st,bs,f1,u1⟩
  unfold msg encodeG fold absorb child
  rfl

#print axioms reads_iff
#print axioms msg_len
#print axioms step
end
end V2.Prover10.Frames
