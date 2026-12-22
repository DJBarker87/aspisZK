import Read14
import QueryBlock14
import Digest14_159
import Digest14_160
import Recorded12

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover12 V2.Prover14.Frames
open f5w24_format f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev realHash := pureDigest32 sha256Real
def stateAt (d : Block) : TranscriptF5 Unit := {state := d, hash := ()}

def q0 := queryWords d160 0#usize 8
def q1 := queryWords d162 0#usize 8
def q2 := queryWords d164 0#usize 5

def candidates (b : Block) : ℕ → ℕ → List ℕ
  | _,0 => []
  | i,k+1 => Payload.word (bytes b.val) (4*i) % 2^21 :: candidates b (i+1) k

theorem candidates_eq (b : Block) (i : Usize) (k : ℕ) (h : i.val+k ≤ 8) :
    (queryWords b i k).map UScalar.val = candidates b i.val k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have e := next_val i 8#usize (by change i.val < 8; omega)
    rw [queryWords,List.map_cons,queryWord_val _ _ (by omega),candidates]
    congr 1
    rw [← e]
    exact ih (Usize.wrapping_add i 1#usize) (by rw [e]; omega)

theorem query_data :
    q0.Nodup ∧ (q0 ++ q1).Nodup ∧ (q0 ++ q1 ++ q2).Nodup ∧
      q0 ++ q1 ++ q2 = recorded.queries.val := by
  have inj : Function.Injective (List.map (fun x : U32 => x.val)) :=
    List.map_injective_iff.mpr (fun x y => UScalar.val_eq_imp x y)
  refine ⟨List.Nodup.of_map UScalar.val ?_,List.Nodup.of_map UScalar.val ?_,
    List.Nodup.of_map UScalar.val ?_,inj ?_⟩ <;>
    simp only [q0,q1,q2,List.map_append,candidates_eq _ 0#usize 8 (by decide),
      candidates_eq _ 0#usize 5 (by decide)] <;> decide +kernel

attribute [local irreducible] V2.Prover12.recorded sha256Real

theorem run_queries (s : Slice U8) (h : bytes s.val = foldsPart4) :
    TranscriptF5.queries realHash (stateAt d158) 34#u8 s =
      Result.ok (.Ok recorded.queries,stateAt d165) := by
  have len : s.val.length = 2560 := by rw [← bytes_length,h,foldsPart4_len]
  have hab := transcript_absorb_refines realHash sha256Real (stateAt d158)
    (pureDigest32_spec _) 34#u8 s (by omega)
  simp only [stateAt,transcriptAbsorbKey,transcriptFrame,len,h] at hab
  rw [show (160+(34#u8).val).toUInt8 = 194 by rfl, hash159] at hab
  let a := Array.repeat 21#usize 0#u32
  let z := Array.repeat 33#usize 0#u8
  let b := Array.repeat 32#usize 0#u8
  have ok : QueriesGood a 0#usize := by simp [QueriesGood,seenQueries]
  obtain ⟨a1,z1,e1,ok1,s1⟩ := query_step realHash () sha256Real (pureDigest32_spec _)
    a 0#usize 0#usize z b d159 d160 d161 hash160 hash161 8#usize 8 (by decide) ok rfl
    (by decide) query_data.1
  change seenQueries a1 8#usize = q0 at s1
  obtain ⟨a2,z2,e2,ok2,s2⟩ := query_step realHash () sha256Real (pureDigest32_spec _)
    a1 8#usize 1#usize z1 d160 d161 d162 d163 hash162 hash163 16#usize 8 (by decide) ok1 rfl
    (by decide) (by rw [s1]; exact query_data.2.1)
  rw [s1] at s2
  obtain ⟨a3,z3,e3,ok3,s3⟩ := query_step realHash () sha256Real (pureDigest32_spec _)
    a2 16#usize 2#usize z2 d162 d163 d164 d165 hash164 hash165 21#usize 5 (by decide) ok2 rfl
    (by decide) (by rw [s2]; exact query_data.2.2.1)
  have same : a3 = recorded.queries := by
    apply Aeneas.Std.Array.ext
    rw [s2] at s3
    rw [seenQueries,List.take_of_length_le (by rw [a3.property])] at s3
    exact s3.trans query_data.2.2.2
  rw [same] at e3
  have go : TranscriptF5.queries_loop0 realHash () a 0#usize 0#usize z b d159 0#usize =
      Result.ok (recorded.queries,21#usize,d165) := by
    unfold TranscriptF5.queries_loop0
    rw [loop]
    dsimp only
    rw [e1]
    simp only [show decide ((8#usize).val = 21) = false from rfl,
      Bool.false_eq_true,↓reduceIte,bind_ok, show Usize.wrapping_add 0#usize 1#usize = 1#usize from usize_wrapping_add_eq _ _ _ rfl]
    rw [loop]
    dsimp only
    rw [e2]
    simp only [show decide ((16#usize).val = 21) = false from rfl,
      Bool.false_eq_true,↓reduceIte,bind_ok, show Usize.wrapping_add 1#usize 1#usize = 2#usize from usize_wrapping_add_eq _ _ _ rfl]
    rw [loop]
    dsimp only
    rw [e3]
    simp only [show decide ((21#usize).val = 21) = true from rfl,↓reduceIte,bind_ok]
  dsimp only [a,z,b] at go
  simp only [TranscriptF5.queries,stateAt,hab,go,bind_ok,Aeneas.Std.uncurry,QUERIES,↓reduceIte]

#print axioms query_data
#print axioms run_queries
end
end V2.Prover14.Opening
