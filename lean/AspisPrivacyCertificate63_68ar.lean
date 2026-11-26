import AspisPrivacyCertificate63_68aq
import AspisPrivacyCertificate63_68al

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem digits_fold68 (f : Nat → Nat) (n : Nat) :
    (List.range n).foldr (fun i t => f i + 256*t) 0 = digits68 f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.foldr_cons,List.foldr_map]
    exact congrArg (fun t => f 0 + 256*t) (ih (fun i => f (i+1)))

theorem rank_digits68 (b : State) :
    Semantic.rank b = digits68 (fun i => (b ⟨i%32,Nat.mod_lt _ (by decide)⟩).val) 32 :=
  digits_fold68 _ _

theorem rank_block68 (b : State) (j : Nat) (word_added : j < 8) :
    (Semantic.rank b / 2^(32*j)) % 256^4 =
      digits68 (fun i => (b ⟨(4*j+i)%32,Nat.mod_lt _ (by decide)⟩).val) 4 := by
  rw [rank_digits68]
  have power_added : (256:Nat)^(4*j) = 2^(32*j) := by
    calc
      (256:Nat)^(4*j) = (2^8)^(4*j) := rfl
      _ = 2^(32*j) := by rw [← pow_mul]; congr 1 <;> omega
  rw [← power_added]
  exact digits_block68 _ 32 (4*j) 4 (fun i => (b _).isLt) (by omega)

theorem wideIndex_block68 (n j : Nat) (range_added : n < 28427056) (word_added : j < 8) :
    (Semantic.rank (wideIndex68 n) / 2^(32*j)) % 256^4 =
      8*n+j+(if j = 7 then 2^24 else 0) := by
  rw [rank_block68 _ j word_added]
  simp only [digits68]
  interval_cases j <;> norm_num [wideIndex68] <;> omega

theorem wideIndex_query_word68 (n j : Nat) (range_added : n < 28427056) (word_added : j < 8) :
    (Semantic.rank (wideIndex68 n) / 2^(32*j)) % 2^18 = (8*n+j) % 2^18 := by
  have mask_added : (2:Nat)^18 ∣ 256^4 := by norm_num
  have block_added := wideIndex_block68 n j range_added word_added
  have reduced_added := congrArg (fun t => t % 2^18) block_added
  rw [Nat.mod_mod_of_dvd _ mask_added] at reduced_added
  rw [reduced_added]
  split_ifs <;> omega

#print axioms digits_fold68
#print axioms rank_digits68
#print axioms rank_block68
#print axioms wideIndex_block68
#print axioms wideIndex_query_word68
end PTOP.AspisPrivacyCertificate62
