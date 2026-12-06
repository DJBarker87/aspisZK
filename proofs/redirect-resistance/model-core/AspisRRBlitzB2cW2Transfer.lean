import AspisRRBlitzB2cW2Tree

set_option autoImplicit false
namespace AspisRR.BlitzB2cW2.Opening
variable {A D : Type}

/-- A finite path is stable under an oracle change agreeing on its actual reads.
This is proved by execution, not by assuming the two full oracles agree. -/
theorem digest_reads_congr {n : Nat} (node : D → D → A) (K H : A → D)
    (p : Opening A D n) (agree : ∀ a ∈ p.reads node K, H a = K a) :
    p.digest node H = p.digest node K ∧ p.reads node H = p.reads node K := by
  induction p with
  | leaf a => exact ⟨agree a List.mem_cons_self, rfl⟩
  | left child sibling ih =>
    obtain ⟨value, trace⟩ := ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))
    exact ⟨by simp only [digest, value, agree _ List.mem_cons_self],
      by simp only [reads, value, trace]⟩
  | right sibling child ih =>
    obtain ⟨value, trace⟩ := ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))
    exact ⟨by simp only [digest, value, agree _ List.mem_cons_self],
      by simp only [reads, value, trace]⟩

/-- The programmed root ANSWER can differ. Agreement only below it preserves the
closing top ADDRESS and every below-top read. -/
theorem top_address_congr {n : Nat} (node : D → D → A) (K H : A → D)
    (p : Opening A D (n+1))
    (agree : ∀ a ∈ (p.reads node K).tail, H a = K a) :
    p.address node H = p.address node K ∧
      (p.reads node H).tail = (p.reads node K).tail := by
  cases p with
  | left child sibling =>
    obtain ⟨value, trace⟩ := digest_reads_congr node K H child agree
    exact ⟨by simp only [address, value], trace⟩
  | right sibling child =>
    obtain ⟨value, trace⟩ := digest_reads_congr node K H child agree
    exact ⟨by simp only [address, value], trace⟩

#check @digest_reads_congr
#print axioms digest_reads_congr
#check @top_address_congr
#print axioms top_address_congr
end AspisRR.BlitzB2cW2.Opening
