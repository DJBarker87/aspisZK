import RplB2cPathEval

/-! Exact path-read enumeration and oracle transport below the patched top. -/
set_option autoImplicit false
namespace ManySpend.Rpl.B2c
open AspisRR.BlitzB2cW2
variable {A D : Type}

theorem path_reads_step (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D)
    (j n : Nat) : (path a siblings (n+1) (j%2^(n+1))).reads node H =
      chainAddress node H a siblings j (n+1) :: (path a siblings n (j%2^n)).reads node H := by
  rw [path_step,chainAddress]
  split <;> rw [Opening.reads,Opening.digest_eq,path_mod_address]

theorem path_reads_all (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D)
    (j h : Nat) : ∀ b ∈ (path a siblings h (j%2^h)).reads node H,
    ∃ n ≤ h, b = chainAddress node H a siblings j n := by
  induction h with
  | zero =>
    intro b hb
    exact ⟨0,le_refl _,List.mem_singleton.mp hb⟩
  | succ h ih =>
    intro b hb
    rw [path_reads_step] at hb
    rcases List.mem_cons.mp hb with hb | hb
    · exact ⟨h+1,le_refl _,hb⟩
    · obtain ⟨n,hn,eq⟩ := ih b hb
      exact ⟨n,by omega,eq⟩

theorem path_below_all (node : D → D → A) (H : A → D) (a : A) (siblings : Nat → D)
    (j h : Nat) : ∀ b ∈ ((path a siblings (h+1) (j%2^(h+1))).reads node H).tail,
    ∃ n ≤ h, b = chainAddress node H a siblings j n := by
  rw [path_reads_step]
  exact path_reads_all node H a siblings j h

theorem opening_oracle_congr (node : D → D → A) (K H : A → D) {n : Nat} (p : Opening A D n)
    (agree : ∀ a ∈ p.reads node K, H a = K a) :
    p.digest node H = p.digest node K ∧ p.address node H = p.address node K ∧
      p.reads node H = p.reads node K := by
  induction p with
  | leaf a => exact ⟨agree a List.mem_cons_self,rfl,rfl⟩
  | left child sib ih =>
    have hc := ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))
    refine ⟨?_,?_,?_⟩
    · simp only [Opening.digest,hc.1]
      exact agree _ List.mem_cons_self
    · simp only [Opening.address,hc.1]
    · simp only [Opening.reads,hc.1,hc.2.2]
  | right sib child ih =>
    have hc := ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))
    refine ⟨?_,?_,?_⟩
    · simp only [Opening.digest,hc.1]
      exact agree _ List.mem_cons_self
    · simp only [Opening.address,hc.1]
    · simp only [Opening.reads,hc.1,hc.2.2]

theorem opening_top_congr (node : D → D → A) (K H : A → D) {n : Nat} (p : Opening A D (n+1))
    (agree : ∀ a ∈ (p.reads node K).tail, H a = K a) :
    p.address node H = p.address node K ∧ (p.reads node H).tail = (p.reads node K).tail := by
  cases p with
  | left child sib =>
    have hc := opening_oracle_congr node K H child agree
    exact ⟨congrArg (fun d => node d sib) hc.1,hc.2.2⟩
  | right sib child =>
    have hc := opening_oracle_congr node K H child agree
    exact ⟨congrArg (fun d => node sib d) hc.1,hc.2.2⟩

#print axioms path_below_all
#print axioms opening_oracle_congr
#print axioms opening_top_congr
end ManySpend.Rpl.B2c
