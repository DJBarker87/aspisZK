import Material8

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Prover7.Withdrawal
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Expander := SeedExpander Unit

/-- Each step is a successful call of the translated field sampler. -/
def Reads : ℕ → Expander → Expander → Prop
  | 0, s, t => s = t
  | n+1, s, t => ∃ w u, SeedExpander.m31 alg s = .ok (.Ok w,u) ∧ Reads n u t

theorem join {n m : ℕ} {s t u : Expander} (a : Reads n s t) (b : Reads m t u) :
    Reads (n+m) s u := by
  induction n generalizing s with
  | zero => rw [Reads] at a; rwa [a,Nat.zero_add]
  | succ n ih =>
    rw [Reads] at a
    obtain ⟨w,v,h,hv⟩ := a
    rw [Nat.succ_add, Reads]
    exact ⟨w,v,h,ih hv⟩

theorem four {s t : Expander} (h : Reads 4 s t) :
    ∃ q, SeedExpander.qm31 alg s = .ok (.Ok q,t) := by
  simp only [Reads] at h
  obtain ⟨a,u,ha,b,v,hb,c,z,hc,d,w,hd,rfl⟩ := h
  unfold SeedExpander.qm31
  have br (x : U32) : core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (E := StateOnlyMaskBuildError) x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := rfl
  rw [ha,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [hb,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [aspis_core.field.CM31.new,bind_ok,hc,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [hd,prod_bind_ok,br,bind_ok]
  dsimp only
  rw [aspis_core.field.CM31.new,bind_ok]
  exact ⟨_,rfl⟩

def good (b : Block) := ∀ j : Fin 8, (blockLowWords b j).val < p

theorem within (n : ℕ) (s : Expander) (c : U64) (b : Block) (i : Usize)
    (st : stepBlock s = (c,b,i)) (hn : i.val+n = 8) (pos : 0 < n) (ok : good b) :
    Reads n s {s with counter := c, block := b, word := 8#usize} := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    obtain ⟨w,hw,_⟩ := m31 s c b i st (by omega) (ok _)
    rw [Reads]
    refine ⟨w,_,hw,?_⟩
    have inc : (i.wrapping_add 1#usize).val = i.val+1 := by
      rw [Usize.wrapping_add_val_eq,UScalar.size_def,show (1#usize).val = 1 from rfl]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
    by_cases hz : n = 0
    · subst n
      have e : i.wrapping_add 1#usize = 8#usize := UScalar.val_eq_imp _ _ (by change _ = 8; omega)
      rw [e,Reads]
    · have ne : i.wrapping_add 1#usize ≠ 8#usize := by
        intro he
        rw [he] at inc
        change 8 = _ at inc
        omega
      exact ih {s with counter := c, block := b, word := i.wrapping_add 1#usize}
        (i.wrapping_add 1#usize) (by simp only [stepBlock,ite_eq_right ne]) (by omega) (by omega)

def stream (counter : U64) (prior : Block) : Expander :=
  ⟨(),blockOfBytes maskSeedBytes,counter,prior,8#usize⟩

def blockAt (k : U64) := maskExpanderBlockSpec sha256Real (blockOfBytes maskSeedBytes) k

theorem endpoints : blockAt 0#u64 = blockOfBytes expandStartBytes ∧
    blockAt 2668#u64 = blockOfBytes expandEndBytes := by
  have h := boundaries
  simp only [state_only_mask_expander_block_refines alg () _ (pureDigest32_spec _), Result.ok.injEq] at h
  exact h

theorem begin_reads : ∃ s, SeedExpander.new alg () (blockOfBytes maskSeedBytes) = .ok s ∧
    Reads 8 s (stream 1#u64 (blockOfBytes expandStartBytes)) := by
  refine ⟨_,seed_expander_new_eq alg () _,?_⟩
  apply within 8 _ 1#u64 (blockOfBytes expandStartBytes) 0#usize
  · change (core.num.U64.wrapping_add 0#u64 1#u64,blockAt 0#u64,0#usize) = _
    rw [endpoints.1]
    rfl
  · rfl
  · decide
  · unfold good
    decide +kernel

#print axioms join

/-- A one-word final block suffices because 21,345 = 8 × 2,668 + 1. -/
theorem final_read (prior : Block) :
    Reads 1 (stream 2668#u64 prior)
      ⟨(),blockOfBytes maskSeedBytes,2669#u64,blockOfBytes expandEndBytes,1#usize⟩ := by
  have st : stepBlock (stream 2668#u64 prior) = (2669#u64,blockOfBytes expandEndBytes,0#usize) := by
    change (core.num.U64.wrapping_add 2668#u64 1#u64,blockAt 2668#u64,0#usize) = _
    rw [endpoints.2]
    rfl
  obtain ⟨w,run,_⟩ := m31 _ _ _ _ st (by decide) (by decide +kernel)
  have e : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big 1 (by decide))
  rw [Reads]
  exact ⟨w,_,run,by rw [Reads,e]; rfl⟩

theorem full_blocks (n : ℕ) (k : U64) (prior : Block)
    (bound : k.val + n = 2668)
    (ok : ∀ j : U64, k.val ≤ j.val → j.val < 2668 → good (blockAt j)) :
    ∃ last, Reads (8*n) (stream k prior) (stream 2668#u64 last) := by
  induction n generalizing k prior with
  | zero =>
    have e : k = 2668#u64 := UScalar.val_eq_imp _ _ bound
    subst k
    exact ⟨prior,rfl⟩
  | succ n ih =>
    let k' := U64.wrapping_add k 1#u64
    have inc : k'.val = k.val+1 := by
      rw [U64.wrapping_add_val_eq,UScalar.size_def]
      exact Nat.mod_eq_of_lt (by change k.val+1 < 2^64; omega)
    have step : Reads 8 (stream k prior) (stream k' (blockAt k)) :=
      within 8 (stream k prior) k' (blockAt k) 0#usize rfl rfl (by decide) (ok k le_rfl (by omega))
    obtain ⟨last,tail⟩ := ih k' (blockAt k) (by omega) (fun j hj => ok j (by omega))
    rw [show 8*(n+1)=8+8*n by omega]
    exact ⟨last,join step tail⟩

theorem expansion
    (ok : ∀ j : U64, 0 < j.val → j.val < 2668 → good (blockAt j)) :
    ∃ s, SeedExpander.new alg () (blockOfBytes maskSeedBytes) = .ok s ∧
      Reads 21345 s ⟨(),blockOfBytes maskSeedBytes,2669#u64,blockOfBytes expandEndBytes,1#usize⟩ := by
  obtain ⟨s,hs,h⟩ := begin_reads
  obtain ⟨b,hb⟩ := full_blocks 2667 1#u64 (blockOfBytes expandStartBytes) rfl ok
  exact ⟨s,hs,join (join h hb) (final_read b)⟩

#print axioms final_read
#print axioms full_blocks
#print axioms expansion
#print axioms four
#print axioms within
#print axioms endpoints
#print axioms begin_reads
end
end V2.Prover8
