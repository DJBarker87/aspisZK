import AspisRRSalt15View

/-! RR-SALT round 15, items 1 (second part) and 2: one call's `NodeHit` inside the `genR3`
experiment.

Round 14's `R3_call_nodehit_mean_sub` is a statement about the history `hOv h0 omega` (the background
history with the call's derivation answers replaced by the salt matrix `omega`) and about an
abstract cache family. This module states it for the quantities of the real experiment:

* `R3_call_nodehit_mean_hist` is round 14's bound for ANY family of call histories `hf omega` whose
  stage salts below `3 * nAttempts` are the matrix `omega` (`hsal`), with the cache family and the
  key list as in round 14. It is round 14's proof with `hOv` replaced by the hypothesis `hsal`
  (the chain is compared with `omega` on the stages the call actually runs, then extended to 24
  stages by monotonicity).
* `hxR3` is the history at the start of the code of call `m` of `genR3` under an oracle `K`
  (`hxS` of round 6 on `histBC` of round 15, the history after the sampler segment), and
  `NodeHitCall` is the NodeHit quantity of round 11/12 for that call: `lazyHT` with the stage
  program, the leaf addresses and the stage count of `lazy_callCodeR3`, started from the cache of
  the real run before the tree stages, `cacheLogR3` = view before call `m` ++ sampler log.
* `nAttempts_real`, `stSal_real`, `hsal_real`: on `K` with answers `omega` at the derivation
  addresses, the stage salts of the call below `3 * nAttempts` of `hxR3 K` are `omega`.
* `R3_experiment_call_nodehit`: for a complete background oracle `H` whose view before call `m`
  contains no derivation address of call `m` (`NoTouch`), the mean over the salt matrix `omega` of
  `NodeHitCall` under `ovO H omega` is at most round 13's bound at `q = Qv + 6,291,457`, where
  `Qv` is a bound on the view length. `6,291,457 = 8 * 786,432 + 1` is the length bound of the
  sampler segment; in key SUFFIXES the sampler contributes 9 keys (`kfull_length`).

`NoTouch` is an event of the view, charged by TouchLab (rounds 9 and 10). It is not a restriction on
the adversary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt15
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

theorem nonInjJ_nonneg (σ : Nat → Nat → State) (s : Nat) : 0 ≤ nonInjJ σ s := by
  unfold nonInjJ
  split <;> norm_num

/-- Round 14's bound for any family of call histories whose stage salts are the matrix `omega`
on the stages the call runs. -/
theorem R3_call_nodehit_mean_hist (D : R3Data) (tape : RTape) (m : Nat) (hτ : D.tag ≠ 16)
    (hf : (Fin 24 → Om1) → History)
    (hrep : ∀ ω, (hf ω).replies.length = m)
    (hsal : ∀ ω s, s < 3 * nAttempts D tape (hf ω) → stSal D tape (hf ω) m s = salS 0 ω s)
    (vlf : (Fin 24 → Om1) → List (Bytes × State)) (kfull : List Bytes) (q : Nat)
    (hk : ∀ ω, SufSub ((vlf ω).map Prod.fst) kfull)
    (hlen : ∀ ω, (vlf ω).length ≤ q) (hkq : kfull.length ≤ q) :
    mean (fun ω : Fin 24 → Om1 =>
      lazyHT D.tag TT3 emptyT 1 (midC D m) (addrC D tape (hf ω) m) updC
        (3 * nAttempts D tape (hf ω)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites (vlf ω) emptyT) (fun _ _ => 0)) ≤
      nodeTotal q + (Bk q 24 + 24 * (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) +
        24 * (PalT / (2 : ℚ) ^ 256)) := by
  let vlk : List (Bytes × State) := kfull.map (fun x => (x, 0))
  have hvlk : vlk.map Prod.fst = kfull := map_fst_pair kfull
  have hvlkl : vlk.length ≤ q := by simpa [vlk] using hkq
  have pt : ∀ ω : Fin 24 → Om1,
      lazyHT D.tag TT3 emptyT 1 (midC D m) (addrC D tape (hf ω) m) updC
        (3 * nAttempts D tape (hf ω)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites (vlf ω) emptyT) (fun _ _ => 0) ≤
      nodeTotal q + (ChainL D m (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk +
        ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j + 24 * (PalT / (2 : ℚ) ^ 256)) := by
    intro ω
    have h1 := R3_call_nodehit_salt D tape (hf ω) hτ (vlf ω) q (hlen ω)
    rw [hrep ω] at h1
    have hL : LeafS D tape (hf ω) m (3 * nAttempts D tape (hf ω)) ⟨0, 0, 0, []⟩ (vlf ω) ≤
        ChainL D m (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk := by
      rw [LeafS_eq_ChainL]
      calc ChainL D m (stSal D tape (hf ω) m) (3 * nAttempts D tape (hf ω)) ⟨0, 0, 0, []⟩ (vlf ω)
          = ChainL D m (salS 0 ω) (3 * nAttempts D tape (hf ω)) ⟨0, 0, 0, []⟩ (vlf ω) :=
            ChainL_congr D m _ _ _ _ _ (fun s _ h2 => hsal ω s (by simpa using h2))
        _ ≤ ChainL D m (salS 0 ω) 24 ⟨0, 0, 0, []⟩ (vlf ω) :=
            ChainL_mono D _ _ _ _ (stages_le D tape _)
        _ ≤ _ := ChainL_sub D _ _ 24 _ _ _ _ rfl rfl rfl (by rw [hvlk]; exact hk ω)
    have hI : SaltInjS D tape (hf ω) m (3 * nAttempts D tape (hf ω)) ⟨0, 0, 0, []⟩ (vlf ω) ≤
        ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j := by
      rw [SaltInjS_eq]
      calc _ = ∑ j ∈ Finset.range (3 * nAttempts D tape (hf ω)), nonInjJ (salS 0 ω) j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [zero_add, saltNonInj_eq]
            exact nonInjJ_congr _ _ j (hsal ω j (Finset.mem_range.mp hj))
        _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (stages_le D tape _)
            · intro i _ _
              exact nonInjJ_nonneg _ _
    linarith
  calc _ ≤ mean (fun ω : Fin 24 → Om1 =>
        nodeTotal q + (ChainL D m (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk +
          ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j + 24 * (PalT / (2 : ℚ) ^ 256))) :=
        FS.mean_mono pt
    _ = nodeTotal q + (mean (fun ω : Fin 24 → Om1 =>
          ChainL D m (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk) +
        mean (fun ω : Fin 24 → Om1 => ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j) +
        24 * (PalT / (2 : ℚ) ^ 256)) := by
        simp only [mean_add13, mean_const]
    _ ≤ _ := by
        have c1 := chain_mass D m 24 0 ⟨0, 0, 0, []⟩ vlk q rfl hvlkl
        have c2 := nonInj_mass
        linarith

/-! ### The history and the stage salts of the real call -/

/-- The history at the start of the code of call `m` of `genR3` under the oracle `K`. -/
def hxR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State) (m : Nat) :
    History :=
  hxS (sampleR D.P D.acc tape) K m
    (histBC (sampleR D.P D.acc tape) (callCodeR3 D tape) K m 0 C Round168.Fixed.initial)

/-- The NodeHit quantity of call `m` of `genR3` under the oracle `K`: `lazyHT` for the stage program,
leaf addresses and stage count of `lazy_callCodeR3` at the history `hxR3`, from the cache of the
run before the tree stages, `cacheLogR3` (view before call `m`, then the sampler log). -/
def NodeHitCall {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) : ℚ :=
  lazyHT D.tag TT3 emptyT 1 (midC D (hxR3 D tape C K m).replies.length)
    (addrC D tape (hxR3 D tape C K m) (hxR3 D tape C K m).replies.length) updC
    (3 * nAttempts D tape (hxR3 D tape C K m)) ⟨0, 0, 0, []⟩
    (Round167.cacheWrites (cacheLogR3 D tape C K m) emptyT) (fun _ _ => 0)

theorem hxR3_replies {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) (hm : m < n) : (hxR3 D tape C K m).replies.length = m := by
  unfold hxR3
  have h0 := histBC_replies (sampleR D.P D.acc tape) (callCodeR3 D tape) K m C 0
    Round168.Fixed.initial rfl (Nat.zero_le _) (by omega)
  have := hxS_replies (sampleR D.P D.acc tape) K m _ h0
  exact this

theorem hxR3_table {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) : (hxR3 D tape C K m).table =
      (eval K (sampleR D.P D.acc tape m 0)).1.foldl (fun tab av => put tab av.1 av.2)
        (histBC (sampleR D.P D.acc tape) (callCodeR3 D tape) K m 0 C
          Round168.Fixed.initial).table := by
  simp only [hxR3, hxS, stepHx]

theorem nAttempts_real {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) (hm : m < n) :
    nAttempts D tape (hxR3 D tape C K m) = stopIdx D.P D.acc m (tape m) K + 1 := by
  unfold nAttempts
  rw [hxR3_replies D tape C K m hm]
  have := accIdx_coherent D.P D.acc tape K m
    (histBC (sampleR D.P D.acc tape) (callCodeR3 D tape) K m 0 C Round168.Fixed.initial)
    (hxR3 D tape C K m) (hxR3_table D tape C K m)
  rw [this]

theorem addrR_mem (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (f : Fin 3) (i : Fin 262144) :
    addrR P m s k f i ∈ attemptInputs P m s k := by
  simp only [attemptInputs, famInputs, List.mem_append, List.mem_ofFn]
  fin_cases f
  · exact Or.inl (Or.inl ⟨i, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, rfl⟩)
  · exact Or.inr ⟨i, rfl⟩

theorem sampler_consistent (D : R3Data) (tape : RTape) (K : Bytes → State) (m : Nat) :
    ∀ e ∈ (eval K (sampleR D.P D.acc tape m 0)).1, e.2 = K e.1 := by
  intro e he
  rw [sampleR_eval] at he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | he
  · exact loopLog_consistent D.P D.acc m (tape m) K 7 0 e he
  · subst he; rfl

/-- The salt of leaf `p` of stage `s` read from the table of the real history is the answer of the
oracle at the derivation address, for the stages up to the stopping attempt. -/
theorem salt3_real (D : R3Data) (tape : RTape) (m : Nat) (K : Bytes → State)
    (ω : Fin 24 → Om1) (hKd : ∀ ju, K (derivA D tape m ju) = ω ju.1 ju.2) (h0 : History)
    (s : Fin 24) (f : Nat) (hf : s.val % 3 = f) (p : Fin 262144)
    (hst : s.val / 3 ≤ stopIdx D.P D.acc m (tape m) K) :
    salt3 D tape (stepHx (eval K (sampleR D.P D.acc tape m 0)) h0) m (s.val / 3) f p.val =
      ω s p := by
  unfold salt3
  rw [dif_pos p.isLt]
  have e : addrR D.P m (tape m) (s.val / 3) (fin3 f) ⟨p.val, p.isLt⟩ = derivA D tape m (s, p) := by
    unfold derivA
    have : fin3 f = fin3 s.val := by
      unfold fin3
      apply Fin.ext
      simp [← hf]
    rw [this]
  have hmem := addrR_mem D.P m (tape m) (s.val / 3) (fin3 f) ⟨p.val, p.isLt⟩
  have hin : addrR D.P m (tape m) (s.val / 3) (fin3 f) ⟨p.val, p.isLt⟩ ∈
      ((eval K (sampleR D.P D.acc tape m 0)).1).map Prod.fst := by
    rw [sampleR_eval]
    simp only [List.map_append, List.mem_append]
    left
    exact List.mem_map.mpr ⟨(_, K _), loopLog_cover D.P D.acc m (tape m) K 7 0 (s.val / 3)
      (Nat.zero_le _) hst _ hmem, rfl⟩
  have tb : (stepHx (eval K (sampleR D.P D.acc tape m 0)) h0).table =
      (eval K (sampleR D.P D.acc tape m 0)).1.foldl (fun tab av => put tab av.1 av.2)
        h0.table := by
    simp only [stepHx]
  rw [tb, foldl_put_val K _ h0.table (sampler_consistent D tape K m), if_pos hin]
  simp only [Option.getD_some]
  rw [e]
  exact hKd (s, p)

theorem stSal_real (D : R3Data) (tape : RTape) (m : Nat) (K : Bytes → State)
    (ω : Fin 24 → Om1) (hKd : ∀ ju, K (derivA D tape m ju) = ω ju.1 ju.2) (h0 : History)
    (s : Nat) (hs : s < 24) (hst : s / 3 ≤ stopIdx D.P D.acc m (tape m) K) :
    stSal D tape (stepHx (eval K (sampleR D.P D.acc tape m 0)) h0) m s = salS 0 ω s := by
  funext p
  unfold stSal stageSalt salS
  have hj : 0 ≤ s ∧ s - 0 < 24 := ⟨Nat.zero_le _, by omega⟩
  rw [dif_pos hj]
  by_cases hp : p < 262144
  · rw [dif_pos hp]
    have hfin : (⟨s - 0, hj.2⟩ : Fin 24) = ⟨s, hs⟩ := Fin.ext (by simp)
    rw [hfin]
    have key : ∀ f : Nat, s % 3 = f →
        salt3 D tape (stepHx (eval K (sampleR D.P D.acc tape m 0)) h0) m (s / 3) f p =
          ω ⟨s, hs⟩ ⟨p, hp⟩ := by
      intro f hf
      exact salt3_real D tape m K ω hKd h0 ⟨s, hs⟩ f hf ⟨p, hp⟩ hst
    by_cases h0' : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 0
    · simp only [if_pos h0']
      exact key 0 h0'
    · by_cases h1 : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 1
      · simp only [if_neg h0', if_pos h1]
        exact key 1 h1
      · simp only [if_neg h0', if_neg h1]
        exact key 2 (by simp at h0' h1 ⊢; omega)
  · rw [dif_neg hp]
    have z : ∀ f : Nat, salt3 D tape (stepHx (eval K (sampleR D.P D.acc tape m 0)) h0) m
        (s / 3) f p = 0 := by
      intro f
      unfold salt3
      rw [dif_neg hp]
    by_cases h0' : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 0
    · simp only [if_pos h0']; exact z 0
    · by_cases h1 : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 1
      · simp only [if_neg h0', if_pos h1]; exact z 1
      · simp only [if_neg h0', if_neg h1]; exact z 2

theorem hsal_real {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) (hm : m < n) (ω : Fin 24 → Om1)
    (hKd : ∀ ju, K (derivA D tape m ju) = ω ju.1 ju.2) :
    ∀ s, s < 3 * nAttempts D tape (hxR3 D tape C K m) →
      stSal D tape (hxR3 D tape C K m) m s = salS 0 ω s := by
  intro s hs
  have hN := nAttempts_le D tape (hxR3 D tape C K m)
  rw [nAttempts_real D tape C K m hm] at hs hN
  exact stSal_real D tape m K ω hKd _ s (by omega) (by omega)

/-! ### One call's NodeHit inside the `genR3` experiment -/

/-- One call of `genR3`: for a complete oracle `H` whose view before call `m` has no derivation
address of call `m` and has at most `Qv` entries, the mean over the salt matrix `omega` placed at the
derivation addresses of the NodeHit quantity of call `m` (view, history, cache log and stage salts all
taken from the run under the overridden oracle) is at most round 13's per-call bound at the cache
size `Qv + 6,291,457`. -/
theorem R3_experiment_call_nodehit {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (H : Bytes → State) (m : Nat) (hm : m < n) (hτ : D.tag ≠ 16) (hinj : DerivInj D tape m)
    (Qv : Nat)
    (hQ : (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m).1.length ≤ Qv)
    (nt : NoTouch D tape m (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m).1) :
    mean (fun ω : Fin 24 → Om1 => NodeHitCall D tape C (ovO D tape m H ω) m) ≤
      nodeTotal (Qv + 6291457) + (Bk (Qv + 6291457) 24 +
        24 * (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) + 24 * (PalT / (2 : ℚ) ^ 256)) := by
  have hv : ∀ ω, viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) (ovO D tape m H ω) C m =
      viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m :=
    fun ω => (viewR3_ov D tape C H m ω nt).1
  have hrep : ∀ ω, (hxR3 D tape C (ovO D tape m H ω) m).replies.length = m :=
    fun ω => hxR3_replies D tape C _ m hm
  have key := R3_call_nodehit_mean_hist D tape m hτ
    (fun ω => hxR3 D tape C (ovO D tape m H ω) m) hrep
    (fun ω => hsal_real D tape C _ m hm ω (fun ju => ovO_at D tape m hinj H ω ju))
    (fun ω => cacheLogR3 D tape C (ovO D tape m H ω) m)
    (kfullR3 D tape C H m) (Qv + 6291457)
    (fun ω => by
      have := cacheLog_sufSub D tape C (ovO D tape m H ω) m
      unfold kfullR3 at this ⊢
      rw [hv ω] at this
      exact this)
    (fun ω => by
      have := cacheLog_length D tape C (ovO D tape m H ω) m
      rw [hv ω] at this
      omega)
    (by
      rw [kfull_length]
      omega)
  have e : ∀ ω, NodeHitCall D tape C (ovO D tape m H ω) m =
      lazyHT D.tag TT3 emptyT 1 (midC D m)
        (addrC D tape (hxR3 D tape C (ovO D tape m H ω) m) m) updC
        (3 * nAttempts D tape (hxR3 D tape C (ovO D tape m H ω) m)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites (cacheLogR3 D tape C (ovO D tape m H ω) m) emptyT)
        (fun _ _ => 0) := by
    intro ω
    unfold NodeHitCall
    rw [hrep ω]
  simp only [e]
  exact key

#print axioms R3_call_nodehit_mean_hist
#print axioms nAttempts_real
#print axioms stSal_real
#print axioms hsal_real
#print axioms R3_experiment_call_nodehit

end AspisRR.RoundSalt15
end
