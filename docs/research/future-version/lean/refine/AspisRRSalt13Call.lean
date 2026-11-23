import AspisRRSalt13Law

/-! RR-SALT round 13, item 2 (one call, with no residual chain): the mean over the call's derivation
answers of one call's `NodeHit`.

`derivA D tape m (j, u)` is the derivation address of leaf `u` of stage `j` (attempt `j / 3`,
family `j % 3`) of call `m`. `DerivInj` says these `24 * 2^18` addresses are pairwise distinct;
`derivInj_of_seeds` derives it from pairwise distinct attempt seeds (the seed-collision event of
rounds 7 and 196 is where it can fail, and it is charged there, not here). `hOv D tape m h0 ω` is
the history `h0` whose table is overridden at those addresses by the salt matrix `ω`. Then the
salts of the call on `hOv h0 ω` are exactly `ω` (`stSal_ov`), and `R3_call_nodehit_mean` is the
mean over `ω` of round 12's `R3_call_nodehit_salt` bound. Nothing is assumed about `h0` or the
cache log `vl` except `|vl| <= q`; they are fixed while `ω` is averaged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt13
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
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

/-- The derivation address of leaf `u` of stage `j` of call `m`. -/
def derivA (D : R3Data) (tape : RTape) (m : Nat) (ju : Fin 24 × Fin 262144) : Bytes :=
  addrR D.P m (tape m) (ju.1.val / 3) (fin3 ju.1.val) ju.2

/-- The `24 * 2^18` derivation addresses of the call are pairwise distinct. -/
def DerivInj (D : R3Data) (tape : RTape) (m : Nat) : Prop :=
  Function.Injective (derivA D tape m)

theorem derivInj_of_seeds (D : R3Data) (tape : RTape) (m : Nat)
    (hs : ∀ k k', k < 8 → k' < 8 → tape m k = tape m k' → k = k') : DerivInj D tape m := by
  rintro ⟨j, u⟩ ⟨j', u'⟩ e
  unfold derivA addrR at e
  obtain ⟨_, _, ht, hi, hseed⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ e
  have hf := AspisRR.RoundSalt2.famTag_injective ht
  have hu := AspisRR.RoundSalt2.idx32_injective hi
  have hk : j.val / 3 = j'.val / 3 :=
    hs _ _ (by have := j.isLt; omega) (by have := j'.isLt; omega) hseed
  have hf' : j.val % 3 = j'.val % 3 := by
    have := congrArg Fin.val hf
    simpa [fin3] using this
  have hj : j = j' := Fin.ext (by omega)
  subst hj hu
  rfl

/-- The table `tb` overridden at the derivation addresses by `ω`. -/
def ovTable (D : R3Data) (tape : RTape) (m : Nat) (tb : Table Bytes State)
    (ω : Fin 24 → Om1) : Table Bytes State :=
  fun a => if h : ∃ ju, derivA D tape m ju = a then
    some (ω (Classical.choose h).1 (Classical.choose h).2) else tb a

theorem ovTable_at (D : R3Data) (tape : RTape) (m : Nat) (hinj : DerivInj D tape m)
    (tb : Table Bytes State) (ω : Fin 24 → Om1) (ju : Fin 24 × Fin 262144) :
    ovTable D tape m tb ω (derivA D tape m ju) = some (ω ju.1 ju.2) := by
  unfold ovTable
  have h : ∃ ju', derivA D tape m ju' = derivA D tape m ju := ⟨ju, rfl⟩
  rw [dif_pos h]
  have := hinj (Classical.choose_spec h)
  rw [this]

/-- The history `h0` with the call's derivation answers replaced by the salt matrix `ω`. -/
def hOv (D : R3Data) (tape : RTape) (m : Nat) (h0 : History) (ω : Fin 24 → Om1) : History :=
  ⟨ovTable D tape m h0.table ω, h0.log, h0.replies⟩

theorem hOv_replies (D : R3Data) (tape : RTape) (m : Nat) (h0 : History) (ω : Fin 24 → Om1) :
    (hOv D tape m h0 ω).replies = h0.replies := by
  unfold hOv
  rfl

theorem hOv_table (D : R3Data) (tape : RTape) (m : Nat) (h0 : History) (ω : Fin 24 → Om1) :
    (hOv D tape m h0 ω).table = ovTable D tape m h0.table ω := by
  simp only [hOv]

theorem salt3_ov (D : R3Data) (tape : RTape) (m : Nat) (hinj : DerivInj D tape m)
    (h0 : History) (ω : Fin 24 → Om1) (s : Fin 24) (f : Nat) (hf : s.val % 3 = f)
    (p : Fin 262144) :
    salt3 D tape (hOv D tape m h0 ω) m (s.val / 3) f p.val = ω s p := by
  unfold salt3
  rw [dif_pos p.isLt]
  have e : addrR D.P m (tape m) (s.val / 3) (fin3 f) ⟨p.val, p.isLt⟩ = derivA D tape m (s, p) := by
    unfold derivA
    have : fin3 f = fin3 s.val := by
      unfold fin3
      apply Fin.ext
      simp [← hf]
    rw [this]
  have := ovTable_at D tape m hinj h0.table ω (s, p)
  have e2 : (hOv D tape m h0 ω).table = ovTable D tape m h0.table ω := hOv_table D tape m h0 ω
  rw [e2, e, this]
  rfl

theorem stSal_ov (D : R3Data) (tape : RTape) (m : Nat) (hinj : DerivInj D tape m)
    (h0 : History) (ω : Fin 24 → Om1) (s : Nat) (hs : s < 24) :
    stSal D tape (hOv D tape m h0 ω) m s = salS 0 ω s := by
  funext p
  unfold stSal stageSalt salS
  have hj : 0 ≤ s ∧ s - 0 < 24 := ⟨Nat.zero_le _, by omega⟩
  rw [dif_pos hj]
  by_cases hp : p < 262144
  · rw [dif_pos hp]
    have hfin : (⟨s - 0, hj.2⟩ : Fin 24) = ⟨s, hs⟩ := Fin.ext (by simp)
    rw [hfin]
    have key : ∀ f : Nat, s % 3 = f →
        salt3 D tape (hOv D tape m h0 ω) m (s / 3) f p = ω ⟨s, hs⟩ ⟨p, hp⟩ := by
      intro f hf
      exact salt3_ov D tape m hinj h0 ω ⟨s, hs⟩ f hf ⟨p, hp⟩
    by_cases h0' : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 0
    · simp only [if_pos h0']
      exact key 0 h0'
    · by_cases h1 : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 1
      · simp only [if_neg h0', if_pos h1]
        exact key 1 h1
      · simp only [if_neg h0', if_neg h1]
        exact key 2 (by simp at h0' h1 ⊢; omega)
  · rw [dif_neg hp]
    have z : ∀ f : Nat, salt3 D tape (hOv D tape m h0 ω) m (s / 3) f p = 0 := by
      intro f
      unfold salt3
      rw [dif_neg hp]
    by_cases h0' : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 0
    · simp only [if_pos h0']; exact z 0
    · by_cases h1 : (⟨s, 0, 0, []⟩ : Yc).s % 3 = 1
      · simp only [if_neg h0', if_pos h1]; exact z 1
      · simp only [if_neg h0', if_neg h1]; exact z 2

theorem stages_le (D : R3Data) (tape : RTape) (h : History) : 3 * nAttempts D tape h ≤ 24 := by
  have := nAttempts_le D tape h
  omega

theorem saltNonInj_nonneg (D : R3Data) (tape : RTape) (h : History) (m s : Nat) :
    0 ≤ saltNonInj D tape h m s := by
  unfold saltNonInj
  split <;> norm_num

theorem nonInjJ_congr (σ σ' : Nat → Nat → State) (s : Nat) (h : σ s = σ' s) :
    nonInjJ σ s = nonInjJ σ' s := by
  unfold nonInjJ
  rw [h]

/-- One call of `genR3`, averaged over the call's derivation answers: for every background history
`h0` (with call index `m = |h0.replies|`), cache log `vl` of at most `q` entries and tape whose
derivation addresses are distinct, the mean over the salt matrix `ω` of the mass that some tree
stage of the call, run on the history `h0` with its salts replaced by `ω`, is non-fresh, is at most
the node term, the leaf-cache term `Bk q 24`, the salt-collision term `24 C(2^18,2)/2^256` and the
alias term. -/
theorem R3_call_nodehit_mean (D : R3Data) (tape : RTape) (h0 : History) (hτ : D.tag ≠ 16)
    (hinj : DerivInj D tape h0.replies.length) (vl : List (Bytes × State)) (q : Nat)
    (hq : vl.length ≤ q) :
    mean (fun ω : Fin 24 → Om1 =>
      lazyHT D.tag TT3 emptyT 1 (midC D h0.replies.length)
        (addrC D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length) updC
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites vl emptyT) (fun _ _ => 0)) ≤
      nodeTotal q + (Bk q 24 + 24 * (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) +
        24 * (PalT / (2 : ℚ) ^ 256)) := by
  have pt : ∀ ω : Fin 24 → Om1,
      lazyHT D.tag TT3 emptyT 1 (midC D h0.replies.length)
        (addrC D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length) updC
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites vl emptyT) (fun _ _ => 0) ≤
      nodeTotal q + (ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vl +
        ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j + 24 * (PalT / (2 : ℚ) ^ 256)) := by
    intro ω
    have h1 := R3_call_nodehit_salt D tape (hOv D tape h0.replies.length h0 ω) hτ vl q hq
    simp only [hOv_replies] at h1
    have hL : LeafS D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩ vl ≤
        ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vl := by
      rw [LeafS_eq_ChainL]
      calc _ ≤ ChainL D h0.replies.length (stSal D tape (hOv D tape h0.replies.length h0 ω)
              h0.replies.length) 24 ⟨0, 0, 0, []⟩ vl :=
            ChainL_mono D _ _ _ _ (stages_le D tape _)
        _ = _ := ChainL_congr D _ _ _ 24 _ _ (fun s _ h2 =>
            stSal_ov D tape _ hinj h0 ω s (by simpa using h2))
    have hI : SaltInjS D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩ vl ≤
        ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j := by
      rw [SaltInjS_eq]
      calc _ ≤ ∑ j ∈ Finset.range 24, saltNonInj D tape (hOv D tape h0.replies.length h0 ω)
              h0.replies.length (0 + j) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (stages_le D tape _)
            · intro i _ _
              exact saltNonInj_nonneg _ _ _ _ _
        _ = _ := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [zero_add, saltNonInj_eq]
            exact nonInjJ_congr _ _ j (stSal_ov D tape _ hinj h0 ω j (Finset.mem_range.mp hj))
    linarith
  calc _ ≤ mean (fun ω : Fin 24 → Om1 =>
        nodeTotal q + (ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vl +
          ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j + 24 * (PalT / (2 : ℚ) ^ 256))) :=
        FS.mean_mono pt
    _ = nodeTotal q + (mean (fun ω : Fin 24 → Om1 =>
          ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vl) +
        mean (fun ω : Fin 24 → Om1 => ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j) +
        24 * (PalT / (2 : ℚ) ^ 256)) := by
        simp only [mean_add13, mean_const]
    _ ≤ _ := by
        have c1 := chain_mass D h0.replies.length 24 0 ⟨0, 0, 0, []⟩ vl q rfl hq
        have c2 := nonInj_mass
        linarith

#print axioms derivInj_of_seeds
#print axioms stSal_ov
#print axioms R3_call_nodehit_mean
end AspisRR.RoundSalt13
end
