import AspisRRSalt14Inv

/-! RR-SALT round 14, item 2 (first part): one call's `NodeHit`, averaged over the call's derivation
answers, with the cache log of the real run.

Round 13's `R3_call_nodehit_mean` fixes the cache log `vl` while the salt matrix `ω` is averaged.
In the real run the cache log contains the call's own sampler reads, whose VALUES are the salts
`ω`, and whose KEYS (hence their 32-byte suffixes, which are the attempt seeds) are those of the
attempts read up to the stopping attempt, a function of `ω`. `R3_call_nodehit_mean_sub` states the
same bound for any family of logs `vlf ω` whose key suffixes are contained in those of one fixed
list `kfull` (for example the log of all eight attempts' reads, which does not depend on `ω`),
with `|vlf ω| <= q` and `|kfull| <= q`. The values of `vlf ω` are arbitrary. Nothing else changes:
the structural hypotheses are those of round 13 (`DerivInj`, node tag not `0x10`).

What this does not do: it does not show that the real experiment's cache log before the call has
this form (that the part of the log before the call's sampler reads does not depend on `ω`); that
is the view independence of item 2, not compiled here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt14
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
open AspisRR.RoundSalt13
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

theorem map_fst_pair (l : List Bytes) :
    (l.map (fun x => (x, (0 : State)))).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]

/-- One call of `genR3`, averaged over the call's derivation answers, with a cache log that may
depend on those answers in its values and in the attempts it contains, provided its key suffixes are
contained in those of a fixed list `kfull`. -/
theorem R3_call_nodehit_mean_sub (D : R3Data) (tape : RTape) (h0 : History) (hτ : D.tag ≠ 16)
    (hinj : DerivInj D tape h0.replies.length)
    (vlf : (Fin 24 → Om1) → List (Bytes × State)) (kfull : List Bytes) (q : Nat)
    (hk : ∀ ω, SufSub ((vlf ω).map Prod.fst) kfull)
    (hlen : ∀ ω, (vlf ω).length ≤ q) (hkq : kfull.length ≤ q) :
    mean (fun ω : Fin 24 → Om1 =>
      lazyHT D.tag TT3 emptyT 1 (midC D h0.replies.length)
        (addrC D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length) updC
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites (vlf ω) emptyT) (fun _ _ => 0)) ≤
      nodeTotal q + (Bk q 24 + 24 * (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) +
        24 * (PalT / (2 : ℚ) ^ 256)) := by
  let vlk : List (Bytes × State) := kfull.map (fun x => (x, 0))
  have hvlk : vlk.map Prod.fst = kfull := map_fst_pair kfull
  have hvlkl : vlk.length ≤ q := by simpa [vlk] using hkq
  have pt : ∀ ω : Fin 24 → Om1,
      lazyHT D.tag TT3 emptyT 1 (midC D h0.replies.length)
        (addrC D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length) updC
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩
        (Round167.cacheWrites (vlf ω) emptyT) (fun _ _ => 0) ≤
      nodeTotal q + (ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk +
        ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j + 24 * (PalT / (2 : ℚ) ^ 256)) := by
    intro ω
    have h1 := R3_call_nodehit_salt D tape (hOv D tape h0.replies.length h0 ω) hτ (vlf ω) q
      (hlen ω)
    simp only [hOv_replies] at h1
    have hL : LeafS D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩ (vlf ω) ≤
        ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk := by
      rw [LeafS_eq_ChainL]
      calc _ ≤ ChainL D h0.replies.length (stSal D tape (hOv D tape h0.replies.length h0 ω)
              h0.replies.length) 24 ⟨0, 0, 0, []⟩ (vlf ω) :=
            ChainL_mono D _ _ _ _ (stages_le D tape _)
        _ = ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ (vlf ω) :=
            ChainL_congr D _ _ _ 24 _ _ (fun s _ h2 =>
              stSal_ov D tape _ hinj h0 ω s (by simpa using h2))
        _ ≤ _ := ChainL_sub D _ _ 24 _ _ _ _ rfl rfl rfl (by rw [hvlk]; exact hk ω)
    have hI : SaltInjS D tape (hOv D tape h0.replies.length h0 ω) h0.replies.length
        (3 * nAttempts D tape (hOv D tape h0.replies.length h0 ω)) ⟨0, 0, 0, []⟩ (vlf ω) ≤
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
        nodeTotal q + (ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk +
          ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j + 24 * (PalT / (2 : ℚ) ^ 256))) :=
        FS.mean_mono pt
    _ = nodeTotal q + (mean (fun ω : Fin 24 → Om1 =>
          ChainL D h0.replies.length (salS 0 ω) 24 ⟨0, 0, 0, []⟩ vlk) +
        mean (fun ω : Fin 24 → Om1 => ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j) +
        24 * (PalT / (2 : ℚ) ^ 256)) := by
        simp only [mean_add13, mean_const]
    _ ≤ _ := by
        have c1 := chain_mass D h0.replies.length 24 0 ⟨0, 0, 0, []⟩ vlk q rfl hvlkl
        have c2 := nonInj_mass
        linarith

#print axioms R3_call_nodehit_mean_sub

end AspisRR.RoundSalt14
end
