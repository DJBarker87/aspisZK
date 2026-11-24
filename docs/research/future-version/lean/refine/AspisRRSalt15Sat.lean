import AspisRRSalt15Camp

/-! RR-SALT round 15: the hypotheses of `R3_experiment_call_nodehit` and `campaign_nodehit_mean`
are jointly satisfiable, and the theorems apply to a real-shaped instance.

The instance is the one-call campaign `C1 P = call (fun _ => submit P)`, any `R3Data` `D`, any tape
whose call-0 attempt seeds are pairwise distinct (the premise of `derivInj_of_seeds`; its failure is
the seed-collision event), any complete oracle `H`, and call `m = 0`. The view before call `0` of any
oracle is empty (`view_C1`), so `NoTouch` holds, the view budget `0` holds on every oracle, and the
conclusions are the two bounds at `Qv = 0`. This shows that the premises are neither contradictory nor
the conclusion; it does not bound the view of a campaign with earlier calls or adversary queries. -/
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

/-- The one-call campaign. -/
def C1 (P : Program Bytes State Input) : CampN 1 := CampN.call (fun _ => CampN.submit P)

theorem view_C1 (smp : SampFam) (cd : CodeS) (K : Bytes → State) (P : Program Bytes State Input) :
    (viewS smp cd K (C1 P) 0).1 = [] := by
  unfold viewS C1
  rw [canonS_call_eq]
  simp only [before_zero_call, List.flatMap_nil]

theorem derivAll_inj_one (D : R3Data) (tape : RTape)
    (hs : ∀ k k', k < 8 → k' < 8 → tape 0 k = tape 0 k' → k = k') :
    Function.Injective (derivAll (n := 1) D tape) := by
  rintro ⟨m, ju⟩ ⟨m', ju'⟩ h
  have hm : m = m' := Subsingleton.elim _ _
  subst hm
  have hm0 : m.val = 0 := by have := m.isLt; omega
  have hinj := derivInj_of_seeds D tape 0 hs
  have h' : derivA D tape 0 ju = derivA D tape 0 ju' := by
    have h2 : derivA D tape m.val ju = derivA D tape m.val ju' := h
    rw [hm0] at h2
    exact h2
  rw [hinj h']

/-- Global injectivity of the derivation addresses of all `n` calls from pairwise distinct attempt
seeds across all calls (the complement of the seed-collision event of rounds 7 and 10): the
argument of `derivInj_of_seeds` with the call index added. -/
theorem derivAll_inj_of_seeds {n : Nat} (D : R3Data) (tape : RTape)
    (hs : ∀ (m m' : Fin n) (k k' : Nat), k < 8 → k' < 8 → tape m.val k = tape m'.val k' →
      m = m' ∧ k = k') :
    Function.Injective (derivAll (n := n) D tape) := by
  rintro ⟨m, j, u⟩ ⟨m', j', u'⟩ e
  have e' : addrR D.P m.val (tape m.val) (j.val / 3) (fin3 j.val) u =
      addrR D.P m'.val (tape m'.val) (j'.val / 3) (fin3 j'.val) u' := e
  unfold addrR at e'
  obtain ⟨_, _, ht, hi, hseed⟩ := AspisRR.Round123.salt_fields _ _ _ _ _ _ _ _ _ _ e'
  have hf := AspisRR.RoundSalt2.famTag_injective ht
  have hu := AspisRR.RoundSalt2.idx32_injective hi
  obtain ⟨hmm, hk⟩ := hs m m' _ _ (by have := j.isLt; omega) (by have := j'.isLt; omega) hseed
  subst hmm
  have hf' : j.val % 3 = j'.val % 3 := by
    have := congrArg Fin.val hf
    simpa [fin3] using this
  have hj : j = j' := Fin.ext (by omega)
  subst hj hu
  rfl

/-- The call bound on the one-call campaign, for every oracle. -/
theorem sat_call_nodehit (D : R3Data) (tape : RTape) (H : Bytes → State) (hτ : D.tag ≠ 16)
    (hs : ∀ k k', k < 8 → k' < 8 → tape 0 k = tape 0 k' → k = k')
    (P : Program Bytes State Input) :
    mean (fun ω : Fin 24 → Om1 => NodeHitCall D tape (C1 P) (ovO D tape 0 H ω) 0) ≤
      nhCall (0 + 6291457) := by
  have := R3_experiment_call_nodehit D tape (C1 P) H 0 (by decide) hτ
    (derivInj_of_seeds D tape 0 hs) 0
    (by rw [view_C1]; simp)
    (by intro e he; rw [view_C1] at he; exact absurd he List.not_mem_nil)
  exact this

/-- The campaign sum on the one-call campaign. -/
theorem sat_campaign (D : R3Data) (tape : RTape) (H : Bytes → State) (hτ : D.tag ≠ 16)
    (hs : ∀ k k', k < 8 → k' < 8 → tape 0 k = tape 0 k' → k = k')
    (P : Program Bytes State Input) :
    mean (fun t : Fin 1 → Fin 24 → Om1 => NHtot D tape (C1 P) H t) ≤
      ∑ m : Fin 1, nhCall ((fun _ => 0) m + 6291457) :=
  campaign_nodehit_mean D tape (C1 P) H hτ (derivAll_inj_one D tape hs) (fun _ => 0)
    (fun m K => by
      have : m.val = 0 := by have := m.isLt; omega
      rw [this, view_C1]
      simp)

/-- The adversary-origin arm of the seed-touch event for `genR3`: round 4's `real_touch_armG` at the
code family `callCodeR3 D` (whose tape congruence is `callCodeR3_congr`). For a fixed complete oracle
`H`, over the `8 n` uniform non-zero seeds, the mass that some adversary-origin entry of the view before
call `m0` is a real salt address of call `m0` (any attempt, family, leaf) is at most
`8 K / (2^256 - 1)`, `K` a count of adversary entries. The view here is round 4's `viewG`, not `viewS`;
the entries of earlier honest calls are not covered by this arm. -/
theorem genR3_touch_arm {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State)
    (m0 : Nat) (hm : m0 < n) (K : Nat)
    (budget : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (advEntries (viewG (callCodeR3 D) D.P D.acc (AspisRR.RoundSalt3.tapeOf t) H 0 C
        Round168.Fixed.initial m0)).length ≤ K) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if ∃ q ∈ advEntries (viewG (callCodeR3 D) D.P D.acc (AspisRR.RoundSalt3.tapeOf t) H 0 C
            Round168.Fixed.initial m0),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144),
            q = addrR D.P m0 (AspisRR.RoundSalt3.tapeOf t m0) k f i
      then (1 : ℚ) else 0) ≤ (8 * K : ℚ) / ((2 : ℚ) ^ 256 - 1) :=
  real_touch_armG (callCodeR3 D)
    (fun tp tp' H' seed hx e => congrArg (eval H')
      (callCodeR3_congr D tp tp' hx e seed Round155.fixedPublic))
    D.P D.acc C H m0 hm K budget

#print axioms view_C1
#print axioms derivAll_inj_one
#print axioms derivAll_inj_of_seeds
#print axioms sat_call_nodehit
#print axioms sat_campaign
#print axioms genR3_touch_arm

end AspisRR.RoundSalt15
end
