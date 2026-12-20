import F2MorningFirstContactKdfProbe

/-! Key recovery only needs a successful guess or a counted collision.
The original candidate list continues to define the witness event. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 AspisE2E.F2Reduction
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)

/-- The existing key-or-collision bound also applies when key recovery
itself can find a collision. Both branches use a single learned event. -/
theorem witness_mass_le_ideal_or_collision {Ω : Type} (law : Law Ω) (NU : Nat) (key : Ω → Fin NU → Key)
    (handed : Ω → List AspisRR.Public) (cands : Ω → List (AspisRR.Public × Wspend))
    (hHon : ∀ ω ∈ law.weights.map Prod.fst,
      ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω i) salt)
    (Aux : Fin NU → Type) (aux : ∀ i, Ω → Aux i) (A : ∀ i, QAlg (Aux i)) (N : Nat)
    (found : Ω → Prop)
    (hRed : ∀ i, ∀ ω ∈ law.weights.map Prod.fst,
      (∃ x w, (x, w) ∈ cands ω ∧ w.sk = key ω i) →
        ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i ∨ found ω)
    (hUnif : ∀ i, KeyUniformIndep law (fun ω => key ω i) (aux i))
    (hCount : ∀ i, (A i).QCountLe N)
    (hROM : ∀ i, KDFRandomOracle law (fun ω => key ω i) (aux i) (A i))
    (hCollRed : ∀ ω ∈ law.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω)) (cands ω) → found ω)
    (hCR : Poseidon2CR4Bound law.mass N epsP2Coll found) :
    law.mass (fun ω => WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS
      (handed ω) (cands ω)) ≤ epsB4 NU N + epsP2Coll N := by
  let guesses := fun ω => ∃ i, ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i
  have hstep : ∀ ω ∈ law.weights.map Prod.fst,
      WitnessWinAnyX AspisRREnv.realSourceParser AspisRR.RealKSBridge.RelS (handed ω) (cands ω) →
        guesses ω ∨ found ω := by
    intro ω hω hw
    have hHon' : ∀ u ∈ (handed ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ k ∈ (List.finRange NU).map (key ω), ∃ salt : Key, u.nullifier = R0P.nullifierHash k salt := by
      intro u hu
      obtain ⟨i, salt, h⟩ := hHon ω hω u hu
      exact ⟨key ω i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, salt, h⟩
    rcases witnessWin_key_or_collision _ _ _ hHon' hw with ⟨x, w, hmem, hk⟩ | hc
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp hk
      exact (hRed i ω hω ⟨x, w, hmem, hi.symm⟩).imp (fun h => ⟨i,h⟩) id
    · exact Or.inr (hCollRed ω hω hc)
  have h1 := AspisRR.RealDelivered.mass_mono_support law _ _ hstep
  have h2 := AspisRR.RealComposition.mass_or_le law guesses found
  have h3 : law.mass guesses ≤ (NU : ℚ) * epsKeyRec N :=
    mass_exists_fin_le law (fun i ω => ((A i).toAlg.output (key ω i) (aux i ω)).1 = key ω i)
      (epsKeyRec N)
      (fun i => n1_of_kdf_random_oracle law (fun ω => key ω i) (aux i) (A i) N (hROM i) (hCount i)
        (hUnif i) (toAlg_countLe (A i) N (hCount i)))
  have h4 := hCR.2.2
  unfold epsB4
  linarith only [h1,h2,h3,h4]

/-- The probe result becomes the single guess accepted by the existing
`QAlg`. The collision receipt is available before selecting that guess. -/
def probePhases {Aux J : Type} (salts : Aux → List Key) (adv : Aux → Key → List Key → KQ J)
    (probe : J → KQ (Option (Key × List Answer))) : SimPhases Aux J (Option (Key × List Answer)) where
  salts := salts
  adv := adv
  ext := probe
  hon := fun result => .ret [resultKey result]

theorem probePhases_output {Aux J : Type} (salts : Aux → List Key) (adv : Aux → Key → List Key → KQ J)
    (probe : J → KQ (Option (Key × List Answer))) (key : Key) (aux : Aux) :
    ((probePhases salts adv probe).toQAlg.toAlg.output key aux).1 =
      resultKey (run realKDF (probe (run realKDF (adv aux (R0P.ownerKey key)
        ((salts aux).map (R0P.nullifierHash key)))))) := by
  change run realKDF _ = _
  simp only [SimPhases.toQAlg, probePhases, SimPhases.prog, run_map, F2WitnessIdeal.run_bind]
  rfl

theorem probePhases_count {Aux J : Type} (salts : Aux → List Key) (adv : Aux → Key → List Key → KQ J)
    (probe : J → KQ (Option (Key × List Answer))) (QP e NH : Nat) (he : 1 ≤ e)
    (hAdv : ∀ a pk nfs F, (qs F (adv a pk nfs)).length ≤ QP)
    (hProbe : ∀ j F, (qs F (probe j)).length ≤ 100) :
    (probePhases salts adv probe).toQAlg.QCountLe (QP + 8000 * e + NH) := by
  exact phase_count _ _ _ _ ⟨hAdv, fun j F => (hProbe j F).trans (by omega), fun _ _ => Nat.zero_le _⟩

#print axioms witness_mass_le_ideal_or_collision
#print axioms probePhases_output
#print axioms probePhases_count
end AspisE2E.F2Morning.Probe
