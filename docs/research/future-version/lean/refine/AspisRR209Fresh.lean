import AspisRR209Lazy

/-! Round 209, item 1 (fifth part): `FreshChainBound` from the root-only chain.

`fresh_chain_root`: round 207's sampled fresh chain of the `n`-call run at the staged oracle
(`sampH` with `midY`, `updY`, `finY`) equals the average over the forest `Fin n → FullTree TT`
of round 208's `chainF` instantiated with the root-only programs `midRY`, `updRY`, `finR`.
It composes round 203's `chain_lawH` (lazy chain = sampled chain at a table without node
entries), `lazyH_root`, and round 208's `sampH_forest`.

`freshChainBound_of_root_forest` and `freshChainBound_of_root_roots`: `FreshChainBound C D eps`
from a bound `eps` on the average of the root-only forest chain, over `(tau, labels, f)`
respectively over `(tau, labels, y, rho)` with `f = rPackN y rho`.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round209
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197 AspisRR.Round198
open AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round207
open AspisRR.Round208
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem fresh_chain_root {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (labels : Fin (Bc n) → State) :
    sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (finY (tapeOf τ) D (fbV labels D)) =
      mean (fun f : Fin n → FullTree TT =>
        chainF TT (stagedTau τ labels) 0 (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY
          (finR (tapeOf τ) D (fbV labels D)) n f
          (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)) := by
  have noP := staged_noParents τ labels
  rw [← sampH_forest TT (stagedTau τ labels) 0 (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY
    (finR (tapeOf τ) D (fbV labels D)) n
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)]
  rw [← chain_lawH TT (stagedTau τ labels) 0 noP (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY n
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
    (finR (tapeOf τ) D (fbV labels D)) (fun _ _ h => h)]
  rw [← chain_lawH TT (stagedTau τ labels) 0 noP (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
    (finY (tapeOf τ) D (fbV labels D)) (fun _ _ h => h)]
  exact lazyH_root (tapeOf τ) D (fbV labels D) (stagedTau τ labels) 0 n
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial) [] (stagedTau τ labels) trivial

theorem freshChainBound_of_root_forest {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (eps : ℚ)
    (h : mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          mean (fun f : Fin n → FullTree TT =>
            chainF TT (stagedTau τ labels) 0 (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY
              (finR (tapeOf τ) D (fbV labels D)) n f
              (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)))
      else 0) ≤ eps) :
    FreshChainBound C D eps := by
  unfold FreshChainBound
  refine le_trans (le_of_eq ?_) h
  refine mean_congr fun τ => ?_
  by_cases hτ : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
  · simp only [hτ, and_self, ite_true]
    exact mean_congr fun labels => fresh_chain_root C D τ labels
  · simp only [hτ, ite_false]

theorem freshChainBound_of_root_roots {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (eps : ℚ)
    (h : mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          mean (fun y : Fin n → RChildren TTl TTr =>
            mean (fun ρ : Fin n → State =>
              chainF TT (stagedTau τ labels) 0 (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY
                (finR (tapeOf τ) D (fbV labels D)) n (rPackN y ρ)
                (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels))))
      else 0) ≤ eps) :
    FreshChainBound C D eps := by
  refine freshChainBound_of_root_forest C D eps (le_trans (le_of_eq ?_) h)
  refine mean_congr fun τ => ?_
  by_cases hτ : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
  · simp only [hτ, and_self, ite_true]
    refine mean_congr fun labels => ?_
    exact mean_roots (l := TTl) (r := TTr) _
  · simp only [hτ, ite_false]

#print axioms fresh_chain_root
#print axioms freshChainBound_of_root_forest
#print axioms freshChainBound_of_root_roots
end AspisRR.Round209
end
