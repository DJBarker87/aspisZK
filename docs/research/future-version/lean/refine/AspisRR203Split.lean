import AspisRR201Run
import AspisRR202Terminal
import AspisRR202Staged

/-! Round 203, item 2 (first part): the staged first-bad mass is at most the fresh chain plus
the non-fresh chain.

For every tape, campaign, decoder, table `cur` and score `F` with values in `[0,1]` on views:
`lazyMean (erase (genN tape C D)) cur F` is at most `lazyH .. 0` (the fresh chain, value `0`
on a non-fresh tree stage) plus `lazyH .. 1` with final score `0` (the mass of "some tree
stage is not fresh"), the chain of round 201's `genN_chain` and `lazyG_le_split`.

* `staged_noParents`: the staged table of round 198 has no entry at an internal node address
  (derivation addresses have 138 bytes, leaf addresses 514, node addresses 65).
* `fb_score`: the first-bad indicator of round 202's `terminalFirstBadN` is a score on the view
  `(log, outcome)` of the erased run, and the staged first-bad mean of round 202's
  `charged_terminal_domination_N` equals `lazyMean (erase (genN ..))` of it
  (`staged_fb_eq`).
* `staged_fb_le_split`: the pointwise (in `tau`, `labels`) comparison with the chain, at the
  staged table, with `chain_lawH` applicable (`Extends installed cur` for `cur = installed`,
  `noParents`).
No restriction on the tape, campaign or decoder; no probability beyond the chain is bounded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round203
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202
attribute [local instance] Classical.propDecidable

theorem nodeAddress_length (l r : State) : (Fixed.nodeAddress l r).length = 65 := by
  simp [Fixed.nodeAddress, bytes_length]

theorem staged_noParents {n : Nat} (τ : Fin n → Coord) (labels : Fin (Bc n) → State) :
    ∀ l r, stagedTau τ labels (Fixed.nodeAddress l r) = none := by
  intro l r
  unfold stagedTau stagedT
  rw [Round102.install_outside _ _ _ _ (fun j h => by
    have e := congrArg List.length h
    rw [nodeAddress_length] at e
    unfold hidAddr at e
    rw [LA_length] at e
    omega)]
  rw [Round102.install_outside _ _ _ _ (fun c h => by
    have e := congrArg List.length h
    rw [nodeAddress_length] at e
    rw [addrFin_length] at e
    omega)]
  rfl

/-- The first-bad indicator as a score on the view `(log, outcome)` of the erased run. -/
def fbV {m : Nat} (labels : Fin m → State) (D : LiteralByteProtocol.Decoder)
    (v : View Bytes State (Outcome × Bool)) : ℚ :=
  if terminalFirstBadN labels D (v.1, v.2, [], []) then 1 else 0

theorem fbV_bounds {m : Nat} (labels : Fin m → State) (D : LiteralByteProtocol.Decoder)
    (v : View Bytes State (Outcome × Bool)) : 0 ≤ fbV labels D v ∧ fbV labels D v ≤ 1 := by
  unfold fbV; split <;> norm_num

/-- The staged first-bad mean is the lazy mean of the erased run of `fbV`. -/
theorem staged_fb_eq {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) {m : Nat} (labels : Fin m → State)
    (cur : Table Bytes State) :
    lazyMean (Round104.materialize (genN tape C D)) cur
      (fun r => if terminalFirstBadN labels D r.2 then (1 : ℚ) else 0) =
    lazyMean (erase (genN tape C D)) cur (fbV labels D) := by
  apply Round179.cached_eval_transport
  intro H
  rw [Round104.materialize_eval, ← run_projection (complete cur H) (genN tape C D)]
  rfl

theorem finY_bounds (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (F : View Bytes State (Outcome × Bool) → ℚ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1) :
    ∀ y cur, finY tape D F y cur ≤ 1 := by
  intro y cur
  exact (AspisRR.LazyContext.bounds _ _ _ (fun r => hF _)).2

/-- The chain comparison, at any table `cur` with no entry at a node address. -/
theorem erase_le_chain (tape : Nat → State) {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (cur : Table Bytes State)
    (F : View Bytes State (Outcome × Bool) → ℚ) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1) :
    lazyMean (erase (genN tape C D)) cur F ≤
      lazyH TT cur 0 (midY tape) (addrY tape) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) cur (finY tape D F) +
      lazyH TT cur 1 (midY tape) (addrY tape) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) cur (fun _ _ => 0) := by
  rw [genN_chain]
  exact lazyG_le_split TT cur _ _ _ n _ _ _ (finY_bounds tape D F hF)

/-- The fresh chain is the sampled chain at a table without node entries. -/
theorem fresh_chain_sampled (tape : Nat → State) {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (cur : Table Bytes State)
    (noParents : ∀ l r, cur (Fixed.nodeAddress l r) = none)
    (F : View Bytes State (Outcome × Bool) → ℚ) :
    lazyH TT cur 0 (midY tape) (addrY tape) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) cur (finY tape D F) =
      sampH TT cur 0 (midY tape) (addrY tape) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) cur (finY tape D F) :=
  chain_lawH TT cur 0 noParents _ _ _ n _ cur _ (fun _ _ h => h)

/-- Staged first-bad mean at most the sampled fresh chain plus the non-fresh chain. -/
theorem staged_fb_le_split {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (labels : Fin (Bc n) → State) :
    lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
      (fun r => if terminalFirstBadN labels D r.2 then (1 : ℚ) else 0) ≤
    sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (finY (tapeOf τ) D (fbV labels D)) +
    lazyH TT (stagedTau τ labels) 1 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (fun _ _ => 0) := by
  rw [staged_fb_eq, ← fresh_chain_sampled _ C D _ (staged_noParents τ labels)]
  exact erase_le_chain _ C D _ _ (fbV_bounds labels D)

#print axioms staged_noParents
#print axioms staged_fb_eq
#print axioms erase_le_chain
#print axioms fresh_chain_sampled
#print axioms staged_fb_le_split
end AspisRR.Round203
end
