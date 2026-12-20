import AspisWXFirstSplit

/-!
# F2HOne — `hOne` of the per-user reduction is a theorem for `witnessAdversaryFirst`

Job f2-restate, 11 December 2026.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`.

The reduction `hRed` (F2WitnessIdeal.sim_hRed) needs "at most one candidate per draw".  For the
witness adversary of the redirect theorem (`witnessAdversaryFirst`, which calls its extractor once,
at the first honest-contact submission), the candidate list of every draw is `candidatesFirst ..`,
whose length is at most one (`AspisWX.candidatesFirst_length_le_one`).  This module states that for
the exact expression `(qeval (pubOracle P d.family) (adv (wview d))).1` read by the witness game, so
that `hOne` of `e2e_redirect_resistance_keyed` is discharged for `cands := fun _ _ ω => (qeval ...).1`.
-/

set_option autoImplicit false

noncomputable section

namespace AspisE2E.F2HOne

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzEvent AspisRR.Indep
open AspisWX

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}

theorem witnessAdversaryFirst_cands_le_one
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q]
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (d : Draw Secrets Q A Seed) :
    ((qeval (pubOracle RP.base d.family)
      (witnessAdversaryFirst RP E V ctx x0 C extract (wview d))).1).length ≤ 1 := by
  have hq : qeval (pubOracle RP.base d.family) (witnessAdversaryFirst RP E V ctx x0 C extract (wview d)) =
      (candidatesFirst RP.base V extract (entries (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal)
        (cTbl (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).1.journal),
       (qeval (pubOracle RP.base d.family)
        (qrunJ RP E (wview d) x0 C ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty)).2) :=
    qeval_bind_done _ _ _
  rw [hq]
  exact candidatesFirst_length_le_one RP.base V extract _ _

/-- The per-tape witness advantage is the mass of the witness win with `handed` and `cands` the two
components of the adversary's evaluated run: the choice of `handed`, `cands` made in
`e2e_redirect_resistance_keyed` (premise `hWit`) is available for every adversary. -/
theorem witnessAdvantageAnyX_unfold
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q]
    (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
    (law : Law (Draw Secrets Q A Seed))
    (adv : WAdversary Ctx Request Public W' Q A Seed) :
    witnessAdvantageAnyX P V Rel law adv =
      law.mass (fun d => WitnessWinAnyX V Rel
        (qeval (pubOracle P d.family) (adv (wview d))).2
        (qeval (pubOracle P d.family) (adv (wview d))).1) := rfl

end AspisE2E.F2HOne

#print axioms AspisE2E.F2HOne.witnessAdversaryFirst_cands_le_one
#print axioms AspisE2E.F2HOne.witnessAdvantageAnyX_unfold
