import Correspondence15

noncomputable section
namespace V2.ClientProof.Rollback8
open Sound.RO Sound.RO.Exchange Refine Coupling.Settlement Coupling.History
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open Campaign.Meter Coupling.Twelve Coupling.Fourteen Coupling.Fifteen.Pool MultiRho3
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## COUPLING15 Obligation 3: Runtime Reads and Rollback Budget Accounting

`V2.Coupling.Fifteen.Pool.replayRows` proves that `m` combined committed spends and
rolled-back spend invocations add at most `1373 * m` shared oracle reads.
Below we show that for `m ≤ nMax = 2^20`, combining `1373 * m` Pool/rollback reads with
any external client/wallet budget `Q_ext ≤ 2^96 + (2^28 - 4) * nMax` stays strictly within
`Coupling.Twelve.rMax = 2^96 + 1369 * nMax + 2^28 * nMax`. -/

theorem runtime_reads_within_rMax (Q_ext m : ℕ)
    (hm : m ≤ nMax)
    (hq : Q_ext ≤ 2 ^ 96 + (2 ^ 28 - 4) * nMax) :
    Q_ext + 1373 * m ≤ rMax := by
  unfold rMax
  have h1 : 1373 * m ≤ 1373 * nMax := Nat.mul_le_mul_left 1373 hm
  omega

/-- Combined Pool-journal and budget theorem: any runtime journal of `m ≤ nMax` committed
spends and rolled-back invocations extends a consistent trace of length
`Q_ext ≤ 2^96 + (2^28 - 4) * nMax` to a consistent trace whose total length stays within `rMax`. -/
theorem replayRows_within_rMax
    (H : MultiRho3.Hash)
    (sha : SHA (Coupling.block ∘ H))
    (spec : agrees H)
    {p sys : PK} {v : Vault}
    {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
    {s t : Funds5P.State} {es : List Funds10.Event}
    {rs : Reads} {m : ℕ}
    (run : Rows p sys v cb cl s t es rs m)
    (io : supplied rs)
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (z : Trace) (ok : Consistent (Coupling.block ∘ H) z)
    (hm : m ≤ nMax)
    (hz : z.length ≤ 2 ^ 96 + (2 ^ 28 - 4) * nMax) :
    FundsW24 p v s t es ∧
    Consistent (Coupling.block ∘ H) (log rs ++ z) ∧
    (log rs ++ z).length ≤ rMax := by
  obtain ⟨funds, _, _, _, _, _, _, _, _, hcon, hlen⟩ :=
    replayRows H sha spec run io sdk z ok
  exact ⟨funds, hcon, le_trans hlen (runtime_reads_within_rMax z.length m hm hz)⟩

#print axioms runtime_reads_within_rMax
#print axioms replayRows_within_rMax
end V2.ClientProof.Rollback8
