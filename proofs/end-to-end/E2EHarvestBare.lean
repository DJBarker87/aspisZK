import E2EHarvestEvery
import E2EHarvestSource
set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestCache
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.UtxoConservation AspisE2E.HarvestTransport AspisE2E.LeafTreeCore
open AspisE2E.PoolLedgerRefinement AspisE2E.PoolLedgerRefinement.PortS
open AspisE2E.F16BoundCorollary.PortS AspisE2E.PortH
open AspisE2E.PortH.G1.ZeroRecovery (hashNote)
open AspisE2E.PortH.G1.ReadProjectedLeaves (readList)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

theorem recover_mono {a b : Log} (sub : a ⊆ b) {pair : Pair × Pair}
    (hit : recover a = some pair) : ∃ q, recover b = some q := by
  obtain ⟨⟨x,y⟩, found, _⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hx,hy,ok⟩ := search_sound _ _ _ _ found
  obtain ⟨u,v,h⟩ := search_complete b b _ _ (sub hx) (sub hy) ok
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨_,h,rfl⟩⟩

def bareValues (xs : List LedgerEvent) (values : List (Fin 8 × DigestM31)) : Prog Unit :=
  bind (visit (dep hashNote) (xs.flatMap deposits)) fun _ =>
    bind (visit compress (xs.flatMap outputs)) fun _ =>
      bind (fromValues values) fun _ => .done ()

def bareSuffix (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) : Prog Unit :=
  bind (readList compress (selectedEvents pool master mb (committedRoots ts)))
    (bareValues (projectTxSeq pool master mb (fun _ _ => []) ts))

theorem bare_transfer (xs : List LedgerEvent) (values : List (Fin 8 × DigestM31))
    (w : Select) (ws : List SpendWitness) (sub : xs.flatMap (witnesses w) ⊆ ws) :
    let a := runP (onValues xs w values)
    let b := runP (bareValues xs values)
    b.1.length ≤ a.1.length ∧
    ∀ log : Log, b.1 ⊆ log → (runP (visit witnessProg ws)).1 ⊆ log →
      ∀ p, a.2.1 = some p → ∃ q, recover log = some q := by
  simp only [runP, onValues, bareValues, eval_bind, finder_exact, eval,
    List.append_nil, List.length_append]
  refine ⟨by omega, ?_⟩
  intro log incl all p hit
  simp only [List.append_subset] at incl
  apply recover_mono _ hit
  simp only [List.append_subset]
  exact ⟨incl.1, incl.2.1, List.Subset.trans (visit_mono witnessProg sub) all, incl.2.2⟩

theorem bare_suffix_transfer (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) (w : Select) (ws : List SpendWitness)
    (sub : ∀ xs : List LedgerEvent, xs.flatMap (witnesses w) ⊆ ws) :
    let a := runP (fromSuffix pool master mb ts w)
    let b := runP (bareSuffix pool master mb ts)
    b.1.length ≤ a.1.length ∧
    ∀ log : Log, b.1 ⊆ log → (runP (visit witnessProg ws)).1 ⊆ log →
      ∀ p, a.2.1 = some p → ∃ q, recover log = some q := by
  let xs := projectTxSeq pool master mb (fun _ _ => []) ts
  let vals := (runP (readList compress (selectedEvents pool master mb (committedRoots ts)))).2
  obtain ⟨cost, transfer⟩ := bare_transfer xs vals w ws (sub xs)
  simp only [runP, fromSuffix, bareSuffix, eval_bind, List.length_append]
  exact ⟨Nat.add_le_add_left cost _, fun log incl => transfer log (List.append_subset.mp incl).2⟩

#print axioms recover_mono
#print axioms bare_suffix_transfer
end AspisE2E.HarvestCache
