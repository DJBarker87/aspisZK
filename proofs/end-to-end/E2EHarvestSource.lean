import E2EHarvestPayload
import E2EHarvestAll

/-! Read ordered values before executing the original search. The program
takes the master transaction suffix and witness selector. Projection of the
transaction data and generation of the witness selector are separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestCache
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.UtxoConservation AspisE2E.HarvestTransport AspisE2E.LeafTreeCore
open AspisE2E.PoolLedgerRefinement AspisE2E.PoolLedgerRefinement.PortS
open AspisE2E.F16BoundCorollary.PortS AspisE2E.PortH
open AspisE2E.PortH.G1.ZeroRecovery (hashNote)
open AspisE2E.PortH.G1.ReadProjectedLeaves (readList readList_spec)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

def onValues (xs : List LedgerEvent) (w : Select) (values : List (Fin 8 × DigestM31)) :
    Prog Evidence :=
  let p := bind (visit (dep hashNote) (xs.flatMap deposits)) fun _ =>
    bind (visit compress (xs.flatMap outputs)) fun _ =>
      bind (visit witnessProg (xs.flatMap (witnesses w))) fun _ => fromValues values
  bind (finder p) fun nodes =>
    bind (labelledSearch xs w) fun rest => .done (nodes, rest)

theorem onValues_eq {xs ys : List LedgerEvent} (w : Select)
    (es : List InsertedLeafEvent) (same : strip xs = strip ys) :
    onValues xs w (es.reverse.map valueOf) = allSearch ys w es := by
  have eq {X : Type} (f : LedgerEvent → List X) (skip : ∀ ll, f (.checkpoint ll) = []) :
      xs.flatMap f = ys.flatMap f := by
    rw [ignore_checkpoint xs f skip, ignore_checkpoint ys f skip, same]
  unfold onValues
  rw [fromValues_exact, eq deposits (fun _ => rfl), eq outputs (fun _ => rfl),
    eq (witnesses w) (fun _ => rfl)]
  have label : labelledSearch xs w = labelledSearch ys w := by unfold labelledSearch; rw [same]
  rw [label]
  rfl

variable {pool master : solana_pubkey.Pubkey} {mb : Array U8 32#usize}
def fromSuffix (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) (w : Select) : Prog Evidence :=
  bind (readList compress (selectedEvents pool master mb (committedRoots ts)))
    (onValues (projectTxSeq pool master mb (fun _ _ => []) ts) w)

theorem suffix_exact {sp : TerminalSpec} {ts : List ObservedTransaction13}
    {es : List InsertedLeafEvent} (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (order : InOrder sp pool master mb (committedRoots ts) es) (table : Table) (w : Select) :
    let a := runP (fromSuffix pool master mb ts w)
    let b := runP (allSearch (projectTxSeq pool master mb table ts) w es)
    a.1.length ≤ 4 * billed pool master ts + b.1.length ∧ a.2 = b.2 := by
  have hle : es.length ≤ billed pool master ts := by
    have he := List.Forall₂.length_eq order
    rw [List.length_reverse] at he
    rw [← he]
    unfold billed
    have sub : ∀ rs : List Execution21, (rs.filter (inserts pool master)).length ≤
        (rs.filter (owned pool master)).length := by
      intro rs
      induction rs with
      | nil => exact Nat.le_refl _
      | cons r rs ih =>
        cases h : owned pool master r
        · simpa [List.filter_cons, inserts, h] using ih
        · rw [List.filter_cons, List.filter_cons, if_pos h, List.length_cons]
          split
          · exact Nat.succ_le_succ ih
          · exact Nat.le.step ih
    exact sub _
  obtain ⟨hv, _, hc⟩ := readList_spec compress (fun p => (compress_spec p).1)
    (fun p => (compress_spec p).2.1) (selectedEvents pool master mb (committedRoots ts))
  rw [selected_values hChunks order] at hv hc
  rw [List.length_map, List.length_reverse] at hc
  have eq := onValues_eq w es (strip_project pool master mb (fun _ _ => []) table ts)
  simp only [runP, fromSuffix, eval_bind, hv, eq, List.length_append, and_true]
  exact Nat.add_le_add_right (hc.trans (Nat.mul_le_mul_left 4 hle)) _

#print axioms onValues_eq
#print axioms suffix_exact
end AspisE2E.HarvestCache
