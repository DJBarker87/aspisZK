import R2LEffectsIndexedHistory

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- Every concrete log has strictly increasing provider indices. Its digest and
nonce fields are read from the source calls, not chosen after observing equality. -/
theorem indexed_run_events {F File Err Kind H : Type}
    (fs : NonceLedgerFs F File Err Kind) (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : H)
    (keys : Array (Array U8 32#usize) 8#usize)
    {index stop : Nat} {initial final : LedgerModelState F Err Kind}
    (run : IndexedLedgerRun fs digest pub hash keys index initial stop final) :
    ∃ events : List (Nat × LedgerModelEvent F Err Kind),
      final.history = initial.history ++ events.map Prod.snd ∧
      events.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ pair ∈ events, index ≤ pair.1 ∧ pair.1 < stop ∧
        ∃ ki : Usize, ki.val = pair.1 ∧ Array.index_usize keys ki = ok pair.2.nonce ∧
          SourceStatementDigest digest pub hash pair.2.digest := by
  induction run with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | @cons index initial middle stop final step tail ih =>
      obtain ⟨events,hist,ordered,members⟩ := ih
      rcases step with same | ⟨ki,nonce,statement,reserved,kiIndex,keyEq,digestEq,step⟩
      · subst middle
        refine ⟨events,hist,ordered,?_⟩
        intro pair member
        obtain ⟨lo,hi,rest⟩ := members pair member
        exact ⟨by omega,hi,rest⟩
      · obtain ⟨out,last,kind,_,_,_,middleEq⟩ := step
        subst middle
        let event : LedgerModelEvent F Err Kind := ⟨statement,nonce,initial.fs,last,out,kind⟩
        refine ⟨(index,event)::events,?_,?_,?_⟩
        · simpa only [ledgerModelAfter,List.map_cons,List.append_assoc,List.singleton_append] using hist
        · rw [List.pairwise_cons]
          exact ⟨fun pair member => by have := (members pair member).1; omega,ordered⟩
        · intro pair member
          rcases List.mem_cons.mp member with eq | mem
          · subst pair
            have bound := (indexed_run_progress fs digest pub hash keys tail).1
            exact ⟨Nat.le_refl _,by dsimp only; omega,ki,kiIndex,keyEq,digestEq⟩
          · obtain ⟨lo,hi,rest⟩ := members pair mem
            exact ⟨by omega,hi,rest⟩

/-- All reservations in a fixed public call use a single source digest, whenever
that digest call returned. Equality of callback results requires no hash law. -/
theorem source_statement_digest_unique {H : Type} (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (hash : H)
    (a b : Array U8 32#usize)
    (ha : SourceStatementDigest digest pub hash a) (hb : SourceStatementDigest digest pub hash b) :
    a = b := by
  obtain ⟨bytesA,publicA,hashA⟩ := ha
  obtain ⟨bytesB,publicB,hashB⟩ := hb
  have same : bytesA = bytesB := by
    rw [publicA] at publicB
    have eq := Result.ok_injective publicB
    cases eq
    rfl
  subst bytesB
  rw [hashA] at hashB
  exact Result.ok_injective hashB

end PTOP.R2L
end
