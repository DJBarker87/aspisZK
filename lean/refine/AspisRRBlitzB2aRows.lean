import AspisRRBlitzB2aQuery
import AspisRRKS115Sampler
import R1QueryContinuation

/-! A generic row-local provenance proof. `seen` is any containing read set.
The constructor schedule is essential: the invalid sampler resets to the IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

def Seen {L : Nat} (H : Addr L → State) (seen : Addr L → Prop) (s : State) : Prop :=
  ∃ a, seen a ∧ H a = s

def Linked {L : Nat} (H : Addr L → State) (seen : Addr L → Prop) (q : Addr L) : Prop :=
  ∃ a, seen a ∧ ∃ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j q.toBytes = some (H a)

def Initial {L : Nat} (x : UnifiedSampler.Public L) (q : Addr L) : Prop :=
  ∃ root, q = PublicInitFrame.addr x.pubBytes x.initFits root

theorem linked_of_seen {L : Nat} (H : Addr L → State) (seen : Addr L → Prop)
    (s : State) (hs : Seen H seen s) (q : Addr L) (j : Fin 5)
    (target : AspisRR.RoundKS60.nodeCTarget j q.toBytes = some s) : Linked H seen q := by
  obtain ⟨a, ha, e⟩ := hs
  exact ⟨a, ha, j, e ▸ target⟩

theorem squeeze_target {M Cv : Type} {L : Nat} (p : Params M Cv L) (s : State) :
    AspisRR.RoundKS60.nodeCTarget 4 (squeezeA p s).toBytes = some s := by
  change BinRawByteCollisionTargets.fixed 0 (squeezeA p s).toBytes = some s
  exact BinRawByteCollisionTargets.prefix_of_take _ s (toBytes_squeezeA p s)

/-- Every read of the paired loop is one of its squeeze/advance addresses.
The induction is on a generic loop length, never on the concrete eight blocks. -/
theorem query_read_cases {M Cv C : Type} {L : Nat} (p : Params M Cv L)
    (H : Addr L → State) (out : List State → List State → C) :
    ∀ n s bs xs q, q ∈ (eval H (QuerySampler.chain p out n s bs xs).toProgram).1.map Prod.fst →
      ∃ k, k < n ∧ (q = squeezeA p (QuerySampler.state p H s k) ∨
        q = advanceA p (QuerySampler.state p H s k)) := by
  intro n
  induction n with
  | zero => intro s bs xs q h; simp [QuerySampler.chain, Sampler.toProgram, eval] at h
  | succ n ih =>
    intro s bs xs q h
    simp only [QuerySampler.chain, Sampler.toProgram, eval, List.map_cons, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨0, by omega, Or.inl rfl⟩
    · exact ⟨0, by omega, Or.inr rfl⟩
    · obtain ⟨k, hk, he⟩ := ih _ _ _ q h
      refine ⟨k+1, by omega, ?_⟩
      rw [QuerySampler.state_succ']
      exact he

/-- One valid non-query row, including initialization and reseeding. Every
non-initial read has an actual oracle-answer predecessor in `seen`, and the
returned state also has such a read. -/
theorem nonquery_row_step {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Addr L → State) (seen : Addr L → Prop)
    (row : Nat) (P : UnifiedSampler.Prefix M Cv L) (m : TranscriptView.Message M)
    (valid : UnifiedSampler.messageValid row m) (notQuery : row ≠ 31)
    (reads : ∀ q ∈ (eval H (UnifiedSampler.samp p hD row P m).toProgram).1.map Prod.fst, seen q)
    (incoming : row ≠ 0 → Seen H seen (UnifiedSampler.stateOf p P)) :
    (∀ q ∈ (eval H (UnifiedSampler.samp p hD row P m).toProgram).1.map Prod.fst,
      Initial P.statement q ∨ Linked H seen q) ∧
      Seen H seen (eval H (UnifiedSampler.samp p hD row P m).toProgram).2.2 := by
  cases row with
  | zero =>
    cases m with
    | payload m => contradiction
    | initial root =>
      let a := PublicInitFrame.addr P.statement.pubBytes P.statement.initFits root
      let b := PublicInitFrame.row0 p hD (H a)
      let sq := squeezeA p (H b)
      let ad := advanceA p (H b)
      have ha : seen a := reads a (by simp [UnifiedSampler.row_zero, DuplexSamplers.initial_eval, a])
      have hb : seen b := reads b (by simp [UnifiedSampler.row_zero, DuplexSamplers.initial_eval, a, b])
      have had : seen ad := reads ad (by simp [UnifiedSampler.row_zero, DuplexSamplers.initial_eval, a, b, ad])
      constructor
      · intro q hq
        change q ∈ [a, b, sq, ad] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨root, rfl⟩
        · exact Or.inr (linked_of_seen H seen _ ⟨a, ha, rfl⟩ _ 4
            (AspisRR.RoundKS112.absorb_target p _ 160 PublicInitFrame.emptyRecord hD))
        · exact Or.inr (linked_of_seen H seen _ ⟨b, hb, rfl⟩ _ 4 (squeeze_target p _))
        · exact Or.inr (linked_of_seen H seen _ ⟨b, hb, rfl⟩ _ 4 (AspisRR.RoundKS112.advance_target p _))
      · exact ⟨ad, had, rfl⟩
  | succ row =>
    cases m with
    | initial root => contradiction
    | payload msg =>
      let a := UnifiedSampler.absorb p (row+1) P msg
      let ad := advanceA p (H a)
      have first : Linked H seen a := linked_of_seen H seen _ (incoming (by omega)) _ 4
        (AspisRR.RoundKS112.absorb_target p _ _ _ _)
      by_cases reseed : row+1 = 26
      · have e : row = 25 := by omega
        subst row
        let re : Addr L := OpeningReseedFrame.addr P.statement.tag
          (by have := P.statement.initFits; omega) (H ad)
        have ha : seen a := reads a (by simp [UnifiedSampler.row_reseed, DuplexSamplers.reseeded_eval, a])
        have had : seen ad := reads ad (by simp [UnifiedSampler.row_reseed, DuplexSamplers.reseeded_eval, a, ad])
        have hre : seen re := reads re (by simp [UnifiedSampler.row_reseed, DuplexSamplers.reseeded_eval, a, ad, re])
        constructor
        · intro q hq
          change q ∈ [a, squeezeA p (H a), ad, re] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact Or.inr first
          · exact Or.inr (linked_of_seen H seen _ ⟨a, ha, rfl⟩ _ 4 (squeeze_target p _))
          · exact Or.inr (linked_of_seen H seen _ ⟨a, ha, rfl⟩ _ 4 (AspisRR.RoundKS112.advance_target p _))
          · exact Or.inr (linked_of_seen H seen _ ⟨ad, had, rfl⟩ _ 2 (AspisRR.RoundKS112.reseed_target _ _ _))
        · exact ⟨re, hre, rfl⟩
      · rw [UnifiedSampler.row_ordinary p hD (row+1) (by omega) reseed notQuery] at reads ⊢
        have ha : seen a := reads a (by simp [DuplexSamplers.plain_eval, a])
        have had : seen ad := reads ad (by simp [DuplexSamplers.plain_eval, a, ad])
        constructor
        · intro q hq
          change q ∈ [a, squeezeA p (H a), ad] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact Or.inr first
          · exact Or.inr (linked_of_seen H seen _ ⟨a, ha, rfl⟩ _ 4 (squeeze_target p _))
          · exact Or.inr (linked_of_seen H seen _ ⟨a, ha, rfl⟩ _ 4 (AspisRR.RoundKS112.advance_target p _))
        · exact ⟨ad, had, rfl⟩

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.linked_of_seen
#print axioms AspisRR.BlitzB2a.linked_of_seen
#check AspisRR.BlitzB2a.squeeze_target
#print axioms AspisRR.BlitzB2a.squeeze_target
#check AspisRR.BlitzB2a.query_read_cases
#print axioms AspisRR.BlitzB2a.query_read_cases
#check AspisRR.BlitzB2a.nonquery_row_step
#print axioms AspisRR.BlitzB2a.nonquery_row_step
