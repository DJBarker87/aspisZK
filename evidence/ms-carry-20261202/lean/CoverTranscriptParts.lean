import CoverNativePrefix
import CoverReplayParts

/-! All squeeze/advance bytes, semantic start and the first two absorb rows
are native addresses. The remaining transcript obligations are payload reads
and opening start; this is an exact reduction, not their discharge. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] ComposeP.addresses readSet guarded33 treeCode PModel.offset

/-- Three received answers can end a semantic step at any prescribed state. -/
theorem step_state_path (x : AspisRR.Public) (s v : State) (row : Nat)
    (tag : Fin 256) (payload : Bytes) :
    ∃ out, PPath (stepCode3 x s row tag payload) 3 out ∧ out.state = v := by
  let out : Semantic.Step := ⟨v,Semantic.sample 0,
    [answeredQuery (.semantic s row tag payload) 0,answeredQuery (.challenge 0) 0,
      answeredQuery (.advance 0) v]⟩
  exact ⟨out,PPath.ask _ _ 0 (PPath.ask _ _ 0 (PPath.ask _ _ v (PPath.done out))),rfl⟩

/-- A step's first ask, at an explicit remaining budget. -/
theorem step_absorb_mem (x : AspisRR.Public) (v : State) (row : Nat)
    (tag : Fin 256) (payload : Bytes) (n : Nat) :
    frameAddress x (.semantic v row tag payload) ∈
      ComposeP.addresses (n+1) (stepCode3 x v row tag payload) := by
  have head {O : Type} (q : Bytes) (k : State → Program Bytes State O) :
      q ∈ ComposeP.addresses (n+1) (.ask q k) := by
    have h := readSet_head n ((0,.statement,0),q) (fun v => mark33 0 .statement (k v) 0)
    simpa only [readSet,erase33,erase_mark33] using h
  exact head _ _

/-- Both initial empty-payload rows precede helper validation. -/
theorem initial_absorb_mem (x : AspisRR.Public) (a : Nat) (c : Coins) (store : Store)
    (ready : Ready) (v : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (row : Nat) (hrow : row ≤ 1) :
    frameAddress x (.semantic v row 0 []) ∈
      ComposeP.addresses 4 (semanticCode x a c store ready v prior helper pad enc mask) := by
  interval_cases row
  · unfold semanticCode
    apply byte_bind_left
    exact step_absorb_mem x v 0 0 [] 3
  · unfold semanticCode
    obtain ⟨out,hout,hstate⟩ := step_state_path x v v 0 0 []
    apply byte_bind_cont hout _ 1
    apply byte_bind_left
    rw [hstate]
    exact step_absorb_mem x v 1 0 [] 0

/-- The two initial semantic absorb addresses for every running state. -/
theorem initial_absorb_addresses_of_entry {C D : Type} (s : CallInputs21 C D)
    (store : Store) (hpre : publicPrecheck21 s = true)
    (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : V1Close.publicEntry (V1Close.pubView s store) pc)
    (v : State) (row : Nat) (hrow : row ≤ 1) :
    frameAddress s.publicInput (.semantic v row 0 []) ∈ AD57 s store := by
  obtain ⟨L,r,ready,path,ha,bound⟩ := accepted_prelude_path s store guard pc entry
  apply prefix_mem_AD s store pc _ (L+((PModel.offset 18 19+1)+4))
  · rw [height18_count36s]
    omega
  · apply after_prelude_subset (withCoins50 s pc) store hpre L _ r path
    unfold afterPrelude314m
    dsimp only
    rw [ha]
    obtain ⟨tree,htree,hstate⟩ := tree_lastState_path s.publicInput _ 18 v
    apply byte_bind_cont htree
    apply byte_bind_left
    rw [hstate]
    exact initial_absorb_mem s.publicInput _ _ _ _ v _ _ _ _ _ row hrow

/-- Payload-only residual for the transcript. All challenge/advance entries,
including the opening scanner's pairs, use the already covered byte grammar. -/
theorem transcript_cover_of_absorbs {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : V1Close.publicEntry (V1Close.pubView s store) pc)
    (g : GamePublication)
    (sem : ∀ r, 2 ≤ r → r < 27 →
      frameAddress s.publicInput (.semantic (g.answer10 (3*r)) r
        (semanticPayload10 g r).1 (semanticPayload10 g r).2) ∈ AD57 s store)
    (start : (OpeningFrame5.start 2 (g.answer10 81)).address ∈ AD57 s store)
    (opening : ∀ r, 27 ≤ r → r < 31 →
      (OpeningFrame5.absorb (openingRow10 g r).before r (g.payload10 r)).address ∈ AD57 s store)
    (scanner : (OpeningFrame5.absorb (scanner10 g).before 31 (scanner10 g).payload).address ∈ AD57 s store)
    (rho : (OpeningFrame5.absorb (rhoRow10 g).before 32 []).address ∈ AD57 s store) :
    ∀ z ∈ transcriptReads10 s.publicInput g, z.1 ∈ AD57 s store := by
  have pair (p : Pair5) : ∀ z ∈ p.reads, z.1 ∈ AD57 s store := by
    intro z hz
    simp only [Pair5.reads,List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl
    · exact (challenge_advance_addresses_of_entry s store hpre guard pc entry p.before).1
    · exact (challenge_advance_addresses_of_entry s store hpre guard pc entry p.before).2
  have block (b : Block5)
      (hb : (OpeningFrame5.absorb b.before b.row b.payload).address ∈ AD57 s store) :
      ∀ z ∈ b.reads, z.1 ∈ AD57 s store := by
    intro z hz
    simp only [Block5.reads,List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hb
    · exact (challenge_advance_addresses_of_entry s store hpre guard pc entry b.absorbed).1
    · exact (challenge_advance_addresses_of_entry s store hpre guard pc entry b.absorbed).2
  have semantic (r : Nat) (hr : r < 27) :
      ∀ z ∈ (semanticRow10 g r).reads s.publicInput, z.1 ∈ AD57 s store := by
    intro z hz
    simp only [Row4.reads,List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · dsimp only [semanticRow10]
      by_cases h : r ≤ 1
      · have payload : semanticPayload10 g r = (0,[]) := by
          unfold semanticPayload10
          split_ifs <;> simp_all <;> omega
        rw [payload]
        exact initial_absorb_addresses_of_entry s store hpre guard pc entry _ r h
      · exact sem r (by omega) hr
    · exact (challenge_advance_addresses_of_entry s store hpre guard pc entry _).1
    · exact (challenge_advance_addresses_of_entry s store hpre guard pc entry _).2
  intro z hz
  simp only [transcriptReads10,List.mem_append,List.mem_singleton] at hz
  rcases hz with ((((hz | hz) | hz) | hz) | hz) | hz
  · rw [hz]
    exact start_addresses_of_entry s store hpre guard pc entry _
  · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp hz
    exact semantic r (List.mem_range.mp hr) z hz
  · rw [hz]
    exact start
  · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hr
    simp only [Nat.one_mul] at he
    exact block (openingRow10 g r) (opening r (by omega) (by omega)) z hz
  · simp only [QueryReceipt5.reads,List.mem_cons] at hz
    rcases hz with hz | hz
    · rw [hz]
      exact scanner
    · obtain ⟨p,_,hz⟩ := List.mem_flatMap.mp hz
      exact pair p z hz
  · exact block (rhoRow10 g) rho z hz

end ManySpend.Cover
end
#print axioms ManySpend.Cover.step_state_path
#print axioms ManySpend.Cover.initial_absorb_mem
#print axioms ManySpend.Cover.initial_absorb_addresses_of_entry
#print axioms ManySpend.Cover.transcript_cover_of_absorbs

#print axioms ManySpend.Cover.step_absorb_mem
