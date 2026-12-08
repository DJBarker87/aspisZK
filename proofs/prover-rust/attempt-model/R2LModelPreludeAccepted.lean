import R2LModelPrelude

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Model
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin

/-! ## Model-side Phases 1–4 accepted (`preludeProgram14m_accepted`)

Uses `reads H (saltTrace H ctx sec.saltSeed 0x71)` / `0xf1` directly (equated with
`(eval H (saltsCode ... (List.range (2 ^ 18)))).1` by `reads_saltTrace_eq` in `R2LModelPrelude`)
so the kernel never reduces `saltsCode` on `List.range (2 ^ 18)`. -/

private theorem reads_append' (H : Hash) (xs ys : Trace) :
    reads H (xs ++ ys) = reads H xs ++ reads H ys := by
  simp only [reads, List.map_append]

/-- Phases 1–4 accepted (reads): `preludeProgram14m` reads
`Phase1 ++ Phase2 ++ Phase3 ++ saltTrace 0x71 ++ saltTrace 0xf1`. -/
theorem preludeProgram14m_accepted_reads {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ms ds : List Nat)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns)
    (hm : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          let sf := sourceFrame ctx sec.root
          let af := bindingFrame ctx
          let df := ExtraFrame.dSeed (answer H af) (answer H sf)
          (stream H true (answer H df) 4096 initial).value = some ds) :
    let d := modelAttemptData s k store
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    (eval H (preludeProgram14m d s.publicInput)).1 =
      modelPhase1Reads s.publicInput s.variant H sec.nonce ++
        modelPhase2Reads H ctx sec.root ++
        modelPhase3Reads H ctx sec.root ++
        reads H (saltTrace H ctx sec.saltSeed 0x71) ++
        reads H (saltTrace H ctx sec.saltSeed 0xf1) := by
  dsimp only at hm hd ⊢
  unfold preludeProgram14m
  rw [preludeCode_eval]
  dsimp only
  unfold prelude
  have hvar : (modelAttemptData s k store).variant = s.variant := rfl
  have hst : (modelAttemptData s k store).store = store := rfl
  rw [hsec, hvar, hst]
  dsimp only
  rw [hres]
  dsimp only
  rw [material_events]
  dsimp only
  rw [hm]
  dsimp only
  rw [hd]
  dsimp only
  rw [reads_append', reads_append', reads_append', reads_append', reads_append']
  unfold modelPhase1Reads modelPhase2Reads modelPhase3Reads
  rw [reads_append']
  simp only [List.append_assoc]

/-- Phases 1–4 accepted (outcome & store): `preludeProgram14m` hands on `ready` and `store1 = ns`. -/
theorem preludeProgram14m_accepted_outcome {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ms ds : List Nat)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns)
    (hm : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          let sf := sourceFrame ctx sec.root
          let af := bindingFrame ctx
          let df := ExtraFrame.dSeed (answer H af) (answer H sf)
          (stream H true (answer H df) 4096 initial).value = some ds) :
    let d := modelAttemptData s k store
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let ready : Ready := finiteReady
      ⟨eraseEncoder d.encoder d.witness ⟨ms⟩ ds,
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)),
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)), ms, ds⟩
    (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
    (eval H (preludeProgram14m d s.publicInput)).2.store = ns := by
  dsimp only at hm hd ⊢
  unfold preludeProgram14m
  rw [preludeCode_eval]
  dsimp only
  unfold prelude
  have hvar : (modelAttemptData s k store).variant = s.variant := rfl
  have hst : (modelAttemptData s k store).store = store := rfl
  rw [hsec, hvar, hst]
  dsimp only
  rw [hres]
  dsimp only
  unfold material
  dsimp only
  rw [hm]
  dsimp only
  rw [hd]
  exact ⟨rfl, rfl⟩

/-- Combined Phases 1–4 accepted theorem. -/
theorem preludeProgram14m_accepted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ms ds : List Nat)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns)
    (hm : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          let sf := sourceFrame ctx sec.root
          let af := bindingFrame ctx
          let df := ExtraFrame.dSeed (answer H af) (answer H sf)
          (stream H true (answer H df) 4096 initial).value = some ds) :
    let d := modelAttemptData s k store
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let ready : Ready := finiteReady
      ⟨eraseEncoder d.encoder d.witness ⟨ms⟩ ds,
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)),
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)), ms, ds⟩
    (eval H (preludeProgram14m d s.publicInput)).1 =
      modelPhase1Reads s.publicInput s.variant H sec.nonce ++
        modelPhase2Reads H ctx sec.root ++
        modelPhase3Reads H ctx sec.root ++
        reads H (saltTrace H ctx sec.saltSeed 0x71) ++
        reads H (saltTrace H ctx sec.saltSeed 0xf1) ∧
    (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
    (eval H (preludeProgram14m d s.publicInput)).2.store = ns :=
  ⟨preludeProgram14m_accepted_reads s H store ns k sec ms ds hsec hres hm hd,
   preludeProgram14m_accepted_outcome s H store ns k sec ms ds hsec hres hm hd⟩

#print axioms preludeProgram14m_accepted_reads
#print axioms preludeProgram14m_accepted_outcome
#print axioms preludeProgram14m_accepted

end PTOP.R2L.Model
end
