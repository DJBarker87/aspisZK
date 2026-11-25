import AspisPrivacyCertificate63_64w7

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The explicit nonce values are distinct. -/
theorem collision_nonces_ne64 : word36s 1 ≠ word36s 2 := by
  intro same_added
  have byte := congrFun same_added 0
  norm_num [word36s] at byte

/-- The candidate's complete ORIGINAL native call has ten physical reads and
three receipt tags. ADDED inputs are public admission and the two actual
fill-zero availability bits. No tape or class equality is assumed here. -/
theorem native_collision_call64 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    let s := withCoins50 s0 collisionCoins64
    let r := eval (collisionHash64 s0.publicInput) (honestCallGuarded21 s [])
    r.1.length = 10 ∧ r.2.outcome = .terminal .entropyZero ∧
      r.2.attempts.map (fun a => pathClass21 a.result.outcome) =
        [.inl .maskExhausted,.inl .maskExhausted,.inr (.inl .entropyZero)] := by
  let s := withCoins50 s0 collisionCoins64
  let H := collisionHash64 s0.publicInput
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have e0 := collisionCoins_entropy64 (s0.data 0).available 0 (Or.inl rfl) available0_added
  have e1 := collisionCoins_entropy64 (s0.data 1).available 1 (Or.inr rfl) available1_added
  have p0 := collisionPrelude64 ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    (s.data 0).encoder (s.data 0).available [] (word36s 1) guard e0 (Or.inl rfl) (by simp)
  have p1 := collisionPrelude64 ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
    (s.data 1).encoder (s.data 1).available [(word36s 7,word36s 1)] (word36s 2) guard e1
    (Or.inr rfl) (by simpa using collision_nonces_ne64)
  change eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
    (s.data 0).encoder (s.data 0).available []) =
    (reads H (collisionFrames64 s.publicInput s.variant (word36s 1)),
    ⟨.Rejected .maskExhausted,[(word36s 7,word36s 1)],collisionFrames64 s.publicInput s.variant (word36s 1)⟩) at p0
  change eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
    (s.data 1).encoder (s.data 1).available [(word36s 7,word36s 1)]) =
    (reads H (collisionFrames64 s.publicInput s.variant (word36s 2)),
    ⟨.Rejected .maskExhausted,[(word36s 7,word36s 1),(word36s 7,word36s 2)],collisionFrames64 s.publicInput s.variant (word36s 2)⟩) at p1
  have z : ¬nonzero zero := by simp [nonzero,zero]
  have e2 : getSecrets (s.data 2).coins (s.data 2).available = .error false := by
    simp only [s,withCoins50,coinsOf50,collisionCoins64,getSecrets,Fin.val_mk,
      dif_pos (show 2 < 8 by decide),show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,ite_false,z]
  have hp0 : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 []) s.publicInput)).2.outcome = .Rejected .maskExhausted := by
    change (eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins
      (s.data 0).encoder (s.data 0).available [])).2.outcome = _
    rw [p0]
  have hp1 : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 1
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 []) s.publicInput)).2.store) s.publicInput)).2.outcome = .Rejected .maskExhausted := by
    change (eval H (preludeCode ⟨s.publicInput,s.variant⟩ (s.data 1).witness (s.data 1).coins
      (s.data 1).encoder (s.data 1).available (eval H (preludeCode ⟨s.publicInput,s.variant⟩
      (s.data 0).witness (s.data 0).coins (s.data 0).encoder (s.data 0).available [])).2.store)).2.outcome = _
    rw [p0,p1]
  have call := call_eval_two_masks64 H s 5 0 [] hp0 hp1 e2
  simp only [preludeProgram14m,attemptData7,backbone21] at call
  rw [p0,p1] at call
  have admitted : publicPrecheck21 s = true := precheck_added
  change (eval H (honestCallGuarded21 s [])).1.length = 10 ∧
    (eval H (honestCallGuarded21 s [])).2.outcome = .terminal .entropyZero ∧
    (eval H (honestCallGuarded21 s [])).2.attempts.map (fun a => pathClass21 a.result.outcome) = _
  simp only [honestCallGuarded21,admitted,ite_true,honestCall21,call]
  simp only [reads,collisionFrames64,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.map_cons,List.map_nil,pathClass21]
  decide

#print axioms collision_nonces_ne64
#print axioms native_collision_call64
end PTOP.AspisPrivacyCertificate62
