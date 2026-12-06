import BridgeBodies

/- Authored oracle-program combinators; no emitted file is modified. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge

/-- Ask every address, including repetitions, retaining the received answers. -/
def askAll {O : Type} : List Bytes → (List State → Program Bytes State O) →
    Program Bytes State O
  | [], k => k []
  | a :: rest, k => .ask a (fun v => askAll rest (fun vs => k (v :: vs)))

theorem askAll_eval {O : Type} (H : Bytes → State) (addresses : List Bytes)
    (k : List State → Program Bytes State O) :
    eval H (askAll addresses k) =
      let tail := eval H (k (addresses.map H))
      (addresses.map (fun a => (a,H a)) ++ tail.1,tail.2) := by
  induction addresses generalizing k with
  | nil => simp [askAll]
  | cons a rest ih => simp [askAll,eval,ih]

/-- The source-width boundary is part of the encoder's output type. -/
abbrev Payload480 := {p : Bytes // p.length = 480}
abbrev Encoder480 := Witness → MaskWords → List Nat → Nat → Payload480

def eraseEncoder (enc : Encoder480) : Encoder := fun w m ds i => (enc w m ds i).1

theorem material_widths (H : Hash) (enc : Encoder480) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) (r : Ready)
    (accepted : (material H (eraseEncoder enc) w c s store).outcome = .Accepted r) :
    ∀ i, (r.payload i).length = 480 := by
  obtain ⟨ms,ds,_,_,payload,_,_⟩ := material_readback H (eraseEncoder enc) w c s store r accepted
  intro i
  rw [payload]
  exact (enc w ⟨ms⟩ ds i).2

theorem prelude_widths (st : Statement) (w : Witness) (coins : Coins) (H : Hash)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    C1Widths (prelude st w coins H (eraseEncoder enc) available store) := by
  intro r accepted i _
  unfold prelude at accepted
  split at accepted
  · contradiction
  · dsimp only at accepted
    split at accepted
    · contradiction
    · exact material_widths H enc w _ _ _ r accepted i

/-- Width and public-operand obligations of the existing frame census are now
facts of the typed encoder and actual prelude; SourcePublic is still explicit. -/
theorem typed_prefix_frames (st : Statement) (pub : AspisRR.Round84.SourcePublic st.pub)
    (w : Witness) (coins : Coins) (H : Hash) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) (attempt : Nat) :
    PrefixFrames st.pub (joinedReads st.pub H
      (runAttempt st w coins H (eraseEncoder enc) available store attempt)) :=
  actual_prefix_frames st pub w coins H (eraseEncoder enc) available store attempt
    (prelude_widths st w coins H enc available store)

#print axioms askAll_eval
#print axioms material_widths
#print axioms prelude_widths
#print axioms typed_prefix_frames
end PVSim.Causal
end
