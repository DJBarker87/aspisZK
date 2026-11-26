import AspisPrivacyCertificate63_65ad

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

inductive SecretRole65 where
  | nonce | root | saltSeed

def roleField65 : SecretRole65 → Fin 16 → CoinField50
  | .nonce, _ => .nonce
  | .root, i => .root i
  | .saltSeed, i => .saltSeed i

def roleValue65 (sec : Secrets) : SecretRole65 → State
  | .nonce => sec.nonce
  | .root => sec.root
  | .saltSeed => sec.saltSeed

/-- The constructor, rather than equality of State values, fixes the role. -/
def frameCoinRole65 : ExtraFrame → Option SecretRole65
  | .precommit _ _ _ _ | .attemptBinding _ _ _ => some .nonce
  | .maskSeed _ _ _ _ | .sourceSeed _ _ _ _ => some .root
  | .salt _ _ _ _ _ => some .saltSeed
  | _ => none

/-- An actual prelude read with a role and exact entropy-fill source.
No coordinate is admitted only because it equals another operand. -/
def PreludeCoinRead65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (a : Bytes) (w : State) (cn : CoinCoord50) : Prop :=
  ∃ target sec f role i,
    Reached35 H s 8 0 store cn.1.val target ∧
    getSecrets (s.data cn.1.val).coins (s.data cn.1.val).available = .ok sec ∧
    secretFill65 (s.data cn.1.val).coins (s.data cn.1.val).available = some i ∧
    f ∈ (prelude ⟨s.publicInput,(attemptData7 (backbone21 s).data cn.1.val target).variant⟩
      (attemptData7 (backbone21 s).data cn.1.val target).witness
      (attemptData7 (backbone21 s).data cn.1.val target).coins
      H
      (eraseEncoder (attemptData7 (backbone21 s).data cn.1.val target).encoder)
      (attemptData7 (backbone21 s).data cn.1.val target).available
      (attemptData7 (backbone21 s).data cn.1.val target).store).trace ∧
    f.address = a ∧ frameCoinRole65 f = some role ∧
    cn.2 = roleField65 role i ∧ w = roleValue65 sec role

/-- Pure coordinate projection of an address-specific role witness. -/
theorem prelude_coin_live65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (a : Bytes) (w : State) (cn : CoinCoord50)
    (source_added : PreludeCoinRead65 H s store a w cn) :
    LiveCoinValue65 H s store w cn := by
  obtain ⟨target,sec,f,role,i,reached,success,fill,_,_,_,field,value⟩ := source_added
  refine ⟨target,sec,reached,success,?_⟩
  cases role <;> simp only [roleField65] at field <;> simp only [field]
  · exact value
  · exact ⟨fill,value⟩
  · exact ⟨fill,value⟩

#print axioms prelude_coin_live65
end PTOP.AspisPrivacyCertificate62
