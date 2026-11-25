import AspisPrivacyCertificate63_64w4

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

/-- Two entered nonces and a zero nonce on every later attempt. All values
are mathematical witness data; no keys or accounts are created. -/
def collisionCoins64 : PC50 := fun cn =>
  match cn.2 with
  | .nonce => if cn.1.val = 0 then word36s 1 else if cn.1.val = 1 then word36s 2 else zero
  | .root _ => word36s 3
  | .saltSeed _ => word36s 4

def collisionMaskFrame64 (nonce : State) : ExtraFrame :=
  .maskSeed rejectBlock64 (word36s 7) nonce (word36s 3)

/-- Both mask seeds coincide, while all expansion answers reject. -/
def collisionHash64 (x : AspisRR.Public) : Hash := fun a =>
  if a = x.pubBytes then word36s 7 else
  if a = (collisionMaskFrame64 (word36s 1)).address ∨
      a = (collisionMaskFrame64 (word36s 2)).address then word36s 5 else rejectBlock64

/-- Every native hash binding needed for the two refused attempts. ADDED
 guard_added names the original public shape check. -/
theorem collisionHash_values64 (x : AspisRR.Public) (variant : Fin 256)
    (guard_added : sourcePublicCheck x = true) :
    collisionHash64 x x.pubBytes = word36s 7 ∧
    (∀ n, collisionHash64 x (ExtraFrame.precommit x.pubBytes variant (word36s 7) n).address = rejectBlock64) ∧
    collisionHash64 x (collisionMaskFrame64 (word36s 1)).address = word36s 5 ∧
    collisionHash64 x (collisionMaskFrame64 (word36s 2)).address = word36s 5 ∧
    ∀ seed i, collisionHash64 x (ExtraFrame.expand false seed i).address = rejectBlock64 := by
  have sep (ka kb : Kind35) (a b : Bytes) (ha : Shape35 x.pubBytes.length ka a)
      (hb : Shape35 x.pubBytes.length kb b) (ne : ka ≠ kb) : a ≠ b :=
    different_kinds35 _ (public_guard35 x guard_added).1 ka kb a b ha hb ne
  have st := extra_shape35 x guard_added (.statement x.pubBytes) rfl
  have m0 := extra_shape35 x guard_added (collisionMaskFrame64 (word36s 1)) trivial
  have m1 := extra_shape35 x guard_added (collisionMaskFrame64 (word36s 2)) trivial
  have ms0 : (collisionMaskFrame64 (word36s 1)).address ≠ x.pubBytes := sep .maskSeed .statement _ _ m0 st (by decide)
  have ms1 : (collisionMaskFrame64 (word36s 2)).address ≠ x.pubBytes := sep .maskSeed .statement _ _ m1 st (by decide)
  refine ⟨by simp [collisionHash64],?_,by simp [collisionHash64,ms0],by simp [collisionHash64,ms1],?_⟩
  · intro n
    have pc := extra_shape35 x guard_added (.precommit x.pubBytes variant (word36s 7) n) rfl
    have ps : (ExtraFrame.precommit x.pubBytes variant (word36s 7) n).address ≠ x.pubBytes := sep .precommit .statement _ _ pc st (by decide)
    have pm0 := sep .precommit .maskSeed _ _ pc m0 (by decide)
    have pm1 := sep .precommit .maskSeed _ _ pc m1 (by decide)
    simp only [collisionHash64,if_neg ps,pm0,pm1,or_self,ite_false]
  · intro seed i
    have ex := extra_shape35 x guard_added (.expand false seed i) trivial
    have es : (ExtraFrame.expand false seed i).address ≠ x.pubBytes := sep .maskStream .statement _ _ ex st (by decide)
    have em0 := sep .maskStream .maskSeed _ _ ex m0 (by decide)
    have em1 := sep .maskStream .maskSeed _ _ ex m1 (by decide)
    simp only [collisionHash64,if_neg es,em0,em1,or_self,ite_false]

#print axioms collisionHash_values64
end PTOP.AspisPrivacyCertificate62
