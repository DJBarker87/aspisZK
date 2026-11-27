import CausalBoundary3

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude PVSim.PreludeJoin

/-- Only the salt fields contain oracle-dependent functions beyond the asks.
Payload is computed from witness and the two fully retained word lists. -/
def restrictReadyN (n : Nat) (r : Ready) : Ready :=
  {r with c1Salt := fun i => if i < n then r.c1Salt i else zero,
          c2Salt := fun i => if i < n then r.c2Salt i else zero}

def restrictReady := restrictReadyN (2^18)

/-- Explicit data locality, including both salt fields. No restriction on the
pure payload function or the retained word lists is necessary. -/
def ReadyAgree (r t : Ready) : Prop :=
  r.payload = t.payload ∧ r.maskWords = t.maskWords ∧ r.dWords = t.dWords ∧
  (∀ i, i < 2^18 → r.c1Salt i = t.c1Salt i) ∧
  (∀ i, i < 2^18 → r.c2Salt i = t.c2Salt i)

def ReadyLocal {α : Sort _} (f : Ready → α) : Prop :=
  ∀ r t, ReadyAgree r t → f r = f t

theorem restrict_agree (r : Ready) : ReadyAgree (restrictReady r) r := by
  exact ⟨rfl,rfl,rfl,fun i hi => if_pos hi,fun i hi => if_pos hi⟩

theorem restrict_idempotent (r : Ready) : restrictReady (restrictReady r) = restrictReady r := by
  simp only [restrictReady,restrictReadyN]
  congr 1 <;> funext i <;> split <;> rfl

theorem restrict_finite_general (r : Ready) (n : Nat) :
    restrictReadyN n (finiteReady r n) = restrictReadyN n r := by
  have hs (f : Nat → State) :
      (fun i => if i < n then finiteSalts f n i else zero) =
      (fun i => if i < n then f i else zero) := by
    funext i
    split
    · exact finiteSalts_lookup _ _ _ (by assumption)
    · rfl
  exact congrArg₂ (fun f g => Ready.mk r.payload f g r.maskWords r.dWords)
    (hs r.c1Salt) (hs r.c2Salt)

theorem restrict_finite (r : Ready) : restrictReady (finiteReady r) = restrictReady r :=
  restrict_finite_general r (2^18)

def runAttempt3R (st : Statement) (w : Witness) (coins : Coins) (H : Hash) (enc1 : Encoder)
    (available : Fin 16 → Bool) (store : Store) (attempt : Nat) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc2 : Semantic.EncodeC2) (mask : Semantic.MaskSum) : Semantic.Run :=
  Semantic.runAttempt st w coins H enc1 available store attempt helper padding
    (fun r => enc2 (restrictReady r)) (fun r => mask (restrictReady r))

/-- Both callbacks must be local. MaskSum has the same original interface
issue as EncodeC2. Helper and padding have no Ready argument. -/
theorem restrict_local (st : Statement) (w : Witness) (coins : Coins) (H : Hash) (enc1 : Encoder)
    (available : Fin 16 → Bool) (store : Store) (attempt : Nat) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc2 : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (he : ReadyLocal enc2) (hm : ReadyLocal mask) :
    runAttempt3R st w coins H enc1 available store attempt helper padding enc2 mask =
      Semantic.runAttempt st w coins H enc1 available store attempt helper padding enc2 mask := by
  have he' : (fun r => enc2 (restrictReady r)) = enc2 :=
    funext fun r => he _ _ (restrict_agree r)
  have hm' : (fun r => mask (restrictReady r)) = mask :=
    funext fun r => hm _ _ (restrict_agree r)
  unfold runAttempt3R
  rw [he',hm']

#print axioms restrict_agree
#print axioms restrict_idempotent
#print axioms restrict_finite
#print axioms restrict_local
end PVSim.Causal
end
