import P9.Registration
import P7.Transfer

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
  (layout : Layout M F G Bytes) (packing : Packing (v2 e) (Game D Record.excluded))
  (p : Payment.Public) (scan : Scan)
local notation "s" => p.toStatement
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
local notation "sample" => grouped (v2 e) S packing

structure Attempt (D : Geometry M F G) (Q : ℕ) where
  script : Script Q
  w : Coins D Record.excluded
  leaves : Leaves Bytes

variable (t : Exchange.Trace) (r : Attempt D Q)

/-- The prover supplies no polynomial outside the absorbed bytes. -/
def claim : Claim D Q where
  script := r.script
  w := r.w
  leaves := r.leaves
  messages := messages D layout ⟨bodies t r.script,r.leaves,r.w⟩

local notation "c" => claim D layout t r

def readsProof := Read e D packing t c ∧ ordered t r.script

def loses :=
  opened D layout t c ∧ Accept D (Payment.completeAir s D) m (fill layout (c).messages r.leaves) r.w ∧
  ¬ ∃ x, extract D m (fill layout (c).messages (allLeaves D layout t c)) r.w scan
    Payment.perm (Payment.relation s D) = some x ∧ Valid (Payment.relation s D) x

def failure (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some s ∧ ∃ a : Attempt D Q,
    readsProof e D layout packing z a ∧ loses D layout p scan z a

def submissions (Q : ℕ) (log : Log Bytes X) (f : Submission D Bytes X) :=
  ∃ z, ∃ w : Lift e u Q z log, ∃ a : Attempt D Q, readsProof e D layout packing z a ∧
    submission D (claim D layout z a) w s = f

variable (C₀ : Codes D)
local notation "reader" => readPrefix D layout sample Payload.decode (aux D layout s C₀ packing)

theorem restore (Q : ℕ) : Restoration D layout (submissions u e D layout packing p Q)
    sample (book D C₀ reader) C₀ := by
  constructor
  rintro log f ⟨z,w,a,⟨hr,ho⟩,rfl⟩ _ ok
  let x := claim D layout z a
  let T := completed D layout (submission D x w s)
  let b := calls D x w
  have h := decodeWire D layout sample Payload.decode (aux D layout s C₀ packing)
    _ _ _ (wiring D packing x w s hr)
  exact ⟨Payment.layout s D (Payment.completeAir s D),constant D T,combine D reader b,
    Payment.booleanRows,Payment.links s,(playback D T a.w).symm,
    registration D layout s C₀ packing x w hr ho,
    reconstruct D sample reader b log T a.w C₀ ok h⟩

include C₀ in
/-- The failure event permits any authenticated leaves and any ordered
prefixes satisfying the strict byte reader. Canonical wire checks can
only restrict the event. -/
theorem paymentBound (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => failure e D layout packing p scan Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R := by
  refine ⟨transportWin e u D packing (book D C₀ reader) layout scan _ C₀
    (restore u e D layout packing p C₀ Q) bch Q _ ?_,factor_small,factor_read⟩
  rintro z log w ok ⟨_,a,h,op,acc,hx⟩
  let x := claim D layout z a
  have hp := paths D packing layout p x w h.1 op
  refine ⟨submission D x w s,⟨z,w,a,h,rfl⟩,hp,acc,?_⟩
  rw [completeBytes D layout p x w ok hp]
  exact hx

#print axioms restore
#print axioms paymentBound
end V2.Sound.RO.Exchange.Strict.Sequential
