import Priv.P12.FrameSize

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local instance : NeZero (2*N-1) := ⟨by decide⟩

theorem locate (t : Fin 3) (u : Line₁) : location t u < N := by
  unfold location
  split
  · exact u.1.isLt.trans (by decide)
  · exact (Exchange.line u).isLt

theorem index (j : Leaf) : (vertex (.inl j)).val = N-1+j.val := rfl

variable (x : AllWords) (v : Fields) (e : Fin orderF ≃ F) (a : Online.Input)
  (i : Fin 8) (s : Sound.Sample)
local notation "log₀" => publicLog x v e a
local notation "paths" => release log₀ i s

theorem retained (l : Log) : replies (release l i s) i = replies l i := by
  funext j
  simp only [replies,answer,release,disclose,if_true]

attribute [local irreducible] location indices publicLog tree
theorem dataLength (h : chooseSet (challenges (replies log₀ i)).1.2 = some s) (j : Fin 21) (t : Fin 3) :
    (dataAt paths i j t).length = width (i,t) + 32 := by
  let u := indices paths i j
  let k : Leaf := ⟨_,locate t u⟩
  have lt : N-1+k.val < 2*N-1 := by have := k.isLt; unfold N at *; omega
  have addr : Fin.ofNat (2*N-1) (N + location t u - 1) = vertex (.inl k) := by
    apply Fin.ext
    rw [index]
    change (N+k.val-1)%(2*N-1) = _
    rw [show N+k.val-1 = N-1+k.val by unfold N; omega,Nat.mod_eq_of_lt lt]
  have hit : disclose i s (.inl ((i,t),vertex (.inl k))) := by
    refine ⟨rfl,u,(covers paths i s (by rw [retained]; exact h) u).mpr ⟨j,rfl⟩,0,?_⟩
    rw [index]
    change (N + k.val)/1 = N-1+k.val+1
    unfold N; omega
  unfold dataAt heap
  rw [addr,keyAt,release,if_pos hit,publicLog]
  simp only [Option.map_some,Option.getD_some,List.length_drop,leafLength]
  omega

theorem proofSize (h : chooseSet (challenges (replies log₀ i)).1.2 = some s) : (encode paths i).length = 65372 := by
  obtain ⟨u,b,c⟩ := rows x v e a i s
  obtain ⟨d,f,g⟩ := capacities paths i
  have k := dataLength x v e a i s h
  exact size _ _ u b c (fun j => k j 0) (fun j => k j 1) (fun j => k j 2) d f g

def Fits : Result → Prop
  | .proof _ b => b.length = 65372
  | _ => True

theorem assembled (read : Reconstruct) (u rs z b y) :
    Fits (serialise (assemble e read a u rs z b y)) := by
  simp only [assemble,conclude]
  split
  · trivial
  · exact proofSize _ _ _ _ _ _ (by assumption)

#print axioms dataLength
#print axioms proofSize
#print axioms assembled
end V2.ZK.Campaign.Seeded.Online.Wire
