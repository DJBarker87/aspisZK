import F2AverageViewUniform

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average.Sim
open F2Morning HonestCall
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)
open AspisRR.RealWitnessGame
open Classical

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {m : Nat} {pivot : Fin 10 → Bool}
variable (P : Fin m → PublicProtocol pivot K E)
variable (dom : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)

/-- Only off-domain oracle values survive the finite-table overwrite. -/
structure Background where
  outside : {q : Bytes // q ∉ dom} → State
  own : Nat → Multi.TableSeed P
  tailSeed : Multi.TableSeed P

def fixed : Background P dom :=
  ⟨fun q => rest.outside q.val, rest.own, rest.tailSeed⟩

def readFixed (v : WView Bytes State (Multi.TableSeed P)) : Background P dom :=
  ⟨fun q => v.oracle q.val, v.ownCoins, v.simSamplerCoins n⟩

theorem read_visible (v : Shared dom n) (pad : Fin n → Padding P) :
    readFixed P dom n (visible P dom n rest v pad) = fixed P dom rest := by
  have ho : (fun q : {q : Bytes // q ∉ dom} => (visible P dom n rest v pad).oracle q.val) =
      (fun q => rest.outside q.val) := by
    funext q
    simp only [visible, dite_eq_right q.property]
  unfold readFixed fixed
  rw [ho]
  simp [visible, MultiCampaign.seedAt]

def extend (bg : Background P dom) (v : Shared dom n) (pad : Fin n → Padding P) :
    WView Bytes State (Multi.TableSeed P) :=
  let seq := MultiCampaign.seedAt P bg.tailSeed (fun i => assemble P (v.2 i) (pad i))
  ⟨fun q => if h : q ∈ dom then v.1 ⟨q,h⟩ else bg.outside ⟨q,h⟩, seq, seq, bg.own⟩

theorem extend_fixed (v : Shared dom n) (pad : Fin n → Padding P) :
    extend P dom n (fixed P dom rest) v pad = visible P dom n rest v pad := rfl

theorem read_supported (wallet : Law PC50)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (hd : d ∈ (MultiRpl.lawInd P dom n rest wallet).weights.map Prod.fst) :
    readFixed P dom n (wview d) = fixed P dom rest := by
  obtain ⟨p, e⟩ := on_draw P dom n rest wallet d hd
  rw [← e, read_visible]

#print axioms read_visible
#print axioms extend_fixed
#print axioms read_supported

end AspisE2E.F2Average.Sim
