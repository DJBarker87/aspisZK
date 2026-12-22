import Fields11
import UniversalAttempt

noncomputable section
namespace V2.Coupling.R3.Bridge
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange Universal
open ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
local notation "e₀" => Cost2.v2EquivF_comp

theorem alignedOK (p : Forest.Derivation.Public) (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (ok : (MultiRho3.permSeed FieldOrder.layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true) :
    (MultiRho3.permSeed MultiRho3.aligned e₀ p (H (List.ofFn p.bytes)) H s).ok i = true := by
  simp only [MultiRho3.permSeed, FieldOrder.sameTest] at ok ⊢
  exact ok

variable (x : Wire.PublicPayment) (D : IOP.Geometry M F G) (v : Builder.Valid x D)
local notation "A" => (Context7.pinned x)
local notation "u" => (Builder.input x D v)
local notation "a" => (Builder.rows x D v)
local notation "p₀" => (Online.Input.bytes (Wire.statement A))
local notation "wit" => (R3.Witness.construct D e₀ A u (Builder.admissible x D v))
local notation "c₀" => (Online.request wit)

theorem identify : (wit).2.1.1 = Universal.logical a := by
  have raw : R3.Witness.raw (u).trace = a :=
    funext fun c => funext fun j => R3.Witness.absTrace a c j
  change R3.Witness.logical (R3.Witness.clean (R3.Witness.raw (u).trace)) = _
  rw [raw,Universal.logical,Universal.representative]
  change _ = Wire.Attempted.coeffWitness (R3.Witness.coeff (R3.Witness.clean a))
  rw [R3.Witness.cellsEq]
  exact (Wire.Attempted.unpermute_perm_invol _).symm

variable (H : MultiRho3.Hash) (s : Digest) (t : Tables)
local notation "b₀" => (bundle FieldOrder.layout e₀ H c₀ s)
local notation "L" => (MultiRho3.logOf e₀ H c₀ b₀)
set_option quotPrecheck false in
local notation "T" => (trial H (u).pub (u).trace s t.lo t.hi)
attribute [local irreducible] Mask.Runs Wire.Joint.realTrace OpenHash.AspisV2Prover.beforeHelpers

theorem throughSum (lib : Prover11.Pinned11) (i : Fin 8) (hl : live e₀ b₀ L i) :
    ∃ z, sumCall H s i (Builder.pub x) a t = .ok (.Ok z) ∧
      ProverRefine4.SumConditions (Prover7.terminal x.data.toStatement) z := by
  have ok := alignedOK p₀ H s i hl.1
  have f := Builder.fields x
  obtain ⟨m,built⟩ := construct H p₀ s i e₀ lib f.fingerprints ok (Mask.reached _ _ _ _ _ ok)
  obtain ⟨z,hit,data⟩ := through H s i e₀ A (Builder.pub x) a t lib f ok m built
  exact ⟨z,hit,conditions (Wire.statement A) wit (identify x D v) data⟩

theorem liveAttempt (lib : Prover11.Pinned11)
    (replay : ∀ i, live e₀ b₀ L i → Residual H s i (Builder.pub x) a t)
    (branches : ∀ i, live e₀ b₀ L i → Agreement H p₀ s i e₀ L (T i)) :
    AtLive e₀ b₀ L T := by
  apply bridge x D v H s t lib _ branches
  intro i hl
  exact execution H s i e₀ A (Builder.pub x) a t lib (Builder.fields x) wit
    (identify x D v) (alignedOK p₀ H s i hl.1) (replay i hl)

#print axioms alignedOK
#print axioms identify
#print axioms throughSum
#print axioms liveAttempt
end V2.Coupling.R3.Bridge
