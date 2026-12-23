import FieldValues

noncomputable section
namespace V2.Coupling.R3.FieldOrder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ZK3.Hybrid.Lazy MultiRho3
open Forest.Derivation.Extended.Schedule ZK3.Campaign.Seeded.Online
open ZK3.Concrete Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
local notation "e₀" => Cost2.v2EquivF_comp

-- The last 426 positions of the second tape are unused by the projection.
def selected (x : Observer.Expansion) (k : Fin 280) :=
  (balCoins e₀ x).2 k

theorem prior (x : Observer.Expansion) (k : Fin 280) :
    selected (traceOrder x) k = Ydraw e₀ x ⟨2366+k.val,by omega⟩ := by
  rw [selected,balCoins,selectedUnchanged]
  change Ydraw e₀ (traceOrder x) _ = _
  simp only [Ydraw,traceOrder,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]

theorem ordered (x : Observer.Expansion) (k : Fin 280) :
    selected (layout x) k = Ydraw e₀ x (logical (maskCol k)) := by
  rw [selected,balCoins,selectedUnchanged]
  change Ydraw e₀ (layout x) ⟨2366+k.val,by omega⟩ = _
  rw [Ydraw,fields x _ (by dsimp; omega)]
  simp only [fieldSite,dite_eq_right (show ¬2366+k.val < 2366 by omega),
    dite_eq_left (show 2366+k.val < 2646 by omega),Nat.add_sub_cancel_left,Fin.eta,Ydraw]

theorem conflict (x : Observer.Expansion) :
    selected (traceOrder x) 270 = selected (layout x) 270 ↔
      Ydraw e₀ x 2636 = Ydraw e₀ x 2049 := by
  rw [prior,ordered]
  rfl

variable (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
local notation "D" => (H (List.ofFn p.bytes))
local notation "raw" => (fun j => expansionWord H p D s (i,j))
local notation "mapped" => (layout raw)
local notation "alg" => pureDigest32 (block ∘ H)

def seedAt (j : Fin 3072) :=
  block (expandSeed H p D s (i,Forest.Derivation.Extended.Schedule.col j))
def rowAt (j : Fin 3072) : U32 :=
  UScalar.ofNatCore (j.val%1024) (by change j.val%1024 < 2^32; omega)
def reads (j : Fin 3072) (v : F) : Prop :=
  ∃ q, f5w24_prover.sample_f_uniform_row alg () (seedAt H p s i j) (rowAt j) =
    .ok (.Ok q) ∧ CanonF q ∧ absF q = v

theorem rowRead (lt : ArrayLtU64Spec) (j : Fin 3072) (v : F)
    (hit : drawAt H p s i j = some v) : reads H p s i j v := by
  obtain ⟨r,run,yes,_⟩ := sample_f_uniform_row_refines alg () (block ∘ H)
    (pureDigest32_spec _) lt (seedAt H p s i j) (rowAt j)
  obtain ⟨q,rfl,hq⟩ := yes v hit
  exact ⟨q,run,hq⟩

theorem sampledRows (lt : ArrayLtU64Spec)
    (ok : (permSeed layout e₀ p D H s).ok i = true) :
    (∀ k, reads H p s i (logical (maskCol k)) (selected mapped k)) ∧
    (∀ k, reads H p s i (logical (spareCol k))
      ((PrivateDraws.take (Ydraw e₀ mapped)).1 k)) := by
  have good : usable e₀ mapped := by
    simp only [permSeed] at ok
    split at ok
    next h => exact h.2.2.2
    next => contradiction
  constructor
  · intro k
    apply rowRead H p s i lt
    rw [selected,balCoins,selectedUnchanged]
    exact selectedValue H p s i good k
  · exact fun k => rowRead H p s i lt _ _ (spare H p s i good k)

#print axioms prior
#print axioms ordered
#print axioms conflict
#print axioms rowRead
#print axioms sampledRows
end V2.Coupling.R3.FieldOrder
