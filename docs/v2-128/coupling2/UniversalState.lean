import UniversalSeed
noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ProverRefine5 Prover8.Term
open aspis_statement.pool_v1.f5w24_types aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open ZK3.Campaign.Seeded.Online ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

variable (H : MultiRho3.Hash) (p : ZK3.Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (e : Fin orderF ≃ F)
local notation "O" => (block ∘ H)
variable (x : Wire.PublicPayment) (pub : PairForestTerminalStatement24)
  (a : Prover7.Rows) (t : Tables)
local notation "P₀" => (Input.bytes (Wire.statement x))
local notation "inst" => (pureDigest32 (block ∘ H))

def helpersAt := OpenHash.AspisV2Prover.beforeHelpers (host H) (fast H)
  inst pub (Prover7.trace a) t.lo t.hi () (block (MultiRho3.attemptSeed H s i))

attribute [local irreducible] OpenHash.AspisV2Prover.beforeHelpers rustRunningSeq colRowDraw
  build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref modelLeafSalt Wire.Joint.realTrace
  TraceStateRefines
theorem state (lib : Prover11.Pinned11) (f : PublicFields x pub)
    (ok : (MultiRho3.permSeed MultiRho3.traceOrder e P₀ (H (List.ofFn (P₀).bytes)) H s).ok i = true)
    (m : StateOnlyMaskMaterial)
    (built : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref inst
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () (word H P₀ s i 4) (attemptContext (stmt H P₀) (word H P₀ s i 1)) (word H P₀ s i 2)
      (Mask.reserved (stmt H P₀) (word H P₀ s i 1) false) =
      .ok (.Ok m, Mask.reserved (stmt H P₀) (word H P₀ s i 1) true)) :
    ∀ v, helpersAt H s i pub a t = .ok (.Ok v) → TraceStateRefines v.noised.state
      (IOP.Payment.base (Wire.Joint.realTrace (representative a)
        (fun j => values H P₀ s i e (rustToModelOrder.symm j)) 0)) := by
  obtain ⟨v,hv,b⟩ := f.encoding
  have eq := b.trans (Wire.statementBytes x).symm
  have fp : (P₀).fingerprints = pinnedFingerprints := f.fingerprints
  have nz := nonzero H P₀ s i e ok
  obtain ⟨cnt,seq⟩ := sequence H P₀ s i e fp ok
  have cols := allColumns H P₀ s i e fp ok
  have aux := OpenHash.V2.Prover9.arbitraryCheckpoint (host H) (fast H) inst () O
    (pureDigest32_spec _) lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq
    pub v hv a t.lo t.hi (block (MultiRho3.attemptSeed H s i))
  obtain ⟨hd,hn,hl,he⟩ := derived H P₀ s i _ eq
  have hb := binding H P₀ s i fp _ eq
  dsimp only at aux
  simp only [Function.comp_apply,← hd,← hn,← hl,← he] at aux
  unfold contextBytes at hb
  rw [← hb] at aux
  have out := aux nz.1 (entropy H P₀ s i e ok) nz.2 m ⟨_,built,rfl⟩ _ cnt seq
    (cols _ (.head _)) (cols _ (.tail _ (.head _))) (cols _ (.tail _ (.tail _ (.head _))))
  unfold helpersAt representative
  simpa only [Prover7.masked,List.getElem?_ofFn,Fin.isLt,dite_eq_left,Fin.eta,Option.getD_some] using out

#print axioms state
end V2.Coupling.Universal
