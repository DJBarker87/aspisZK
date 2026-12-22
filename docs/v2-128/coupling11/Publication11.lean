import Execution11
import Branch10
noncomputable section
namespace V2.Coupling.R3.Publication11
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 f5w24_verify Fold10 Publication7
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 160000
attribute [local irreducible] Online.body Online.next MultiRho3.logOf stops
  TranscriptF5.queries Wire.Joint.realArith
local notation "e₀" => Cost2.v2EquivF_comp
variable (x : Wire.PublicPayment) (D : IOP.Geometry M F G) (h : Builder.Valid x D)
local notation "A" => (Context7.pinned x)
local notation "u₀" => (Builder.input x D h)
local notation "wit" => (R3.Witness.construct D e₀ A u₀ (Builder.admissible x D h))
local notation "c₀" => (Online.request wit)
variable (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
local notation "w₀" => (bundle FieldOrder.layout e₀ H c₀ s)
local notation "L" => (MultiRho3.logOf e₀ H c₀ w₀)
local notation "p₀" => (Online.Input.bytes (Wire.statement A))
local notation "O" => (Coupling.block ∘ H)

theorem law : ∀ b, L b = (Online.next e₀ c₀ w₀ L b).map (fun k => (k,H k)) :=
  Schedule8.complete (Wire.statement A) _ _ w₀
    (Helper3.validPayment_of_valid_rustSkipOnPole (Wire.statement A) (wit).1 (wit).2.1) H

theorem checkpoint (hl : live e₀ w₀ L i)
    (circle : circles e₀ (challenges (replies L i)).1.1 ≠ none)
    (st t t' t'' : TranscriptF5 Unit) (a b d data : Slice U8)
    (entry : value st.state = replies L i 192) (a31 : payload c₀ w₀ L i 31 40 a)
    (a32 : payload c₀ w₀ L i 32 240 b) (a33 : payload c₀ w₀ L i 33 272 d)
    (a34 : payload c₀ w₀ L i 34 2560 data) {k u v}
    (ka : TranscriptF5.scalar_f (pureDigest32 O) st 31#u8 a false = .ok (k,t))
    (ua : TranscriptF5.scalar_g (pureDigest32 O) t 32#u8 b false = .ok (u,t'))
    (va : TranscriptF5.scalar_g (pureDigest32 O) t' 33#u8 d false = .ok (v,t''))
    {q z} (qa : TranscriptF5.queries (pureDigest32 O) t'' 34#u8 data = .ok (.Ok q,z))
    (parts : Coupling.Parts) (trials : Fin 8 → Retry5.Trial) {buf ranks}
    (done : trials i = .ok (.Ok (buf,ranks))) (layout : Layout H p₀ s i buf parts)
    (fromQuery : List.ofFn (fun j => lineIndex (parts.indices j)) = q.val)
    (prefixEq : beforeCert H p₀ s i parts = front L i)
    (cert : parts.cert = Wire.certificate L i) :
    value z.state = Schedule8.parentKey L i 221 ∧ parts.indices = Wire.indices L i ∧
      Risk.checkpoint H p₀ s L i trials := by
  obtain ⟨z',res,run,root,scan⟩ := throughScan H c₀ w₀ L i (law x D h H s) hl circle
    st t t' t'' a b d data entry a31 a32 a33 a34 ka ua va
  rw [qa] at run
  cases Result.ok_injective run
  refine ⟨root,?_⟩
  split at scan
  · contradiction
  obtain ⟨qs,eq,values⟩ := scan
  cases core.result.Result.Ok.inj eq
  exact ⟨indicesOf L i parts (fromQuery.trans values),
    buf,ranks,parts,done,layout,fromQuery.trans values,prefixEq,cert⟩

#print axioms law
#print axioms checkpoint
end V2.Coupling.R3.Publication11
