import Gap9
noncomputable section
namespace V2.Coupling.R3.Fold10
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 f5w24_verify
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000
attribute [local irreducible] Online.body Online.next MultiRho3.logOf stops
  TranscriptF5.queries
local notation "e₀" => Cost2.v2EquivF_comp

variable (H : MultiRho3.Hash) (c : Request) (w : Coins) (l : Log) (i : Fin 8)
  (law : ∀ b, l b = (Online.next e₀ c w l b).map (fun k => (k,H k)))
  (hl : live e₀ w l i) (circle : circles e₀ (challenges (replies l i)).1.1 ≠ none)
local notation "x₀" => (replies l i)
local notation "O" => (Coupling.block ∘ H)
include law hl circle

private theorem reply (m : Fin 245) (lt : m.val < 221) (key : Bytes)
    (h : Online.transcript e₀ c w l i m = some key) : x₀ m = H key := by
  have ready := Wire.TrialHash.enabledAll e₀ x₀ circle m.val
  have need : needed e₀ w l i m.val :=
    ⟨hl,ready.1,ready.2,fun z => by omega,fun z => by omega⟩
  rw [replies,Online.answer,law,Online.next,ite_eq_left need,h]
  rfl

private theorem absorb (st : TranscriptF5 Unit) (r : U8) (data : Slice U8) (j : Fin 245)
    (lt : j.val < 221) (op : operation (stops e₀ x₀) j.val = .absorb r.val)
    (shapeOK : shape r.val = some ([],data.val.length))
    (state : value st.state = Schedule8.parentKey l i j)
    (msg : bytes data.val = Online.body c w l i r.val data.val.length) :
    value (O (transcriptAbsorbKey st.state r data)) = x₀ j := by
  rw [Function.comp_apply,roundtrip]
  symm
  apply reply H c w l i law hl circle j lt
  rw [Schedule8.packetAt,op,Schedule8.packet,shapeOK]
  simp only [Option.map_some,transcriptAbsorbKey,transcriptFrame,state,msg,List.append_assoc]
  rfl

private theorem read (d : Block) (k : Fin 245) (lt : k.val < 221) (tag : Bytes)
    (op : operation (stops e₀ x₀) k.val = .readAt tag)
    (state : value d = Schedule8.parentKey l i k) :
    value (O (octets (value d) ++ tag)) = x₀ k := by
  rw [Function.comp_apply,roundtrip]
  symm
  apply reply H c w l i law hl circle k lt
  rw [Schedule8.packetAt,op,Schedule8.packet,state]

def payload (c : Request) (w : Coins) (l : Log) (i : Fin 8)
    (r n : ℕ) (data : Slice U8) :=
  data.val.length = n ∧ bytes data.val = Online.body c w l i r n

theorem advance (st : TranscriptF5 Unit) (a b d : Slice U8)
    (entry : value st.state = x₀ 192) (a31 : payload c w l i 31 40 a)
    (a32 : payload c w l i 32 240 b) (a33 : payload c w l i 33 272 d) :
    ∃ k t u t' v t'',
      TranscriptF5.scalar_f (pureDigest32 O) st 31#u8 a false = .ok (k,t) ∧
      TranscriptF5.scalar_g (pureDigest32 O) t 32#u8 b false = .ok (u,t') ∧
      TranscriptF5.scalar_g (pureDigest32 O) t' 33#u8 d false = .ok (v,t'') ∧
      value t.state = x₀ 195 ∧ value t'.state = x₀ 199 ∧ value t''.state = x₀ 203 ∧
      CanonF k ∧ CanonG u ∧ CanonG v ∧
      absF k = RO.reduce sampleBasis (x₀ 194) ∧
      absG u = algebraMap F G (RO.reduce sampleBasis (x₀ 197)) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (x₀ 198)) ∧
      absG v = algebraMap F G (RO.reduce sampleBasis (x₀ 201)) +
        AdjoinRoot.root (quadratic F) * algebraMap F G (RO.reduce sampleBasis (x₀ 202)) := by
  obtain ⟨na,ma⟩ := a31
  obtain ⟨nb,mb⟩ := a32
  obtain ⟨nd,md⟩ := a33
  have hit := absorb H c w l i law hl circle
  have step := read H c w l i law hl circle
  obtain ⟨k,ka,kc,ke⟩ := transcript_scalar_f_refines (pureDigest32 O) O st (pureDigest32_spec _)
    31#u8 a (by omega)
  have h1 := hit st 31#u8 a 193 (by decide) rfl (by rw [na]; rfl) entry (by rw [na]; exact ma)
  have s1 := step _ 195 (by decide) [2] rfl h1
  let t := {st with state := O (octets (value (O (transcriptAbsorbKey st.state 31#u8 a))) ++ [2])}
  obtain ⟨u,ua,uc,ue⟩ := transcript_scalar_g_refines (pureDigest32 O) O t (pureDigest32_spec _)
    32#u8 b (by omega)
  have h2 := hit t 32#u8 b 196 (by decide) rfl (by rw [nb]; rfl) s1 (by rw [nb]; exact mb)
  have s2 := step _ 199 (by decide) [2] rfl h2
  let t' := {t with state := O (octets (value (O (transcriptAbsorbKey t.state 32#u8 b))) ++ [2])}
  obtain ⟨v,va,vc,ve⟩ := transcript_scalar_g_refines (pureDigest32 O) O t' (pureDigest32_spec _)
    33#u8 d (by omega)
  have h3 := hit t' 33#u8 d 200 (by decide) rfl (by rw [nd]; rfl) s2 (by rw [nd]; exact md)
  have s3 := step _ 203 (by decide) [2] rfl h3
  rw [step _ 194 (by decide) [1] rfl h1] at ke
  rw [step _ 197 (by decide) [1,0] rfl h2,step _ 198 (by decide) [1,1] rfl h2] at ue
  rw [step _ 201 (by decide) [1,0] rfl h3,step _ 202 (by decide) [1,1] rfl h3] at ve
  exact ⟨k,t,u,t',v,_,ka,ua,va,s1,s2,s3,kc,uc,vc,ke,ue,ve⟩

#print axioms advance
end V2.Coupling.R3.Fold10
