import HonestPreludeJoin
import AspisRR95InstancePerCall

/- Authored prefix interface. No emitted or model file is changed. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public History)
open AspisRR.Repaired
open AspisRR.Fixed (precommitAddress contextBytes saltedLeafAddress)
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Round84
attribute [local instance] Classical.propDecidable

/-- Public operands must refer to THIS statement. Private constructors have no
extra restriction: the consumer deliberately overapproximates their contents. -/
def PublicOperands (x : Public) : ExtraFrame → Prop
  | .statement p => p = x.pubBytes
  | .precommit p _ _ _ => p = x.pubBytes
  | _ => True

def extraKind : ExtraFrame → Kind
  | .statement _ => .publicDigest
  | .precommit _ _ _ _ => .binding
  | _ => .tagged

theorem domain_0 : ascii "aspis:state-only:private-mask-seed:v1" = privateTag 0 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide
theorem domain_1 : ascii "aspis:state-only:pool-v1:source-seed:v1" = privateTag 1 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide
theorem domain_2 : ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" = privateTag 2 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide
theorem domain_3 : ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" = privateTag 3 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide
theorem domain_4 : ascii "aspis:state-only:private-mask-expand:v1" = privateTag 4 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide
theorem domain_5 : ascii "aspis:state-only:profile21:source-expand:v1" = privateTag 5 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide
theorem domain_6 : ascii "aspis:state-only:private-leaf-salt:v1" = privateTag 6 := by
  simp [ascii,privateTag,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
  all_goals decide

set_option maxRecDepth 4096 in
/-- Explicit constructor census. The reservation SHA is not an oracle read of
this model; no reservation read is manufactured for tagged domain 7. -/
theorem extra_frame (x : Public) (pub : SourcePublic x) (f : ExtraFrame)
    (operands : PublicOperands x f) : Frame x (extraKind f) f.address := by
  cases f with
  | statement p =>
    dsimp [PublicOperands] at operands
    subst p
    exact Frame.publicDigest pub
  | precommit p v d n =>
    dsimp [PublicOperands] at operands
    subst p
    simpa only [extraKind,ExtraFrame.address,precommitAddress,show ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" = [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84] from by
      simp [ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
      all_goals decide] using Frame.binding (x:=x) v d n pub
  | maskSeed b d n r =>
    simp only [extraKind,ExtraFrame.address,domain_0,domain_1,domain_2,domain_3,domain_6,List.append_assoc]
    change Frame x .tagged (privateTag 0 ++ (bytes b ++ (contextBytes d n ++ bytes r)))
    apply Frame.tagged
    simp [privateTag,privateTotal,contextBytes,bytes_length]
  | sourceSeed b d n r =>
    simp only [extraKind,ExtraFrame.address,domain_0,domain_1,domain_2,domain_3,domain_6,List.append_assoc]
    change Frame x .tagged (privateTag 1 ++ (bytes b ++ (contextBytes d n ++ bytes r)))
    apply Frame.tagged
    simp [privateTag,privateTotal,contextBytes,bytes_length]
  | attemptBinding b d n =>
    simp only [extraKind,ExtraFrame.address,domain_0,domain_1,domain_2,domain_3,domain_6,List.append_assoc]
    change Frame x .tagged (privateTag 2 ++ (bytes b ++ (contextBytes d n ++ descriptor)))
    apply Frame.tagged
    simp [privateTag,privateTotal,contextBytes,bytes_length]
    simp [descriptor,ascii,String.toUTF8,← String.utf8Encode_toList,List.utf8Encode,String.utf8EncodeChar,ByteArray.toList,ByteArray.toList.loop,List.toByteArray,List.toByteArray.loop]
    all_goals decide
  | dSeed a s =>
    simp only [extraKind,ExtraFrame.address,domain_0,domain_1,domain_2,domain_3,domain_6,List.append_assoc]
    change Frame x .tagged (privateTag 3 ++ (bytes a ++ bytes s))
    apply Frame.tagged
    simp [privateTag,privateTotal,bytes_length]
  | expand source s c =>
    cases source with
    | false =>
      simp only [extraKind,ExtraFrame.address,Bool.false_eq_true,ite_false,domain_4,List.append_assoc]
      change Frame x .tagged (privateTag 4 ++ (bytes s ++ le c 8))
      apply Frame.tagged
      simp [privateTag,privateTotal,bytes_length,le]
    | true =>
      simp only [extraKind,ExtraFrame.address,ite_true,domain_5,List.append_assoc]
      change Frame x .tagged (privateTag 5 ++ (bytes s ++ le c 8))
      apply Frame.tagged
      simp [privateTag,privateTotal,bytes_length,le]
  | salt a n tag i s =>
    simp only [extraKind,ExtraFrame.address,domain_0,domain_1,domain_2,domain_3,domain_6,List.append_assoc]
    change Frame x .tagged (privateTag 6 ++ (bytes a ++ (bytes n ++ ([tag] ++ (le i 4 ++ bytes s)))))
    apply Frame.tagged
    simp [privateTag,privateTotal,bytes_length,le]

/-- This restriction concerns byte operands, not the classification conclusion. -/
def PreludeOperands (x : Public) (p : Prelude.Result) : Prop :=
  ∀ f ∈ p.trace, PublicOperands x f

/-- Only reached C1 positions need the production width; arbitrary Encoder in
slice 2 does NOT guarantee this condition. -/
def C1Widths (p : Prelude.Result) : Prop :=
  ∀ r, p.outcome = .Accepted r → ∀ i, i < PModel.width 18 0 → (r.payload i).length = 480

def ReadFramed (x : Public) (a : Bytes) : Prop := ∃ k, Frame x k a

theorem c1_event_frames (x : Public) (pub : SourcePublic x) (H : Prelude.Hash)
    (d : PModel.Input) (widths : ∀ i, i < PModel.width 18 0 → (d.payload i).length = 480) :
    ∀ e ∈ (PModel.run x H d 18).events,
      ∀ av ∈ e.erase.flatMap (PVSim.Round23.eventReads x), ReadFramed x av.1 := by
  rw [PModel.events_exact]
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false]
  intro e mem
  rcases mem with (⟨i,hi,rfl⟩ | ⟨l,_,i,_,rfl⟩) | (rfl | rfl)
  · intro av hav
    have eq : av = (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),PModel.leafWord x H d i) := by
      simpa [PModel.leafEvent,PModel.leaf,SEvent.erase,PVSim.Round23.eventReads] using hav
    subst av
    exact ⟨.leaf,Frame.leaf .C1 (PModel.leaf x H d (PModel.foldRow x H d 18 0) i)
      ⟨by simp [PModel.leaf,treeTag],widths i (List.mem_range.mp hi)⟩⟩
  · intro av hav
    have eq : av = (frameAddress x (.node (PModel.foldRow x H d l (2*i))
      (PModel.foldRow x H d l (2*i+1))),PModel.parentRow x H (PModel.foldRow x H d l) i) := by
      simpa [PModel.nodeEvent,SEvent.erase,PVSim.Round23.eventReads] using hav
    subst av
    exact ⟨.node,Frame.node _ _⟩
  · intro av hav
    simp [SEvent.erase] at hav
  · intro av hav
    have eq : av = (frameAddress x (.start (PModel.foldRow x H d 18 0)),
        H (frameAddress x (.start (PModel.foldRow x H d 18 0)))) := by
      simpa [SEvent.erase,PVSim.Round23.eventReads] using hav
    subst av
    exact ⟨.initial,Frame.initial _ pub⟩

/-- Every actual read, including failed prelude paths and duplicate addresses. -/
theorem joined_frames (x : Public) (pub : SourcePublic x) (H : Prelude.Hash)
    (a : Nat) (c : Coins) (p : Prelude.Result) (operands : PreludeOperands x p)
    (widths : C1Widths p) :
    ∀ e ∈ (join x H a c p 18).events, ∀ av ∈ PreludeJoin.eventReads x H e,
      ReadFramed x av.1 := by
  intro e he av hav
  simp only [join,List.mem_append,List.mem_map] at he
  rcases he with ⟨f,hf,rfl⟩ | he
  · have eq : av = (f.address,answer H f) := by simpa [PreludeJoin.eventReads] using hav
    subst av
    exact ⟨extraKind f,extra_frame x pub f (operands f hf)⟩
  · cases hp : p.outcome with
    | Rejected why => simp [hp] at he
    | Accepted r =>
      simp only [hp,List.mem_map] at he
      obtain ⟨q,hq,rfl⟩ := he
      exact c1_event_frames x pub H (input a r) (widths r hp) q hq av
        (by simpa [PreludeJoin.eventReads,relocate_erases] using hav)

/-- Precise census failure for the unrestricted encoder: a zero-byte C1 leaf
has a 34-byte input. It belongs to NONE of the eleven consumer kinds. -/
theorem empty_c1_gap (x : Public) (salt : State) :
    ¬ ReadFramed x (frameAddress x (.leaf 0x71 [] salt)) := by
  rintro ⟨k,hk⟩
  cases k with
  | leaf =>
    have len : ∀ (a : Bytes), Frame x .leaf a → 162 ≤ a.length := by
      intro a hf
      cases hf with
      | leaf t l width =>
        have eq := (leaf_source_layout t l width).2.2
        cases t <;> simp only [valueWidth] at eq <;> omega
    have small := len _ hk
    simp [frameAddress,saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,bytes_length] at small
  | node | initial | reseed | semantic | opening | squeeze | advance | tagged | publicDigest | binding =>
    have sig := frame_signature hk
    simp_all [Signature,octet,frameAddress,saltedLeafAddress,
      AspisR1.BinMerkle32Leaf.leafInput,bytes_length]

#print axioms extra_frame
#print axioms c1_event_frames
#print axioms joined_frames
#print axioms empty_c1_gap
end PVSim.ConsumerBridge
end
