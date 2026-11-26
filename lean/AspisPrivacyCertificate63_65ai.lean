import AspisPrivacyCertificate63_65x
import AspisPrivacyCertificate63_65y
import AspisPrivacyCertificate63_65ah

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57eP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sourceHash35 sim62

/-- Every actual hidden read on G has an address-specific operand originating in
its exact coin role and entropy fill or a UNIQUE classified first-touch tape
producer. The ADDED endpoint/read hypotheses and original input-validity
conditions are local; no new collision event or protocol row is used. -/
theorem hidden_operand_role65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (good_added : Good65 s0 store publish0 Dc x u) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a) :
    let s := withCoins50 s0 (jointCoins62 u)
    ∃ w ∈ windows56 s0.publicInput.pubBytes.length a,
      (∃ cn, CoinReadOrigin65 (sourceHash35 s store (cut38 store) (fun t => u (.inl t))
          (fun _ => x (anchor57 s0 store))) s store a w cn) ∨ ∃! i, SourceProducerValue65 s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) w i := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sg : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let H := sourceHash35 s store (cut38 store) (fun t => u (.inl t)) sg
  obtain ⟨v,member⟩ := hidden_log_mem64 _ _ _ hidden_added
  have log := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64 s0 store x] at log
  rw [log] at member
  change (a,v) ∈ (eval H (honestCallGuarded21 s store)).1 at member
  have native := erase_eval36s H (guarded33 s store)
  rw [erase_honest38] at native
  rw [native] at member
  obtain ⟨e,he,eq⟩ := List.mem_map.mp member
  have eaddr : e.1.2 = a := congrArg Prod.fst eq
  obtain ⟨w,hw,source⟩ := labelled_read_source_role65 s store (cut38 store)
    (fun t => u (.inl t)) sg guard_added c2width_added e he
    (by rw [eaddr]; exact hidden_added.1)
  rw [eaddr] at hw
  refine ⟨w,hw,?_⟩
  rcases source with ⟨b,hb,value⟩ | coin
  · right
    obtain ⟨i,producer⟩ := source_whole_producer65 s store (cut38 store)
      (fun t => u (.inl t)) sg guard_added b hb
    rw [value] at producer
    refine ⟨i,producer,?_⟩
    intro j producer_j_added
    exact source_producer_unique65 s store (cut38 store) (fun t => u (.inl t)) sg
      (good_source_safe65 s0 store publish0 Dc x u good_added) w j i producer_j_added producer
  · rw [eaddr] at coin
    exact Or.inl coin

#print axioms hidden_operand_role65
end PTOP.AspisPrivacyCertificate62
