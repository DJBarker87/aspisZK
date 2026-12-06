import AspisPrivacyCertificate63_70cd
import AspisPrivacyCertificate63_70bw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeArithmetic27P PTOP.ComposeReadback47P PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33 PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The actual reached C2 stage supplies a source forest with its exact
input and attempt. Whole-call containment is derived from every concrete
coordinate read, rather than assumed as a new row. -/
theorem native_stage_c2_forest70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (k : Nat) (target : Store) (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target)
    (pub : Publication)
    (stage_added : Stage27 (nativeHash68 s0 store x u)
      (attemptInput27 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k target)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target) pub) :
    let s := withCoins50 s0 (jointCoins62 u)
    let H := nativeHash68 s0 store x u
    let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1)
      stage_added.ready stage_added.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
    ∃ f : NativeForest36s H s store (sourceWhole35 s store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))),
      f.input = d ∧ f.tree = .c2 ∧ f.source.attempt = k := by
  dsimp only
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1)
    stage_added.ready stage_added.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  obtain ⟨source_added⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target)
    s.publicInput stage_added.ready stage_added.accepted
  have included_added : ∀ e ∈ (eval H (c2Code3 s.publicInput d 18)).1,
      e ∈ (eval H (honestCallGuarded21 s store)).1 := by
    intro e member_added
    obtain ⟨l,lb,idx,ib,rfl⟩ := native_tree_member36s s.publicInput H d .c2 18 e member_added
    obtain ⟨⟨i,read_added⟩,_⟩ := native_stage_c2_coordinate70 s0 store x u k target precheck_added
      reached_added pub stage_added l idx lb ib
    rw [labelled_guarded_native36s]
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? read_added,rfl⟩
  let f := sourceC2Forest36s s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added k target reached_added
      stage_added.ready source_added stage_added.sem.helper included_added
  exact ⟨f,rfl,rfl,rfl⟩

#print axioms native_stage_c2_forest70
end PTOP.AspisPrivacyCertificate62
