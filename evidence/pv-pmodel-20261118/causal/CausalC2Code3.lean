import CausalTreeBody3

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

/-- Domain substitution on asks, with answers left untouched. -/
def readdress3 {O : Type} (f : Bytes → Bytes) : Program Bytes State O → Program Bytes State O
  | .done o => .done o
  | .ask a k => .ask (f a) (fun v => readdress3 f (k v))

theorem readdress3_eval {O : Type} (H : Hash) (f : Bytes → Bytes) (p : Program Bytes State O) :
    eval H (readdress3 f p) =
      ((eval (fun a => H (f a)) p).1.map (fun q => (f q.1,q.2)),
       (eval (fun a => H (f a)) p).2) := by
  induction p with
  | done o => rfl
  | ask a k ih => simp [readdress3,eval,ih]

def c2Code3 (x : Public) (d : PModel.Input) (h : Nat) :
    Program Bytes State (State × List SEvent) :=
  bind (readdress3 Semantic.c2Address (treeBodyCode3 x d h)) fun r =>
    .done (r.1,r.2.map Semantic.c2Event)

theorem body_c2_events3 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (bodyEvents3 x (Semantic.c2Hash H) d h).map Semantic.c2Event = Semantic.tree x H d h := by
  rw [Semantic.tree_exact]
  simp only [bodyEvents3,Semantic.treeClosed,List.map_append,List.map_cons,List.map_nil,
    Semantic.c2Event,Semantic.c2Id,PModel.id,Semantic.root]

theorem body_c2_reads3 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (sreads x (bodyEvents3 x (Semantic.c2Hash H) d h)).map
      (fun q => (Semantic.c2Address q.1,q.2)) =
    sreads x ((bodyEvents3 x (Semantic.c2Hash H) d h).map Semantic.c2Event) := by
  simp only [bodyEvents3,PModel.closed,List.map_append,sreads_append,List.map_cons,List.map_nil]
  simp [sreads,List.flatMap_map,List.flatMap_append,PModel.leafEvent,PModel.leaf,
    List.map_flatMap,List.flatMap_assoc,Function.comp_def,PModel.nodeEvent,Semantic.c2Event,Semantic.c2Leaf,SEvent.erase,
    PVSim.Round23.eventReads,frameAddress,Semantic.c2Address,
    AspisRR.Fixed.saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,
    AspisRR.Fixed.nodeAddress,flatMap_one,List.map_map]

theorem c2Code3_eval (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    eval H (c2Code3 x d h) =
      (sreads x (Semantic.tree x H d h),(Semantic.root x H d h,Semantic.tree x H d h)) := by
  simp only [c2Code3,eval_bind,readdress3_eval]
  rw [treeCode_eval3]
  simp only [eval]
  change ((sreads x (bodyEvents3 x (Semantic.c2Hash H) d h)).map
    (fun q => (Semantic.c2Address q.1,q.2)) ++ [],
    PModel.foldRow x (Semantic.c2Hash H) d h 0,
    (bodyEvents3 x (Semantic.c2Hash H) d h).map Semantic.c2Event) = _
  rw [body_c2_reads3,body_c2_events3]
  simp only [List.append_nil,Semantic.root]

#print axioms readdress3_eval
#print axioms c2Code3_eval
end PVSim.Causal
end
