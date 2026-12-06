import CausalC2Code3
import CausalGuard

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Continuation after the received semantic start. Every cut retains the
prior before any C2 ask. Arithmetic callbacks are explicit pure parameters. -/
def semanticCode (x : Public) (a : Nat) (c : Coins) (store : Store) (r : Ready)
    (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) : Program Bytes State Semantic.Run :=
  bind (stepCode3 x s 0 0 []) fun z0 =>
  bind (stepCode3 x z0.state 1 0 []) fun z1 =>
  let before := prior ++ z0.events ++ z1.events
  let stop := fun why => Semantic.Run.mk c store before (.stopped why)
  match helper z0.value z1.value with
  | .error why => .done (stop (.helper why))
  | .ok raw => match pad raw with
    | .error _ => .done (stop .padding)
    | .ok hs =>
      if hs.length ≠ 1024 then .done (stop .helperLength) else
      if Semantic.sum hs ≠ Semantic.zero then .done (stop .helperSum) else
      let rr := restrictReady r
      bind (c2Code3 x (Semantic.c2Input a r hs (fun _ => enc rr)) 18) fun b =>
      bind (rowsCode3 x (Semantic.payloads b.1 (mask rr hs)) 2 13 z1.state) fun z =>
      .done ⟨c,store,before ++ b.2.map (fun e => .structured (relocate before.length e)) ++ z.events,
        .success ⟨z0.value,z1.value,z.values,hs,b.1,z.state,z.nextRow⟩⟩

/-- Direct-style continuation with the same received start and prior. -/
def semanticFrom3 (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store) (r : Ready)
    (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) : Semantic.Run :=
  let z0 := Semantic.step x H s 0 0 []
  let z1 := Semantic.step x H z0.state 1 0 []
  let before := prior ++ z0.events ++ z1.events
  let stop := fun why => Semantic.Run.mk c store before (.stopped why)
  match helper z0.value z1.value with
  | .error why => stop (.helper why)
  | .ok raw => match pad raw with
    | .error _ => stop .padding
    | .ok hs =>
      if hs.length ≠ 1024 then stop .helperLength else
      if Semantic.sum hs ≠ Semantic.zero then stop .helperSum else
      let rr := restrictReady r
      let d := Semantic.c2Input a r hs (fun _ => enc rr)
      let b := Semantic.tree x H d 18
      let root := Semantic.root x H d 18
      let z := Semantic.rows x H (Semantic.payloads root (mask rr hs)) 2 13 z1.state
      ⟨c,store,before ++ b.map (fun e => .structured (relocate before.length e)) ++ z.events,
        .success ⟨z0.value,z1.value,z.values,hs,root,z.state,z.nextRow⟩⟩

/-- The suffix trace omits the already-read prior. No success hypothesis. -/
theorem semanticCode_eval (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    eval H (semanticCode x a c store r s prior helper pad enc mask) =
      let v := semanticFrom3 x H a c store r s prior helper pad enc mask
      (ereads3 x H (v.events.drop prior.length),v) := by
  simp only [semanticCode,eval_bind,stepCode3_eval]
  unfold semanticFrom3
  split <;> rename_i hh
  · simp_all [eval,ereads3,List.flatMap_append,List.append_assoc]
  · split
    · simp_all [eval,ereads3,List.flatMap_append,List.append_assoc]
    · split
      · simp_all [eval,ereads3,List.flatMap_append,List.append_assoc]
      · split
        · simp_all [eval,ereads3,List.flatMap_append,List.append_assoc]
        · simp_all [eval_bind,c2Code3_eval,rowsCode3_eval,eval,ereads3,List.flatMap_append,
            List.append_assoc,List.flatMap_map,PreludeJoin.eventReads,relocate_erases,sreads]

theorem c2Code3_finite_general (x : Public) (a : Nat) (r : Ready) (hs : List Semantic.Q)
    (enc : Semantic.EncodeC2) (height n : Nat) (hb : PModel.width height 0 ≤ n) :
    c2Code3 x (Semantic.c2Input a (finiteReady r n) hs enc) height =
      c2Code3 x (Semantic.c2Input a r hs (fun _ => enc (finiteReady r n))) height := by
  unfold c2Code3
  have ht : treeBodyCode3 x (Semantic.c2Input a (finiteReady r n) hs enc) height =
      treeBodyCode3 x (Semantic.c2Input a r hs (fun _ => enc (finiteReady r n))) height := by
    apply treeBodyCode3_congr
    · rfl
    · intro i hi; rfl
    · intro i hi
      exact finiteSalts_lookup r.c2Salt n i (Nat.lt_of_lt_of_le hi hb)
  rw [ht]

theorem semanticCode_finite (x : Public) (a : Nat) (c : Coins) (store : Store) (r : Ready)
    (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    semanticCode x a c store (finiteReady r) s prior helper pad enc mask =
      semanticCode x a c store r s prior helper pad enc mask := by
  unfold semanticCode
  apply congrArg (fun k => bind (stepCode3 x s 0 0 []) k)
  funext z0
  apply congrArg (fun k => bind (stepCode3 x z0.state 1 0 []) k)
  funext z1
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [restrict_finite]
          rw [c2Code3_finite_general x a r _ (fun _ => enc (restrictReady r)) 18 (2^18)
            (Nat.le_refl _)]

#print axioms c2Code3_finite_general
#print axioms semanticCode_finite
#print axioms semanticCode_eval
end PVSim.Causal
end
