import AspisPrivacyCertificate63_67f

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Every nonempty native salt trace starts with the redundant binding.
The tail remains symbolic, including the fixed 262144-iteration call. -/
theorem saltTrace_head67 (H : Hash) (c : Context) (seed : State) (tag : Fin 256) :
    ∃ rest, saltTrace H c seed tag = bindingFrame c :: rest := by
  have range_added : List.range (2^18) = 0 :: (List.range (2^18-1)).map Nat.succ := by
    have range_core : List.range ((2^18-1)+1) = 0 :: (List.range (2^18-1)).map Nat.succ :=
      List.range_succ_eq_map
    simpa only [show (2^18-1)+1 = (2^18 : Nat) by decide] using range_core
  unfold saltTrace
  rw [range_added]
  simp only [List.flatMap_cons,List.cons_append,List.nil_append]
  exact ⟨_,rfl⟩

/-- Successful material contains a binding read followed by its redundant
reread. ADDED accepted_added names the reached success branch only. -/
theorem material_binding_duplicate67 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (ready : Ready)
    (accepted_added : (material H enc w c sec store).outcome = .Accepted ready) :
    ∃ before middle after_reads,
      (material H enc w c sec store).trace =
        before ++ bindingFrame c :: middle ++ bindingFrame c :: after_reads := by
  let m := Prelude.stream H false (answer H (maskFrame c sec.root)) 21375 initial
  let df := ExtraFrame.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c sec.root))
  let d := Prelude.stream H true (answer H df) 4096 initial
  have material_added := material_events H enc w c sec store
  change (material H enc w c sec store).trace =
    maskFrame c sec.root :: m.trace ++ (match m.value with
    | none => []
    | some _ => [sourceFrame c sec.root,bindingFrame c,df] ++ d.trace ++
      (match d.value with | none => [] | some _ => saltTrace H c sec.saltSeed 0x71 ++ saltTrace H c sec.saltSeed 0xf1)) at material_added
  cases hm : m.value with
  | none =>
    have impossible_added : (material H enc w c sec store).outcome = .Rejected .maskExhausted := by
      simp only [material,show (Prelude.stream H false (answer H (maskFrame c sec.root)) 21375 initial).value = none from hm]
    rw [impossible_added] at accepted_added
    cases accepted_added
  | some ms =>
    cases hd : d.value with
    | none =>
      have impossible_added : (material H enc w c sec store).outcome = .Rejected .dExhausted := by
        simp only [material,show (Prelude.stream H false (answer H (maskFrame c sec.root)) 21375 initial).value = some ms from hm,
          show (Prelude.stream H true (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c sec.root)))) 4096 initial).value = none from hd]
      rw [impossible_added] at accepted_added
      cases accepted_added
    | some ds =>
      obtain ⟨tail_added,salt_added⟩ := saltTrace_head67 H c sec.saltSeed 0x71
      rw [hm,hd,salt_added] at material_added
      refine ⟨maskFrame c sec.root :: m.trace ++ [sourceFrame c sec.root],
        df :: d.trace,tail_added ++ saltTrace H c sec.saltSeed 0xf1,?_⟩
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using material_added

/-- The duplicate is a cache hit in the exact chronological material log,
for every initial oracle cache. No key-equality or collision hypothesis. -/
theorem material_binding_cached67 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (ready : Ready)
    (accepted_added : (material H enc w c sec store).outcome = .Accepted ready)
    (initial_added : Bytes → Option State) :
    ∃ before middle after_reads,
      (material H enc w c sec store).trace =
        before ++ bindingFrame c :: middle ++ bindingFrame c :: after_reads ∧
      cacheAfter67 initial_added (reads H (before ++ bindingFrame c :: middle))
        (bindingFrame c).address ≠ none := by
  obtain ⟨before,middle,after_reads,log_added⟩ := material_binding_duplicate67 H enc w c sec store ready accepted_added
  refine ⟨before,middle,after_reads,log_added,(cached_read_iff67 _ _ _).2 (Or.inr ?_)⟩
  refine ⟨((bindingFrame c).address,answer H (bindingFrame c)),?_,rfl⟩
  simp only [reads,List.map_append,List.map_cons]
  exact List.mem_append_right _ List.mem_cons_self

#print axioms saltTrace_head67
#print axioms material_binding_duplicate67
#print axioms material_binding_cached67
end PTOP.AspisPrivacyCertificate62
