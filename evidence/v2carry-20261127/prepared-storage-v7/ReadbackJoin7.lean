import PathSource7
import PathBranches6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- One Parts return, its writers, and physical readbacks at the same addresses. -/
theorem native_readback_join (platform : I1.PlatformWord64) w p sb lb mb
    (h : NativeStorage w p sb lb mb) :
    ∃ pt cur left right,
      parts w p = ok pt ∧ path_arrays w p = ok (cur,left,right) ∧
      (∀ n : Usize, n.val < 57 → rust_writer_chain w p n = ok pt.blocks.val[n.val]!) ∧
      (∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l) ∧
      (∀ c r k : Usize, c.val < 16 → r.val < 912 → k.val = c.val*1024+r.val →
        (((bankByKind sb lb (registryBankKind r.val))[c.val]!).val[r.val]!) =
          (pt.blocks.val[r.val/16]!)[(r.val%16)*16+c.val]!) ∧
      (∀ c r k : Usize, c.val < 16 → 912 ≤ r.val → r.val < 1008 →
        k.val = c.val*1024+r.val →
        (((bankByKind sb lb (registryBankKind r.val))[c.val]!).val[r.val]!) =
          pt.path[(r.val-912)*16+c.val]!) := by
  have original := h
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := h
  obtain ⟨pt,st,lt,m,limit,hpt,rest⟩ := hraw
  obtain ⟨hlen,hblocks,cur,left,right,harr,hpath⟩ := parts_read platform w p pt hpt
  refine ⟨pt,cur,left,right,hpt,harr,hblocks,path_block_read platform _ _ _ _ _ hpath,?_,?_⟩
  · intro c r k hc hr hk
    obtain ⟨pt',hpt',read⟩ := native_registry_block_read platform w p sb lb mb original c r k hc hr hk
    have eq : pt' = pt := Result.ok_injective (hpt'.symm.trans hpt)
    simpa only [eq] using read
  · intro c r k hc hr ha hk
    obtain ⟨pt',hpt',read⟩ := native_registry_path_read platform w p sb lb mb original c r k hc hr ha hk
    have eq : pt' = pt := Result.ok_injective (hpt'.symm.trans hpt)
    simpa only [eq] using read

inductive PathSide7 where | current | left | right

def pathColumn7 : PathSide7 → Nat → Nat
  | .current,k => 1+k
  | .left,k => k
  | .right,k => 8+k

def pathPhysicalRow7 : PathSide7 → Nat → Nat
  | .current,l => 912+pathRow l
  | .left,l | .right,l => 913+pathRow l

def pathWord7 (cur left right : Array (Array U32 8#usize) 24#usize)
    (side : PathSide7) (l k : Nat) : U32 :=
  match side with
  | .current => (cur[l]!)[k]!
  | .left => (left[l]!)[k]!
  | .right => (right[l]!)[k]!

/-- Endpoint addresses, with no guessed selector and no second execution. -/
theorem path_endpoint_read7 (platform : I1.PlatformWord64) w p sb lb mb pt cur left right
    (hs : NativeStorage w p sb lb mb) (hpt : parts w p = ok pt)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    (side : PathSide7) (l lane : Nat) (hl : l < 24) (hlane : lane < 8)
    (c r k : Usize) (hc : c.val = pathColumn7 side lane)
    (hr : r.val = pathPhysicalRow7 side l) (hk : k.val = c.val*1024+r.val) :
    (((bankByKind sb lb (registryBankKind r.val))[c.val]!).val[r.val]!) =
      pathWord7 cur left right side l lane := by
  have rb : pathRow l ≤ 93 := by unfold pathRow; omega
  have rlo : 912 ≤ r.val := by cases side <;> simp_all [pathPhysicalRow7] <;> omega
  have rhi : r.val < 1008 := by cases side <;> simp_all [pathPhysicalRow7] <;> omega
  have cb : c.val < 16 := by cases side <;> simp_all [pathColumn7] <;> omega
  obtain ⟨pt',hpt',read⟩ := native_registry_path_read platform w p sb lb mb hs c r k cb rlo rhi hk
  have eq : pt' = pt := Result.ok_injective (hpt'.symm.trans hpt)
  subst pt'
  have cells := (hpath l hl).2 lane hlane
  rw [read]
  cases side <;> simp only [pathWord7,pathColumn7,pathPhysicalRow7] at hc hr ⊢
  · have addr : (r.val-912)*16+c.val = pathBase l+1+lane := by rw [hr,hc]; simp [pathBase]; omega
    rw [addr]; exact cells.1
  · have addr : (r.val-912)*16+c.val = pathBase l+16+lane := by rw [hr,hc]; simp [pathBase]; omega
    rw [addr]; exact cells.2.1
  · have addr : (r.val-912)*16+c.val = pathBase l+24+lane := by rw [hr,hc]; simp [pathBase]; omega
    rw [addr]; exact cells.2.2

#print axioms native_readback_join
#print axioms path_endpoint_read7
end I2
