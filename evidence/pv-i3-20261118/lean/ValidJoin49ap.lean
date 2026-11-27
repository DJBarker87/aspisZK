import ValidJoin49ao
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited CLink :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩
attribute [local irreducible] forestModelRows10

/-- Literal correspondence carries constructor equations, rows and table
metadata only. It contains no native registry-return equation. -/
def LiteralTable49 (R : alloc.vec.Vec CLink) : Prop :=
  R.val.length = 136 ∧ ∀ k, k < 136 → ∃ s link e,
    forestModelRows10[k]? = some s ∧ R.val[k]? = some link ∧ copyLinks.val[k]? = some e ∧
    LinkIs25 s (u16n9 k) link ∧
    (link.producer.row = s.producer_row ∧ link.consumer.row = s.consumer_row) ∧
    entryOk25 e s k = true ∧ LinkMatches25 e link

/-- A finite mathematical vector of the literal constructor links. The
existence proof uses tuple totality and never executes registry allocation. -/
theorem literal_table49 (platform : I1.PlatformWord64) : ∃ R, LiteralTable49 R := by
  classical
  let row : Fin 136 → PoolV1PairCopyRowLinkV1 := fun k => forestModelRows10.getD k.val dfltRow25
  let pick : Fin 136 → CLink := fun k => Classical.choose (literal_link_exists49 (row k) (u16n9 k.val))
  let L := List.ofFn pick
  let R : alloc.vec.Vec CLink := alloc.vec.Vec.from L (by simp only [L,List.length_ofFn]; scalar_tac)
  refine ⟨R,?_,?_⟩
  · change (List.ofFn pick).length = 136
    exact List.length_ofFn
  · intro k hk
    let f : Fin 136 := ⟨k,hk⟩
    have hpick := Classical.choose_spec (literal_link_exists49 (row f) (u16n9 k))
    have hsk : forestModelRows10[k]? = some (row f) := by
      have hb : k < forestModelRows10.length := by rw [forest_model_length10]; exact hk
      simp only [row,f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some]
    have hread : R.val[k]? = some (pick f) := by
      change (List.ofFn pick)[k]? = some (pick f)
      simp only [List.getElem?_ofFn,hk,↓reduceDIte]
      rfl
    have hel : k < copyLinks.val.length := by have := copyLinks.property; simpa using hk
    let e := copyLinks.val[k]'hel
    have hek : copyLinks.val[k]? = some e := List.getElem?_eq_getElem hel
    have hok := copy_links_table25
    simp only [List.all_eq_true,List.mem_range] at hok
    have hok' := hok k hk
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,hsk,hek] at hok'
    simp only [Option.getD_some] at hok'
    have hs : row f ∈ forestModelRows10 := List.mem_of_getElem? hsk
    obtain ⟨hr1,hr2,hpc,h8,hst⟩ := forest_rows_ok25 (row f) hs
    refine ⟨row f,pick f,e,hsk,hread,hek,hpick.1,hpick.2,hok',?_⟩
    exact link_matches25 platform e (row f) k hk (pick f) hpick.1 hok' hr1 hr2 hpc h8 hst

#print axioms literal_table49
end I3
