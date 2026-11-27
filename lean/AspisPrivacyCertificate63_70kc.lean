import AspisPrivacyCertificate63_70jt
import AspisPrivacyCertificate63_70jw
import AspisPrivacyCertificate63_70jx
import AspisPrivacyCertificate63_70jz
import AspisPrivacyCertificate63_70jv
import AspisPrivacyCertificate63_70ju
import AspisPrivacyCertificate63_70jq
import AspisPrivacyCertificate63_70gx
import AspisPrivacyCertificate63_70fm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

/-- The arithmetic advance/successor join, for an arbitrary original block
ordinal. The actual successor point keeps its reached attempt; original
source safety identifies it with the original producer's attempt. -/
theorem arithmetic_advance_successor_join70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u)
    (precheck : publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true)
    (k : Nat) (p q : ArithPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store)
    (producer_attempt : p.attempt = k) (equal_added : p.z.advanced = q.z.before) :
    q.attempt = k ∧ q.row = p.row+1 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let domain := sourceWhole35 s store (cut38 store) (fun j => u (.inl j)) sigma
  have safe := good_source_safe65 s0 store publish0 Dc67 x u gu
  have injective := source_injective35 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added safe
  have first_excluded (p q : ArithPoint36s H s store) : p.z.advanced ≠ q.pre.material.semantic.state := by
    obtain ⟨rail,attempt,cap,endpoint⟩ := arithmetic_entry_rail70 s store (cut38 store)
      (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached q.pre
    have member := List.mem_of_getElem? p.seen
    have pa := row_chain_answers35 s.publicInput H 15 _ _ (arithmetic_rows_chain35 H s p.attempt p.target p.pre) p.z member
    have pd := source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck
      p.attempt p.target p.reached p.pre p.z member
    intro equal
    have value : H (advanceInput p.z.absorbed) = H (advanceInput (H (semanticAbsorb36s rail 14))) :=
      pa.2.2.symm.trans (equal.trans endpoint)
    have same := injective pd.2 (rail.reads.2 14 (by omega)).2 value
    have excluded := source_semantic_arithmetic_raw_ne_lt15_36s s store (cut38 store)
      (fun j => u (.inl j)) sigma guard_added precheck safe rail p.attempt p.target p.reached p.pre
      14 p.row (by omega) (by omega) p.z p.seen ⟨2,by omega⟩ ⟨2,by omega⟩
    exact excluded same.symm
  have successor (p q : ArithPoint36s H s store) (equal : p.z.advanced = q.z.before) :
      p.attempt = q.attempt ∧ q.row = p.row+1 := by
    have keys := row_chain_advance_successor70 s.publicInput H domain injective 15
      p.pre.material.semantic.state q.pre.material.semantic.state _ _
      (arithmetic_rows_chain35 H s p.attempt p.target p.pre) (arithmetic_rows_chain35 H s q.attempt q.target q.pre)
      (source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck p.attempt p.target p.reached p.pre)
      (source_arithmetic_rows_domain35 s store (cut38 store) (fun j => u (.inl j)) sigma precheck q.attempt q.target q.reached q.pre)
      p.row q.row p.z q.z p.seen q.seen
      (arithmetic_rows_bounds35 H s p.attempt p.target p.pre p.z (List.mem_of_getElem? p.seen)).2
      (fun z hz => (arithmetic_rows_bounds35 H s q.attempt q.target q.pre z hz).2)
      (first_excluded p q) equal
    exact ⟨source_arithmetic_entry_key35 s store (cut38 store) (fun j => u (.inl j)) sigma guard_added precheck safe
      p.attempt q.attempt p.target q.target p.reached q.reached p.pre q.pre keys.1,keys.2⟩
  have joined := successor p q equal_added
  exact ⟨joined.1.symm.trans producer_attempt,joined.2⟩

#print axioms arithmetic_advance_successor_join70
end PTOP.AspisPrivacyCertificate62
