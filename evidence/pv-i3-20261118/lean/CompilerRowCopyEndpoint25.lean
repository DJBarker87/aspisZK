import CompilerRowCopyLegacyLoop25
import CompilerRowRegistryPositional24
import TranslatedTagged12
import TupleSmallTweak12
import RegistryPath9
import RegistrySearch10
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

theorem cast_usize_val25 (x : U16) : (UScalar.cast .Usize x).val = x.val := by
  have hb : x.val < 65536 := by scalar_tac
  rcases System.Platform.numBits_eq with h | h <;>
    simp [UScalar.cast_val_eq,UScalarTy.numBits,h] <;> omega

theorem from_eq_cast25 (x : U16) : core.convert.num.FromUsizeU16.from x = UScalar.cast .Usize x := by
  apply UScalar.eq_of_val_eq
  rw [cast_usize_val25]
  exact core.convert.num.FromUsizeU16.from_val_eq x

/-- Tag of the registry link with id `id`. -/
def tagOf25 (id : U16) : U32 :=
  POOL_V1_PAIR_COPY_TAG_BASE_V1.wrapping_add (core.convert.num.FromU32U16.from id)

/-- Statement of one registry link: id, tag, kind, weight and the two emitted `tuple_cells` equations
(forest version) with the per-kind parameters, at the scheduled rows. -/
def LinkIs25 (s : PoolV1PairCopyRowLinkV1) (id : U16) (link : PoolV1PairCopyLinkV1) : Prop :=
  link.id = id ∧ link.tag = tagOf25 id ∧ link.kind = s.kind ∧ link.weight = wOfKind25 s.kind ∧
  aspis_statement.pool_v1.pair_forest_trace.tuple_cells (UScalar.cast .Usize s.producer_row)
    (params25 s).ps (params25 s).pc (params25 s).pt = ok link.producer ∧
  aspis_statement.pool_v1.pair_forest_trace.tuple_cells (UScalar.cast .Usize s.consumer_row)
    (params25 s).cs (params25 s).cc (params25 s).ct = ok link.consumer

theorem tuple_cells_tagged25 (platform : I1.PlatformWord64) (row start count : Usize) tweak tuple
    (hr : row.val < 1024)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count tweak = ok tuple) :
    aspis_statement.pool_v1.pair_trace.tuple_cells (UScalar.cast .Usize tuple.row) start count tweak = ok tuple := by
  have old := h
  rw [legacy_tuple_cells_eq_forest10] at old
  obtain ⟨limbs,hl,he⟩ := tuple_cells_bank row start count tweak tuple old
  have eq : UScalar.cast .Usize tuple.row = row := by
    rw [he]
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
    rw [show row.val % 2^UScalarTy.U16.numBits = row.val by simp only [UScalarTy.numBits]; omega]
    rw [Nat.mod_eq_of_lt (by omega)]
  simpa only [eq] using h

/-- Translation of a legacy endpoint tuple keeps it a `tuple_cells` output at the shifted row. -/
theorem translate_endpoint25 (platform : I1.PlatformWord64) (row start count : Usize) (tweak : Bool)
    (old out : PoolV1PairCopyTupleV1) (hr : row.val < 976) (hc : count.val ≤ 16)
    (h8 : tweak = true → count = 8#usize ∧ row.val < 864)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count tweak = ok old)
    (ht : translate_aux_tuple old = ok out) :
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells (UScalar.cast .Usize out.row) start count tweak = ok out := by
  cases tweak
  · have := translated_tagged_cells12 platform row start count old out hr hc h ht
    rw [legacy_tuple_cells_eq_forest10] at this
    exact this
  · obtain ⟨hcount,hsmall⟩ := h8 rfl
    subst hcount
    have hid := tuple_small8_tweak12 platform row start true old hsmall h
    have eq : out = old := Result.ok_injective (ht.symm.trans hid)
    subst eq
    have := tuple_cells_tagged25 platform row start 8#usize true out (by omega) h
    rw [legacy_tuple_cells_eq_forest10] at this
    exact this

theorem first_link_kind25 (legacy : Slice PoolV1PairCopyLinkV1) (kind : PoolV1PairCopyRowLinkKindV1)
    (found : Usize) (h : first_link_of_kind legacy kind = ok (some found)) :
    ∃ hb : found.val < legacy.val.length, (legacy.val[found.val]'hb).kind = kind := by
  unfold first_link_of_kind at h
  have key := I1.loop_return_invariant
    (fun idx => first_link_of_kind_loop.body legacy kind idx) (fun _ => True)
    (fun r => ∀ f, r = some f → ∃ hb : f.val < legacy.val.length, (legacy.val[f.val]'hb).kind = kind)
    (by
      intro idx _ cf hcf
      unfold first_link_of_kind_loop.body at hcf
      by_cases hit : idx < Slice.len legacy
      · simp only [hit,↓reduceIte] at hcf
        obtain ⟨x,hx,hcf⟩ := I1.bind_returns _ _ _ hcf
        obtain ⟨hb,hxe⟩ := slice_index_read24 legacy idx x hx
        rw [native_kind_eq10] at hcf
        simp only [bind_tc_eq,bind_ok] at hcf
        by_cases heq : x.kind = kind
        · simp only [heq,decide_true,↓reduceIte] at hcf
          cases Result.ok_injective hcf
          intro f hf
          have hf' : idx = f := Option.some.inj hf
          subst hf'
          refine ⟨hb,?_⟩
          have hg : legacy.val[idx.val]! = legacy.val[idx.val]'hb := getElem!_pos legacy.val idx.val hb
          rw [← hg,← hxe]
          exact heq
        · simp only [heq,decide_false,Bool.false_eq_true,↓reduceIte,lift,bind_tc_eq,bind_ok] at hcf
          cases Result.ok_injective hcf
          trivial
      · simp only [hit,↓reduceIte] at hcf
        cases Result.ok_injective hcf
        intro f hf
        simp at hf)
    0#usize trivial _ h
  exact key found rfl

theorem usize_ofNat_lit25 : (8#usize).val = 8 := by simp

/-- The numeric side conditions of the legacy rows used by the forest registry. -/
def legPn25 (r : PoolV1PairCopyRowLinkV1) : Nat :=
  match r.kind with
  | .OwnerOutput => 11
  | .NullifierKey => 12
  | .InputSaltHead => 44
  | .InputSaltTail => 60
  | .ConservationInput => 960
  | .ConservationRecipient => 962
  | .ConservationChange => 964
  | .ConservationPartial => 966
  | .InputSecondCommitment => 64
  | .OutputSecondCommitment => 523
  | .OutputPairFirst => 475
  | .OutputPairFirstWithdrawal => 523
  | .OutputPairSecond => 970
  | _ => r.producer_row.val

def legCn25 (r : PoolV1PairCopyRowLinkV1) : Nat :=
  match r.kind with
  | .OwnerOutput => 28
  | .NullifierKey => 412
  | .InputSaltHead => 428
  | .InputSaltTail => 428
  | .ConservationInput => 966
  | .ConservationRecipient => 966
  | .ConservationChange => 967
  | .ConservationPartial => 967
  | .InputSecondCommitment => 969
  | .InputSelectedSide => 969
  | .OutputSecondCommitment => 970
  | .OutputPairFirst => 540
  | .OutputPairFirstWithdrawal => 540
  | .OutputPairSecond => 528
  | _ => r.consumer_row.val

theorem legP25_val (r : PoolV1PairCopyRowLinkV1) : (legP25 r).val = legPn25 r := by
  cases hk : r.kind <;> simp only [legP25,legPn25,hk] <;> first | rfl | exact cast_usize_val25 _

theorem legC25_val (r : PoolV1PairCopyRowLinkV1) : (legC25 r).val = legCn25 r := by
  cases hk : r.kind <;> simp only [legC25,legCn25,hk] <;> first | rfl | exact cast_usize_val25 _

theorem legacy_rows_ok25 : ∀ r ∈ legacyRows10,
    legPn25 r < 976 ∧ legCn25 r < 976 ∧ (params25 r).pc.val ≤ 16 ∧ (params25 r).cc.val ≤ 16 ∧
    ((params25 r).pt = true → (params25 r).pc = 8#usize ∧ legPn25 r < 864) ∧
    ((params25 r).ct = true → (params25 r).cc = 8#usize ∧ legCn25 r < 864) := by
  decide +kernel

#print axioms cast_usize_val25
#print axioms from_eq_cast25
#print axioms tuple_cells_tagged25
#print axioms translate_endpoint25
#print axioms first_link_kind25
#print axioms legP25_val
#print axioms legC25_val
#print axioms legacy_rows_ok25
end I3
