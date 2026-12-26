import rev.RevLeaves
import rev.RevRelations
import PermutedMerges
import MergedOpenings

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "m" => Record.excluded
local notation "bF" => basisF

private theorem pair_complete {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    {b : Slice U8} (len : 64472 ≤ b.val.length) {x : RowKeys} {p : Rows} {u : Locations}
    {a c : Layers} {r t : Block} {v w : Slice U8}
    (rows : LeafRows H true b x p u a c)
    (left : TreeData H u a r v) (right : TreeData H u c t w)
    (lv : v.val.length = 11104) (lw : w.val.length = 11104)
    (ev : sectionAt b 32440#usize 43544#usize = Result.ok v)
    (ew : sectionAt b 43544#usize 54648#usize = Result.ok w) :
    merged_tree_pair_f5 sha b x r t s = Result.ok (.Ok ()) := by
  obtain ⟨ix,buf,tmp,n,xs,tags,hn,hp,sp,pre,ord,fa,fc,_,run⟩ :=
    fill_leaves h s (by omega) r t rows 21 le_rfl
  obtain ⟨range,⟨pos,_⟩,_⟩ := bind_prefix pre u rows.index rows.small
  have safe : Safe (v,w) := ⟨lv.trans lw.symm,by
    change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 11136#usize⟩
  obtain ⟨ks,res,j,y,z,e,rep⟩ := pair_verdict_library H h s r t ix buf n (v,w) xs
    ⟨sp,ord,range,tags,hp (by decide),hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  have ok := report_success rep ord safe pos fa fc left (fun _ => right)
  subst res
  obtain ⟨i0,i1,i2,_⟩ := slot_addresses
  refine run.trans ?_
  unfold sectionAt at ev ew
  simp only [walk,↓reduceIte,merged_tree_pair_f5_loop]
  rw [loop]
  simp only [merged_tree_pair_f5_loop.body,keys_done,bind_ok,i0,i1,i2,ev,ew,e,Aeneas.Std.uncurry]

private theorem single_complete {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    {b : Slice U8} (len : 64472 ≤ b.val.length) {x : RowKeys} {p : Rows} {u : Locations}
    {a : Layers} {r : Block} {v : Slice U8}
    (rows : LeafRows H false b x p u a a) (left : TreeData H u a r v)
    (lv : v.val.length = 9824) (ev : sectionAt b 54648#usize 64472#usize = Result.ok v) :
    merged_tree_f5 sha b x r 2#usize s = Result.ok (.Ok ()) := by
  obtain ⟨ix,buf,tmp,n,xs,tags,hn,hp,sp,pre,ord,fa,fc,_,run⟩ :=
    fill_leaves h s (by omega) r r rows 21 le_rfl
  obtain ⟨range,⟨pos,_⟩,_⟩ := bind_prefix pre u rows.index rows.small
  have safe : Safe (v,v) := ⟨rfl,by
    change v.val.length + 32 < _; rw [lv,← UScalar.size_def]; exact UScalar.hSize 9856#usize⟩
  obtain ⟨ks,res,j,y,e,rep⟩ := single_verdict_library H h s r ix buf n (v,v) xs
    ⟨sp,ord,range,tags,hp (by decide),hn,safe,by change 32 ∣ v.val.length; rw [lv]; decide⟩
  have ok := report_success rep ord safe pos fa fc left (fun _ => left)
  subst res
  obtain ⟨_,_,i2,i3⟩ := slot_addresses
  have next : Usize.wrapping_add 2#usize 1#usize = 3#usize := usize_wrapping_add_eq _ _ _ rfl
  refine run.trans ?_
  unfold sectionAt at ev
  simp only [walk,Bool.false_eq_true,↓reduceIte,merged_tree_f5_loop]
  rw [loop]
  simp only [merged_tree_f5_loop.body,keys_done,bind_ok,bind_lift,next,i2,i3,ev,e,Aeneas.Std.uncurry]

private theorem openingsAt_swapMagic_m (x : Bytes) (k : Fin 21) :
    openingsAt (Pin3Wire.swapMagic x) k = openingsAt x k := by
  unfold openingsAt
  dsimp only
  rw [Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 x _ _ (by omega)]

private theorem area_swapMagic_m {x : Bytes} {off cap : ℕ} (ho : 7 ≤ off) {xs : Bytes}
    (h : area (Pin3Wire.swapMagic x) off cap xs) : area x off cap xs := by
  unfold area at h ⊢
  rwa [Pin3Wire.swapMagic_slice_ge7 x off (32 * cap) ho] at h

theorem merged_merkle_rev {Q : ℕ} {D : Geometry M F G} {H : Bytes → Block} (h : SHA H)
    {t : Exchange.Trace} (ht : TraceSound (pin3H H) t) {l : List (Fin Q)} {log : Run.Recorded t bF l}
    {success : ∀ i, (Online.readCoins bF D (v2Packing D) t log i).isSome}
    {leaves : Leaves Bytes} {b : Slice U8} {claims : Bytes} {stops : Stops} {z : RO.Digest}
    {p : PreparedF5W24} {g : BatchValues} {root : Block}
    (len : 64472 ≤ b.val.length)
    (prep : PreparedRevSpec D H t log success leaves (bytes b.val) claims stops z p g)
    (fold : bytes root.val = slice (bytes b.val) 10120 32)
    {a c v : Layers}
    (nodes : let r := Online.attempt bF D (v2Packing D) t log success leaves
      NodesOrd D t r (OnlineV2.ordOf t log (r.w .queries)) (Pin3Wire.swapMagic (bytes b.val)) a c v)
    (s : SolanaDigest) : merged_merkle_f5 sha b p root s = Result.ok (.Ok ()) := by
  let r := Online.attempt bF D (v2Packing D) t log success leaves
  let ord := OnlineV2.ordOf t log (r.w .queries)
  let slot := (IOP.order (r.w .queries)).trans ord.symm
  obtain ⟨x,perm,ex,packed⟩ := merged_rows p.queries
  obtain ⟨y,ey,fy⟩ := fold_keys x 0#usize (by decide)
  let u : Locations := fun i => (at21 p.queries (perm i)).val
  let w : Locations := fun i => u i / 4
  have small (i) : u i < 2^21 := by
    unfold u; rw [prep.queries_ord]; exact Fin.isLt _
  have mono : Monotone u := by
    intro i j le
    have e := packed_sorted _ _ ex le
    change (at21 x i).val ≤ (at21 x j).val at e
    rw [packed,packed,packedRows,packedRows] at e
    unfold u; omega
  have unpack (i) : unpacked (at21 x i) (u i) (perm i).val ∧
      unpacked (at21 y i) (w i) (perm i).val := by
    have hu := small i
    have eq : (at21 x i).val = 256*u i + (perm i).val := packed i
    rw [fy,UScalar.ofNatCore_val_eq,ite_eq_right (Nat.not_lt_zero i.val)]
    exact ⟨unpack_code _ _ _ eq (by omega) (perm i).isLt,
      unpack_code _ (u i/4) _ (row_fold _ _ _ eq (by omega) (perm i).isLt) (by omega) (perm i).isLt⟩
  let order' := perm.trans slot.symm
  have eq (i) : slot (order' i) = perm i := slot.apply_symm_apply _
  have same (i) : IOP.index D m r.w (order' i) = indexOrd D m r.w ord (perm i) := by
    unfold indexOrd IOP.index
    exact congrArg Subtype.val (Equiv.apply_symm_apply (IOP.order (r.w .queries)) (ord (perm i)))
  have full (i) : u i = loc D r (order' i) := by
    rw [loc,same]; exact prep.queries_ord _
  have folded (i) : w i = foldedLoc D r (order' i) := by
    rw [foldedLoc,same]; unfold w u; rw [prep.queries_ord,folded_index]
  change NodesOrd D t r ord (Pin3Wire.swapMagic (bytes b.val)) a c v at nodes
  have ht' : TraceSound H (Pin3Wire.mapTrace t) := traceSound_of_pin3H_mapTrace ht
  have first : Merge t (loc D r) (fun j => (openingsAt (bytes b.val) (slot j)).1)
      (r.script .copy 0).root a := by
    simpa only [openingsAt_swapMagic_m] using nodes.first
  have second : Merge t (loc D r) (fun j => (openingsAt (bytes b.val) (slot j)).2.1)
      (r.script .theta 0).root c := by
    simpa only [openingsAt_swapMagic_m] using nodes.second
  have third : Merge t (foldedLoc D r) (fun j => (openingsAt (bytes b.val) (slot j)).2.2)
      (r.script .fold₁ 0).root v := by
    simpa only [openingsAt_swapMagic_m] using nodes.fold
  have ma : Merge (Pin3Wire.mapTrace t) u (leafA true b ∘ perm) (r.script .copy 0).root a :=
    merge_mapTrace (reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).1) order' full
      (fun i => congrArg (fun j => (openingsAt (bytes b.val) j).1) (eq i).symm) first)
  have mc : Merge (Pin3Wire.mapTrace t) u (leafB b ∘ perm) (r.script .theta 0).root c :=
    merge_mapTrace (reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).2.1) order' full
      (fun i => congrArg (fun j => (openingsAt (bytes b.val) j).2.1) (eq i).symm) second)
  have mv : Merge (Pin3Wire.mapTrace t) w (leafA false b ∘ perm) (r.script .fold₁ 0).root v :=
    merge_mapTrace (reindex (d := fun j => (openingsAt (bytes b.val) (slot j)).2.2) order' folded
      (fun i => congrArg (fun j => (openingsAt (bytes b.val) j).2.2) (eq i).symm) third)
  obtain ⟨r0,r1,roots,e0,e1⟩ := prep.roots
  have root0 : rootAt p 0 = r0 := by rw [rootAt,roots]; rfl
  have root1 : rootAt p 1 = r1 := by rw [rootAt,roots]; rfl
  obtain ⟨sa,ea,la,ba⟩ := region b 32440#usize 43544#usize 11104 (by simp) (by simp; omega)
  obtain ⟨sc,ec,lc,bc⟩ := region b 43544#usize 54648#usize 11104 (by simp) (by simp; omega)
  obtain ⟨sv,ev,lv,bv⟩ := region b 54648#usize 64472#usize 9824 (by simp) (by simpa using len)
  have hr0 : octets (r.script .copy 0).root = slice (bytes b.val) 16 32 := by
    have := nodes.roots.1; rwa [Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide)] at this
  have hr1 : octets (r.script .theta 0).root = slice (bytes b.val) 73 32 := by
    have := nodes.roots.2.1; rwa [Pin3Wire.swapMagic_slice_ge7 _ 73 32 (by decide)] at this
  have hr2 : octets (r.script .fold₁ 0).root = slice (bytes b.val) 10120 32 := by
    have := nodes.roots.2.2; rwa [Pin3Wire.swapMagic_slice_ge7 _ 10120 32 (by decide)] at this
  have da := tree_data ht' ma (hr0.trans e0.symm) ba
    (reindex_area order' full (area_swapMagic_m (by decide) nodes.slots.1))
  have dc := tree_data ht' mc (hr1.trans e1.symm) bc
    (reindex_area order' full (area_swapMagic_m (by decide) nodes.slots.2.1))
  have dv := tree_data ht' mv (hr2.trans fold.symm) bv
    (reindex_area order' folded (area_swapMagic_m (by decide) nodes.slots.2.2))
  have pair := pair_complete h s len (x := x) (p := perm)
    ⟨fun j => (unpack j).1.2,fun j => (unpack j).1.1,small,mono,
      fun j => ht' _ _ (ma.leaves j).2,fun _ j => ht' _ _ (mc.leaves j).2⟩ da dc la lc ea ec
  have single := single_complete h s len (x := y) (p := perm)
    ⟨fun j => (unpack j).2.2,fun j => (unpack j).2.1,mv.range,
      fun _ _ le => Nat.div_le_div_right (mono le),fun j => ht' _ _ (mv.leaves j).2,by simp⟩ dv lv ev
  unfold openRange at ey
  simp only [merged_merkle_f5,ex,bind_ok,root_at p 0#usize (by simp),root_at p 1#usize (by simp),
    UScalar.ofNatCore_val_eq,QUERIES,ey,root0,root1,pair,single,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms merged_merkle_rev
end
end V2.Refine.Rev
