import QueryOrder

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open V2.Sound.IOP
variable {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {att : Attempt D Q}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

structure WireRoots (b : Slice U8) (r : Values) : Prop where
  first : bytes (rootAt r.p 0).val = slice (bytes b.val) 16 32
  second : bytes (rootAt r.p 1).val = slice (bytes b.val) 73 32
  folded : bytes r.root.val = slice (bytes b.val) 10120 32

def LeavesAt (x : Bytes) (lines : Fin 21 → Line₁) (leaves : Leaves Bytes) :=
  ∀ j, let i := lines j
    openingsAt x j = (leaves.first i,leaves.second i,leaves.folded i.1)

theorem openingsAt_swapMagic (x : Bytes) (j : Fin 21) :
    openingsAt (Pin3Wire.swapMagic x) j = openingsAt x j := by
  unfold openingsAt
  dsimp only
  rw [Pin3Wire.swapMagic_slice_ge7 _ _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 _ _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 _ _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 _ _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 _ _ _ (by omega),
      Pin3Wire.swapMagic_slice_ge7 _ _ _ (by omega)]

theorem area_swapMagic {x used : Bytes} {start cap : ℕ} (hs : 7 ≤ start)
    (h : area x start cap used) : area (Pin3Wire.swapMagic x) start cap used := by
  obtain ⟨hl, heq⟩ := h
  exact ⟨hl, (Pin3Wire.swapMagic_slice_ge7 x start (32 * cap) hs).trans heq⟩

theorem word_swapMagic (x : Bytes) (o : ℕ) (ho : 7 ≤ o) :
    Payload.word (Pin3Wire.swapMagic x) o = Payload.word x o := by
  have hget : ∀ k, (Pin3Wire.swapMagic x)[o + k]? = x[o + k]? := fun k => by
    have h1 := congrArg (fun l => l[k]?) (Pin3Wire.swapMagic_drop_ge7 x o ho)
    simpa [List.getElem?_drop] using h1
  have h0 : (Pin3Wire.swapMagic x)[o]? = x[o]? := by simpa using hget 0
  unfold Payload.word
  rw [h0, hget 1, hget 2, hget 3]

theorem hints_swapMagic {x : Bytes} {lines : Fin 21 → Line₁}
    (h : hints x lines) : hints (Pin3Wire.swapMagic x) lines := by
  intro j k
  have hj := h j k
  unfold hint at hj ⊢
  rwa [word_swapMagic x _ (by omega)]

theorem source_nodes (h : SHA H) (src : Source H pub o b s ks r)
    (roots : WireRoots b r) (geo : hints (bytes b.val) r.lines)
    {stops : Stops} {data : Bytes} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (scan : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34)
      stops.scan r.p.queries)
    (packing : Packing (v2 basisF) (Game D m)) (query : QueryPacking D packing)
    (success : ∀ i, (Online.readCoins basisF D packing (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes) (consistent : LeavesAt (bytes b.val) r.lines leaves) :
    let t := Refine.history (pin3H H) (pin3Ks ks)
    let a := Online.attempt basisF D packing t log success leaves
    ∃ perm l c n, Run.Nodes D t a (Pin3Wire.swapMagic (bytes b.val)) perm l c n := by
  obtain ⟨pre,mid,order,_,_,trees⟩ := src.phases
  have len := src.wire.1.1
  rw [bytes_length] at len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨sorted,_,_,_,_,_,_,_,_,_,merges⟩ :=
    exact_openings h s b (by omega) r.p r.root r.lines src.sample.1 trees (pre ++ mid)
  rw [← order] at merges
  have merges' : OpeningMerges (Refine.history (pin3H H) (pin3Ks ks)) b r.p r.root r.lines sorted := by
    rw [← mapTrace_history]
    obtain ⟨c1, c2, c3, m1, m2, m3, a1, a2, a3⟩ := merges
    exact ⟨c1, c2, c3, merge_mapTrace m1, merge_mapTrace m2, merge_mapTrace m3, a1, a2, a3⟩
  obtain ⟨perm,align⟩ := query_order ord uniq ok scan src.sample.1 packing query success leaves
  have hnodes0 := node_match (att := Online.attempt basisF D packing (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)
    merges' (by
      have hr := recorded_roots log ok
      unfold ScriptRoots at hr ⊢
      rw [Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide),
          Pin3Wire.swapMagic_slice_ge7 _ 73 32 (by decide),
          Pin3Wire.swapMagic_slice_ge7 _ 10120 32 (by decide)] at hr
      exact hr)
    roots.first roots.second roots.folded perm ⟨align,consistent⟩ geo
  obtain ⟨c1, c2, c3, hnd⟩ := hnodes0
  refine ⟨perm, c1, c2, c3, ?_⟩
  refine ⟨fun j => (openingsAt_swapMagic _ _).trans (hnd.bytes j), ?_, ?_, ?_, ?_, ?_, hints_swapMagic hnd.geometry⟩
  · simpa only [openingsAt_swapMagic] using hnd.first
  · simpa only [openingsAt_swapMagic] using hnd.second
  · simpa only [openingsAt_swapMagic] using hnd.fold
  · rw [Pin3Wire.swapMagic_slice_ge7 _ 16 32 (by decide),
        Pin3Wire.swapMagic_slice_ge7 _ 73 32 (by decide),
        Pin3Wire.swapMagic_slice_ge7 _ 10120 32 (by decide)]
    exact hnd.roots
  · exact ⟨area_swapMagic (by decide) hnd.slots.1, area_swapMagic (by decide) hnd.slots.2.1,
      area_swapMagic (by decide) hnd.slots.2.2⟩

#print axioms source_nodes
end
end V2.Refine.OnlineProof
