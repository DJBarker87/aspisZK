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

theorem source_nodes (h : SHA H) (src : Source H pub o b s ks r)
    (roots : WireRoots b r) (geo : hints (bytes b.val) r.lines)
    {stops : Stops} {data : Bytes} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) (bytes b.val) r.claims stops data = some z)
    (scan : ScanTest (Refine.history H ks) (absorbed (Refine.history H ks) (script log) 34)
      stops.scan r.p.queries)
    (packing : Packing (v2 basisF) (Game D m)) (query : QueryPacking D packing)
    (success : ∀ i, (Online.readCoins basisF D packing (Refine.history H ks) log i).isSome)
    (leaves : Leaves Bytes) (consistent : LeavesAt (bytes b.val) r.lines leaves) :
    let t := Refine.history H ks
    let a := Online.attempt basisF D packing t log success leaves
    ∃ perm l c n, Run.Nodes D t a (bytes b.val) perm l c n := by
  obtain ⟨pre,mid,order,_,_,trees⟩ := src.phases
  have len := src.wire.1.1
  rw [bytes_length] at len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨sorted,_,_,_,_,_,_,_,_,_,merges⟩ :=
    exact_openings h s b (by omega) r.p r.root r.lines src.sample.1 trees (pre ++ mid)
  rw [← order] at merges
  obtain ⟨perm,align⟩ := query_order ord uniq ok scan src.sample.1 packing query success leaves
  exact ⟨perm,node_match (att := Online.attempt basisF D packing (Refine.history H ks) log success leaves)
    merges (recorded_roots log ok) roots.first roots.second roots.folded perm ⟨align,consistent⟩ geo⟩

#print axioms source_nodes
end
end V2.Refine.OnlineProof
