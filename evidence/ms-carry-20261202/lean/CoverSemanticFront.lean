import CoverSemanticRebuild

/-! Isolate the oracle extension behind an opaque theorem before instantiating
it at the long native front. This avoids kernel reduction of that front. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
attribute [local irreducible] rowsCode3 stepCode3 c2Code3

theorem semantic_front {O : Type} (x : AspisRR.Public) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (start : State) (J : Hash)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (z0 z1 : Semantic.Step)
    (e0 : (eval J (stepCode3 x start 0 0 [])).2 = z0)
    (e1 : (eval J (stepCode3 x z0.state 1 0 [])).2 = z1)
    (raw hs : List Q4) (hh : helper z0.value z1.value = .ok raw) (hp : pad raw = .ok hs)
    (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero)
    (front : Program Bytes State O)
    (sub0 : ∀ av ∈ (eval J (stepCode3 x start 0 0 [])).1, av ∈ (eval J front).1)
    (sub1 : ∀ av ∈ (eval J (stepCode3 x z0.state 1 0 [])).1, av ∈ (eval J front).1)
    (subt : ∀ av ∈ (eval J (c2Code3 x
      (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).1,
      av ∈ (eval J front).1)
    (fresh : BeforeSemanticRow 2 (eval J front).1)
    (later : List Q4) (laterLength : later.length = 13) (next : State)
    (room : 2*((eval J front).1.length+3*later.length) < 2^128) :
    ∃ K : Hash, eval K front = eval J front ∧
      ∀ prior, ∃ sem,
        (eval K (semanticCode x attempt coins store ready start prior helper pad enc mask)).2.outcome = .success sem ∧
        sem.lambda = z0.value ∧ sem.chi = z1.value ∧ sem.later = later ∧ sem.state = next := by
  let tree2 := c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18
  let payload := Semantic.payloads (eval J tree2).2.1 (mask (restrictReady ready) hs)
  obtain ⟨K,hfront,hvalues,hstate⟩ := prescribed_rows x payload later 2 z1.state next J front
    fresh (by omega) (fun j hj hb => prefix_payload_width35 _ _ j hj (by omega)) room
  have keep0 := contained_eval_preserved J K _ front sub0 (congrArg Prod.fst hfront)
  have keep1 := contained_eval_preserved J K _ front sub1 (congrArg Prod.fst hfront)
  have keepTree := contained_eval_preserved J K _ front subt (congrArg Prod.fst hfront)
  have stateEq : (eval K (rowsCode3 x payload 2 13 z1.state)).2.state = next := by
    have nonempty : later ≠ [] := by intro e; rw [e] at laterLength; cases laterLength
    simpa only [laterLength,if_neg nonempty] using hstate
  rw [laterLength] at hvalues
  refine ⟨K,hfront,?_⟩
  exact semantic_rebuild x attempt coins store ready start K helper pad enc mask z0 z1 (eval J tree2).2
    ((congrArg Prod.snd keep0).trans e0) ((congrArg Prod.snd keep1).trans e1)
    hs raw hh hp hlen hsum (congrArg Prod.snd keepTree) later next hvalues stateEq

end ManySpend.Cover
end
#print axioms ManySpend.Cover.semantic_front
