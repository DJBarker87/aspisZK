import CoverPrescribedRows

/-! Symbolic semantic reconstruction after the two helper draws and C2 are
retained. No concrete prefix, tree or salt function is reduced. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PVSim PVSim.Causal PVSim.Prelude PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 300000
attribute [local irreducible] c2Code3 rowsCode3 stepCode3

theorem semantic_rebuild (x : AspisRR.Public) (attempt : Nat) (coins : Coins) (store : Store)
    (ready : Ready) (start : State) (H : Hash) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (z0 z1 : Semantic.Step) (tree : State × List SEvent)
    (e0 : (eval H (stepCode3 x start 0 0 [])).2 = z0)
    (e1 : (eval H (stepCode3 x z0.state 1 0 [])).2 = z1)
    (hs raw : List Q4) (hh : helper z0.value z1.value = .ok raw)
    (hp : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero)
    (et : (eval H (c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18)).2 = tree)
    (later : List Q4) (next : State)
    (ev : (eval H (rowsCode3 x (Semantic.payloads tree.1 (mask (restrictReady ready) hs)) 2 13 z1.state)).2.values = later)
    (es : (eval H (rowsCode3 x (Semantic.payloads tree.1 (mask (restrictReady ready) hs)) 2 13 z1.state)).2.state = next) :
    ∀ prior, ∃ sem,
      (eval H (semanticCode x attempt coins store ready start prior helper pad enc mask)).2.outcome = .success sem ∧
      sem.lambda = z0.value ∧ sem.chi = z1.value ∧ sem.later = later ∧ sem.state = next := by
  intro prior
  unfold semanticCode
  simp only [eval_bind,e0,e1,hh,hp,hlen,hsum,ne_eq,not_true_eq_false,ite_false,et,eval]
  exact ⟨_,rfl,rfl,rfl,ev,es⟩

end ManySpend.Cover
end
#print axioms ManySpend.Cover.semantic_rebuild
