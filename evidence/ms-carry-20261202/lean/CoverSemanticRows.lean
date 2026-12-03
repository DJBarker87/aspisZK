import CoverTranscriptParts
import V1PrefixCoverage

/-! Individual byte addresses need only one successful helper pair, not
clearance of the public simulator's own pair. This covers the C2-root absorb
and all empty semantic rows through row 13. Field-bearing rows stay open. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] ComposeP.addresses readSet guarded33 treeCode c2Code3 PModel.offset

/-- The field challenge and next running state are separate received answers. -/
theorem step_value_state_path (x : AspisRR.Public) (s squeeze v : State) (row : Nat)
    (tag : Fin 256) (payload : Bytes) :
    ∃ out, PPath (stepCode3 x s row tag payload) 3 out ∧
      out.value = Semantic.sample squeeze ∧ out.state = v := by
  let out : Semantic.Step := ⟨v,Semantic.sample squeeze,
    [answeredQuery (.semantic s row tag payload) 0,answeredQuery (.challenge 0) squeeze,
      answeredQuery (.advance 0) v]⟩
  exact ⟨out,PPath.ask _ _ 0 (PPath.ask _ _ squeeze (PPath.ask _ _ v (PPath.done out))),rfl,rfl⟩

/-- Each semantic row can receive an independently prescribed prior state. -/
theorem rows_absorb_mem (x : AspisRR.Public) (payload : Nat → Fin 256 × Bytes)
    (v : State) (i n row : Nat) (hi : i < n) :
    frameAddress x (.semantic v (row+i) (payload (row+i)).1 (payload (row+i)).2) ∈
      ComposeP.addresses (3*i+1) (rowsCode3 x payload row n v) := by
  induction i generalizing row n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_add]
      unfold rowsCode3
      apply byte_bind_left
      exact step_absorb_mem x v row (payload row).1 (payload row).2 0
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold rowsCode3
      obtain ⟨out,hout,hstate⟩ := step_state_path x v v row (payload row).1 (payload row).2
      rw [show 3*(i+1)+1 = 3+(3*i+1) by omega]
      apply byte_bind_cont hout
      apply byte_bind_left
      rw [hstate]
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ih (row := row+1) (n := n) (by omega)

/-- A C2 tree has any prescribed root on its all-answer path. -/
theorem c2_root_path (x : AspisRR.Public) (d : PModel.Input) (h : Nat) (root : State) :
    ∃ out, PPath (c2Code3 x d h) (PModel.offset h (h+1)) out ∧ out.1 = root := by
  let H : Hash := fun _ => root
  have path := ppath_eval44 H (c2Code3 x d h)
  have len : (eval H (c2Code3 x d h)).1.length = PModel.offset h (h+1) :=
    native_tree_count36s x H d .c2 h
  rw [len] at path
  refine ⟨_,path,?_⟩
  rw [c2Code3_eval]
  cases h <;> rfl

/-- The arbitrary-root row and empty rows need only some valid helper pair. -/
theorem semantic_simple_mem (x : AspisRR.Public) (a : Nat) (c : Coins) (store : Store)
    (ready : Ready) (v root : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (lambda chi : State) (raw hs : List Semantic.Q)
    (hh : helper (Semantic.sample lambda) (Semantic.sample chi) = .ok raw)
    (hp : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero)
    (row : Nat) (lo : 2 ≤ row) (hi : row < 14) :
    let payload : Fin 256 × Bytes := if row = 2 then (1,bytes root) else (0,[])
    frameAddress x (.semantic v row payload.1 payload.2) ∈
      ComposeP.addresses (3+(3+(PModel.offset 18 19+(3*(row-2)+1))))
        (semanticCode x a c store ready v prior helper pad enc mask) := by
  intro payload
  obtain ⟨z0,p0,e0,s0⟩ := step_value_state_path x v lambda v 0 0 []
  obtain ⟨z1,p1,e1,s1⟩ := step_value_state_path x z0.state chi v 1 0 []
  unfold semanticCode
  apply byte_bind_cont p0 _ (3+(PModel.offset 18 19+(3*(row-2)+1)))
  apply byte_bind_cont p1 _ (PModel.offset 18 19+(3*(row-2)+1))
  simp only [e0,e1,hh,hp,hlen,hsum,ne_eq,not_true_eq_false,ite_false]
  obtain ⟨tree,pt,rootEq⟩ := c2_root_path x _ 18 root
  apply byte_bind_cont pt _ (3*(row-2)+1)
  apply byte_bind_left
  rw [rootEq,s1]
  have hm := rows_absorb_mem x (Semantic.payloads root (mask (PVSim.Causal.restrictReady ready) hs))
    v (row-2) 13 2 (by omega)
  rw [show 2+(row-2) = row by omega] at hm
  have hpay : Semantic.payloads root (mask (PVSim.Causal.restrictReady ready) hs) row = payload := by
    dsimp only [payload]
    simp only [Semantic.payloads,if_neg (show row ≠ 14 by omega)]
  rwa [hpay] at hm

/-- Byte-address coverage of row 2 and rows 3..13 in the original native call.
HelperReachable is discharged at the installed input by installed_helperReachable. -/
theorem simple_semantic_addresses_of_entry {C D : Type} (s : CallInputs21 C D)
    (store : Store) (hpre : publicPrecheck21 s = true)
    (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (helper : HelperReachable (withCoins50 s pc))
    (v root : State) (row : Nat) (lo : 2 ≤ row) (hi : row < 14) :
    let payload : Fin 256 × Bytes := if row = 2 then (1,bytes root) else (0,[])
    frameAddress s.publicInput (.semantic v row payload.1 payload.2) ∈ AD57 s store := by
  intro payload
  obtain ⟨L,r,ready,path,ha,bound⟩ := accepted_prelude_path s store guard pc entry
  obtain ⟨lambda,chi,raw,hs,hh,hpad,hlen,hsum⟩ :=
    helper (restrictReady21 (PVSim.Causal.restrictReady ready))
  let s' := withCoins50 s pc
  have hp : Semantic.applyPadding
      (selectPadding14m s'.fallbackPadding (padding21 s') r.2) raw = .ok hs := by
    simpa only [selectPadding14m,ha,padding21] using hpad
  apply prefix_mem_AD s store pc _
    (L+((PModel.offset 18 19+1)+(3+(3+(PModel.offset 18 19+(3*(row-2)+1))))))
  · have ht := height18_count36s
    omega
  · apply after_prelude_subset (withCoins50 s pc) store hpre L _ r path
    unfold afterPrelude314m
    dsimp only
    rw [ha]
    obtain ⟨tree,pt,hstate⟩ := tree_lastState_path s.publicInput _ 18 v
    apply byte_bind_cont pt
    apply byte_bind_left
    rw [hstate]
    exact semantic_simple_mem s.publicInput _ _ _ ready v root _ _ _ _ _
      lambda chi raw hs hh hp hlen hsum row lo hi

end ManySpend.Cover
end
#print axioms ManySpend.Cover.step_value_state_path
#print axioms ManySpend.Cover.rows_absorb_mem
#print axioms ManySpend.Cover.c2_root_path
#print axioms ManySpend.Cover.semantic_simple_mem
#print axioms ManySpend.Cover.simple_semantic_addresses_of_entry
