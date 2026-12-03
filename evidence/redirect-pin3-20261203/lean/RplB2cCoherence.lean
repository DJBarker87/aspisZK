import RplB2cClosure
import RplB2cFixedFrontier

/-! Duplicate positions are coherent because the sampled support contains both
original-column repeat equations and folded-address repeat equations. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic23P

def RecordRows {F E Ch : Type} [Field F] [Field E] {n m nq : Nat}
    (pivot : Fin n → Bool) (c : Public F E Ch n m nq) (D : Full F E n m nq) : Prop :=
  repeatV c.cx c.cy D = 0 ∧
  foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
    c.queries c.cx c.cy c.lx c.ly D = 0

theorem supported_rows {F E Ch : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (y : ↥(supportT pivot base terminal c)) :
    RecordRows pivot c (injectU y.val.1.val + y.val.2.2) := by
  have hv := congrArg Prod.fst ((mem_supportT pivot base terminal c y.val).mp y.property)
  have hr := congrArg (fun z => z.2.1.2.2.2) hv
  have hf := congrArg (fun z => z.2.2) hv
  change repeatV c.cx c.cy y.val.2.2 = - repeatV c.cx c.cy (injectU y.val.1.val) at hr
  change foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
    c.queries c.cx c.cy c.lx c.ly y.val.2.2 =
    - foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
      c.queries c.cx c.cy c.lx c.ly (injectU y.val.1.val) at hf
  constructor
  · rw [map_add,hr,add_neg_cancel]
  · rw [map_add,hf,add_neg_cancel]

theorem original_row_eq {F E : Type} [Field F] [Field E] {n m nq : Nat}
    (D : Full F E n m nq) (cx cy : Fin nq → F) (rows : repeatV cx cy D = 0)
    (i j : Fin nq) (hx : cx i = cx j) (hy : cy i = cy j) : D.2.2.2.1 i = D.2.2.2.1 j := by
  funext s l
  have eq := congrArg (fun f => f i j s l) rows
  change (if cx i = cx j ∧ cy i = cy j then D.2.2.2.1 i s l - D.2.2.2.1 j s l else 0) = 0 at eq
  rw [if_pos ⟨hx,hy⟩] at eq
  exact sub_eq_zero.mp eq

theorem folded_row_eq {F E Ch : Type} [Field F] [Field E] {n m nq : Nat}
    (pivot : Fin n → Bool) (c : Public F E Ch n m nq) (D : Full F E n m nq)
    (rows : RecordRows pivot c D) (i j : Fin nq) (same : c.queries i/4 = c.queries j/4) :
    D.2.2.2.2.2.2.2 i = D.2.2.2.2.2.2.2 j := by
  funext s
  have eq := congrArg (fun z => z.2.2.2.2.2 (i,s) (j,s)) rows.2
  change (if PTOP.FoldCoset.address c.queries (i,s) = PTOP.FoldCoset.address c.queries (j,s)
    then D.2.2.2.2.2.2.2 i s - D.2.2.2.2.2.2.2 j s else 0) - 0 = 0 at eq
  have addr : PTOP.FoldCoset.address c.queries (i,s) = PTOP.FoldCoset.address c.queries (j,s) := by
    simp only [PTOP.FoldCoset.address,same]
  rw [if_pos addr,sub_zero] at eq
  exact sub_eq_zero.mp eq

theorem pubOf_leaf_coherent {F E Ch : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (qs : List Nat) (tr : TreeReader)
    (c : Public F E Ch 10 64 22) (D : Full F E 10 64 22) (rows : RecordRows pivot c D)
    (queryEq : ∀ i : Fin 22, c.queries i = qs.getD i.val 0)
    (pointEq : ∀ i j : Fin 22, qs.getD i.val 0 = qs.getD j.val 0 → c.cx i = c.cx j ∧ c.cy i = c.cy j) :
    LeafCoherent (pubOf50 g rep ext qs tr D) := by
  intro q hq r hr t pos
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
  fin_cases t
  · change qs.getD i.val 0 = qs.getD j.val 0 at pos
    have orig := original_row_eq D c.cx c.cy rows.1 i j (pointEq i j pos).1 (pointEq i j pos).2
    have payload : c1fromOrig50 rep D.2.2.2.1 i = c1fromOrig50 rep D.2.2.2.1 j := by
      unfold c1fromOrig50
      simp only [orig]
    change AspisRR.Fixed.saltedLeafAddress 0x71 (c1fromOrig50 rep D.2.2.2.1 i)
      (tr .c1Salts (2*(qs.getD i.val 0)+1)) =
      AspisRR.Fixed.saltedLeafAddress 0x71 (c1fromOrig50 rep D.2.2.2.1 j) (tr .c1Salts (2*(qs.getD j.val 0)+1))
    rw [payload,pos]
  · change qs.getD i.val 0 = qs.getD j.val 0 at pos
    have orig := original_row_eq D c.cx c.cy rows.1 i j (pointEq i j pos).1 (pointEq i j pos).2
    have payload : c2fromOrig50 rep D.2.2.2.1 i = c2fromOrig50 rep D.2.2.2.1 j := by
      unfold c2fromOrig50
      simp only [orig]
    change AspisRR.Fixed.saltedLeafAddress 0xf1 (c2fromOrig50 rep D.2.2.2.1 i)
      (tr .c2Salts (2*(qs.getD i.val 0)+1)) =
      AspisRR.Fixed.saltedLeafAddress 0xf1 (c2fromOrig50 rep D.2.2.2.1 j) (tr .c2Salts (2*(qs.getD j.val 0)+1))
    rw [payload,pos]
  · change qs.getD i.val 0/4 = qs.getD j.val 0/4 at pos
    have folded := folded_row_eq pivot c D rows i j (by rw [queryEq i,queryEq j]; exact pos)
    have payload : encodeE23 (fun s => ext.symm (D.2.2.2.2.2.2.2 i s)) =
        encodeE23 (fun s => ext.symm (D.2.2.2.2.2.2.2 j s)) := by rw [folded]
    change AspisRR.Fixed.saltedLeafAddress 0x72 (encodeE23 (fun s => ext.symm (D.2.2.2.2.2.2.2 i s))).val
      (tr .opening (10+(2*(qs.getD i.val 0/4)+1))) =
      AspisRR.Fixed.saltedLeafAddress 0x72 (encodeE23 (fun s => ext.symm (D.2.2.2.2.2.2.2 j s))).val
        (tr .opening (10+(2*(qs.getD j.val 0/4)+1)))
    rw [payload,pos]

#print axioms supported_rows
#print axioms original_row_eq
#print axioms folded_row_eq
#print axioms pubOf_leaf_coherent
end ManySpend.Rpl.B2c
