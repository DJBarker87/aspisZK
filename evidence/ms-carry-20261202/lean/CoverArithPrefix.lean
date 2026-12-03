import CoverOpeningRho

/-! Branchwise address membership for sumcheck rows and circle entry after
any recovered native honestCode3 prefix. No concrete tree or sumcheck is evaluated. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] readSet ComposeP.addresses guarded33 treeCode preludeCode semanticCode

theorem byte_mono {O : Type} (p : Program Bytes State O) {m n : Nat} (h : m ≤ n) :
    ComposeP.addresses m p ⊆ ComposeP.addresses n p := by
  have hm := readSet_mono (mark33 0 .statement p 0) h
  simpa only [readSet,erase33,erase_mark33] using hm

theorem after_prefix4_subset {C D : Type} (s : CallInputs21 C D) (store : Store)
    (H : Hash) (hpre : publicPrecheck21 s = true) (n : Nat) :
    let d := attemptData7 (backbone21 s).data 0 store
    let pad := paddingAt14m H (backbone21 s) (padding21 s) d
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)
    ComposeP.addresses n (afterPrefix4 (backbone21 s).arith4 d s.publicInput
      s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3) ⊆
      readSet (p3.1.length+n) (guarded33 s store) := by
  intro d pad actual qbytes mem
  let r := eval H (preludeProgram14m d s.publicInput)
  let prefProg := afterPrelude314m d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum r
  let q := eval H prefProg
  let p3 := (r.1 ++ q.1,q.2)
  have p3_eq : p3 = actual := by
    change p3 = eval H (bind (record (preludeProgram14m d s.publicInput))
      (afterPrelude314m d s.publicInput s.history s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum))
    simp only [eval_bind,record_eval]
    rfl
  rw [← p3_eq] at mem ⊢
  have hp := recorded_erasure_path H
    (prelude33 0 ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)
  rw [erase_prelude33] at hp
  have hq := recorded_erasure_path H (mark33 0 .prefixTranscript prefProg 0)
  rw [erase_mark33] at hq
  have counts : p3.1.length+n = r.1.length+(q.1.length+n) := by
    simp only [p3,List.length_append]
    omega
  rw [counts]
  unfold guarded33
  rw [if_pos hpre]
  change qbytes ∈ readSet _ (bind (record33 (attempt33 s 0 store)) _)
  apply readSet_bind_left
  rw [readSet_record]
  unfold attempt33
  apply readSet_bind_cont hp _ (q.1.length+n)
  apply readSet_bind_left
  rw [readSet_record]
  unfold afterPrelude33
  apply readSet_bind_cont hq _ n
  apply readSet_bind_left
  rw [readSet_record]
  unfold readSet
  rw [erase_mark33]
  exact mem

theorem arith_byte_AD {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H : Hash) (hpre : publicPrecheck21 s = true) (n : Nat)
    (cap : N3+n ≤ 28423216) (q : Bytes) :
    let s' := withCoins50 s pc
    let d := attemptData7 (backbone21 s').data 0 store
    let pad := paddingAt14m H (backbone21 s') (padding21 s') d
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () s'.publicInput s'.history
      s'.helper pad (backbone21 s').encodeC2 (backbone21 s').maskSum)
    q ∈ ComposeP.addresses n (afterPrefix4 (backbone21 s').arith4 d s'.publicInput
      s'.helper pad (backbone21 s').encodeC2 (backbone21 s').maskSum p3) → q ∈ AD57 s store := by
  intro s' d pad p3 mem
  apply prefix_mem_AD s store pc q (p3.1.length+n)
  · have bound := honestCode3_slots (fun _ : Unit => d) () s'.publicInput s'.history H
      s'.helper pad (backbone21 s').encodeC2 (backbone21 s').maskSum
    exact (Nat.add_le_add_right bound n).trans cap
  · exact after_prefix4_subset s' store H hpre n mem

theorem rowCode4_path (x : AspisRR.Public) (s : State) (row : Nat) (tag : Fin 256)
    (p : Bytes) (a b c : State) :
    PPath (rowCode4 x s row tag p) 3 ⟨s,row,tag,p,a,b,c⟩ := by
  unfold rowCode4
  exact PPath.ask _ _ a (PPath.ask _ _ b (PPath.ask _ _ c (PPath.done _)))

/-- Every row payload of a successful SumPath4 appears in the branchwise
address set of sumcheckCode at ANY prior state v (using the cursor state at i = 0). -/
theorem sumcheck_row_mem {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) (hcut : o.cut = none)
    (s0 : State) (i : Nat) (hi : i < o.rows.length) (v : State) (hv : i = 0 → s0 = v) :
    frameAddress x (.semantic v (15+r+i) 2 (o.rows[i]'hi).payload) ∈
      ComposeP.addresses (3*n) (sumcheckCode a columns sem x n r {c with state := s0}) := by
  induction path generalizing s0 i with
  | terminal r c => simp at hi
  | boundary n r c hb => cases hcut
  | extra n r c hb he => cases hcut
  | next n r c o hb he tail ih =>
    let vpoly := roundPolynomial4 a columns c r
    let z := rowAnswers4 x H c.state (15+r) 2 (a.encodeRound vpoly).1
    unfold sumcheckCode
    dsimp only
    change frameAddress x (.semantic v (15+r+i) 2 ((prepend4 z o).rows[i]'hi).payload) ∈
      ComposeP.addresses (3*(n+1)) (if a.boundaryOk vpoly c.running = true then _ else _)
    rw [hb, if_pos rfl]
    cases i with
    | zero =>
      have hs0 : s0 = v := hv rfl
      subst hs0
      apply byte_mono _ (show 1 ≤ 3*(n+1) by omega)
      apply byte_bind_left
      unfold rowCode4
      exact byte_head_mem 0 _ _
    | succ i' =>
      let s1 : State := if i' = 0 then v else 0
      let z' : Row4 := ⟨s0,15+r,2,(a.encodeRound vpoly).1,0,z.squeezed,s1⟩
      have hcount : 3*(n+1) = 3 + 3*n := by omega
      rw [hcount]
      apply byte_bind_cont (rowCode4_path x s0 (15+r) 2 (a.encodeRound vpoly).1 0 z.squeezed s1) _ (3*n)
      have he' : a.extraMaskOk r (c.alpha ++ [z'.challenge]) = true := he
      rw [he', if_pos rfl]
      apply byte_bind_left
      have hidx : 15+r+(i'+1) = 15+(r+1)+i' := by omega
      rw [hidx]
      have hi' : i' < o.rows.length := by
        simpa only [prepend4,List.length_cons] using Nat.lt_of_succ_lt_succ hi
      exact ih hcut s1 i' hi' (fun h0 => by simp [s1, h0])

/-- A successful SumPath4 yields a branchwise sumcheck PPath preserving cut
and alpha while ending at ANY prescribed cursor state target. -/
theorem sumcheck_ppath_state {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) (hcut : o.cut = none)
    (s0 target : State) (hzero : n = 0 → s0 = target) :
    ∃ o' : SumResult4,
      PPath (sumcheckCode a columns sem x n r {c with state := s0}) (3*n) o' ∧
      o'.cut = none ∧ o'.cursor.alpha = o.cursor.alpha ∧ o'.cursor.state = target := by
  induction path generalizing s0 with
  | terminal r c =>
    have hs0 := hzero rfl
    subst hs0
    refine ⟨⟨{c with state := s0},[],if a.terminalOk columns sem c.alpha c.running then none else some .terminal⟩,
      PPath.done _, hcut, rfl, rfl⟩
  | boundary n r c hb => cases hcut
  | extra n r c hb he => cases hcut
  | next n r c o hb he tail ih =>
    let vpoly := roundPolynomial4 a columns c r
    let z := rowAnswers4 x H c.state (15+r) 2 (a.encodeRound vpoly).1
    let s1 : State := if n = 0 then target else 0
    let z' : Row4 := ⟨s0,15+r,2,(a.encodeRound vpoly).1,0,z.squeezed,s1⟩
    obtain ⟨o',hp',hcut',halpha',hstate'⟩ := ih hcut s1 (fun h0 => by simp [s1, h0])
    refine ⟨prepend4 z' o', ?_, hcut', halpha', hstate'⟩
    have hcount : 3*(n+1) = 3 + (3*n + 0) := by omega
    rw [hcount]
    unfold sumcheckCode
    dsimp only
    change PPath (if a.boundaryOk vpoly c.running = true then _ else _) (3 + (3*n + 0)) (prepend4 z' o')
    rw [hb, if_pos rfl]
    apply PPath_bind44 (rowCode4_path x s0 (15+r) 2 (a.encodeRound vpoly).1 0 z.squeezed s1)
    have he' : a.extraMaskOk r (c.alpha ++ [z'.challenge]) = true := he
    rw [he', if_pos rfl]
    exact PPath_bind44 hp' (PPath.done _)

end ManySpend.Cover
end
#print axioms ManySpend.Cover.byte_mono
#print axioms ManySpend.Cover.after_prefix4_subset
#print axioms ManySpend.Cover.arith_byte_AD
#print axioms ManySpend.Cover.rowCode4_path
#print axioms ManySpend.Cover.sumcheck_row_mem
#print axioms ManySpend.Cover.sumcheck_ppath_state
