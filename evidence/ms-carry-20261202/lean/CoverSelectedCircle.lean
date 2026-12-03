import CoverSelectedRounds
import CoverCircleState
import CoverMaskPayload
import V1OpeningMaterial

/-! Extend selected_rounds through circleCode with arbitrary distinct public
circle points, yielding a recovered openingMaterial6 retaining chosen masks,
helper outputs, later list, alpha, and both circle points. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeInstance44P PTOP.ComposeObligations26P PTOP.ComposeCheckZero
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.LinkModelPivot
open PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode circleMap4 qpow4

theorem circle_points_extension {O Z : Type} (a : Arith4 Z) (z : Z)
    (x : AspisRR.Public) (c : Cursor4) (s0 s1 next : State)
    (hdist : circleSample4 false s0 ≠ circleSample4 true s1)
    (H : Hash) (p : Program Bytes State O)
    (fresh : BeforeSemanticRow 25 (eval H p).1)
    (room : 2*((eval H p).1.length+6) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      (eval K (circleCode a z x c)).2.equalPoints = false ∧
      (eval K (circleCode a z x c)).2.z0 = circleSample4 false s0 ∧
      (eval K (circleCode a z x c)).2.z1 = circleSample4 true s1 ∧
      (eval K (circleCode a z x c)).2.state = next := by
  let payload0 := (a.encodeClaims (a.claimsRecord z c.alpha)).1
  let row0 := rowCode4 x c.state 25 4 payload0
  obtain ⟨K,hp,hq,hs⟩ := extend_row_preserving H p x c.state 0 25 4 payload0 (Semantic.sample s0)
    (fresh 25 (by omega) (by omega) c.state 4 payload0
      (by exact (a.encodeClaims _).2)) (by omega)
  let u := (eval K row0).2
  have hu : circleSample4 false u.squeezed = circleSample4 false s0 := by
    unfold circleSample4
    change (circleTry4 u.challenge).getD _ = _
    rw [hq]
  let payload1 := (a.encodeEndpoint (a.endpointRecord z (circleSample4 false u.squeezed))).1
  let prior := bind p (fun _ => row0)
  have hf : BeforeSemanticRow 26 (eval K prior).1 :=
    row_extension_fresh K p x c.state 25 4 payload0 (by rw [hp]; exact fresh) (by omega)
  have plen : (eval K prior).1.length = (eval H p).1.length+3 := by
    rw [eval_bind,hp,List.length_append,row_eval_length]
  obtain ⟨L,hprior,hv,hnext⟩ := extend_row_preserving K prior x u.advanced next 26 5 payload1 (Semantic.sample s1)
    (hf 26 (by omega) (by omega) u.advanced 5 payload1
      (by exact (a.encodeEndpoint _).2)) (by rw [plen]; omega)
  have htrace := congrArg Prod.fst hprior
  have hleft : eval L p = eval K p := contained_eval_preserved K L p prior
    (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
  have hrow : eval L row0 = eval K row0 := contained_eval_preserved K L row0 prior
    (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
  refine ⟨L,hleft.trans hp,?_⟩
  have hv' : circleSample4 true (eval L (rowCode4 x u.advanced 26 5 payload1)).2.squeezed =
      circleSample4 true s1 := by
    unfold circleSample4
    change (circleTry4 (eval L (rowCode4 x u.advanced 26 5 payload1)).2.challenge).getD _ = _
    rw [hv]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [circleCode,eval_bind]
    change decide (circleSample4 false (eval L row0).2.squeezed =
      circleSample4 true (eval L (rowCode4 x (eval L row0).2.advanced 26 5
        (a.encodeEndpoint (a.endpointRecord z (circleSample4 false (eval L row0).2.squeezed))).1)).2.squeezed) = false
    rw [hrow]
    change decide (circleSample4 false u.squeezed =
      circleSample4 true (eval L (rowCode4 x u.advanced 26 5 payload1)).2.squeezed) = false
    rw [hu,hv']
    exact decide_eq_false hdist
  · simp only [circleCode,eval_bind,eval]
    change circleSample4 false (eval L row0).2.squeezed = circleSample4 false s0
    rw [hrow]
    exact hu
  · simp only [circleCode,eval_bind,eval]
    change circleSample4 true (eval L (rowCode4 x (eval L row0).2.advanced 26 5
      (a.encodeEndpoint (a.endpointRecord z (circleSample4 false (eval L row0).2.squeezed))).1)).2.squeezed =
      circleSample4 true s1
    rw [hrow]
    exact hv'
  · simp only [circleCode,eval_bind,eval]
    change (eval L (rowCode4 x (eval L row0).2.advanced 26 5
      (a.encodeEndpoint (a.endpointRecord z
        (circleSample4 false (eval L row0).2.squeezed))).1)).2.advanced = next
    rw [hrow]
    exact hnext

theorem suffix_points_extension {O Z : Type} (a : Arith4 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (s0 s1 next : State)
    (hdist : circleSample4 false s0 ≠ circleSample4 true s1)
    (H : Hash) (p : Program Bytes State O) (o : SumResult4)
    (path : SumPath4 a z sem x H 10 0 (initialCursor4 a z sem) o) (cut : o.cut = none)
    (fresh : BeforeSemanticRow 15 (eval H p).1)
    (room : 2*((eval H p).1.length+36) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      eval K (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)) =
        eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)) ∧
      ∀ prior, (eval K (suffixCode4 a z sem x prior)).2.cut = .success ∧
        (eval K (suffixCode4 a z sem x prior)).2.sumcheck = some o ∧
        ∃ circ, (eval K (suffixCode4 a z sem x prior)).2.circle = some circ ∧
          circ.z0 = circleSample4 false s0 ∧ circ.z1 = circleSample4 true s1 ∧
          circ.state = next := by
  let sum := sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)
  let before := bind p (fun _ => sum)
  have he := sumcheckCode_path a z sem x H 10 0 _ o path
  have length : (eval H sum).1.length ≤ 30 := by
    rw [he,rows_length4]
    have hc := (sumcheck_count4 a z sem x H 10 0 _ o path).2.1
    omega
  have hf : BeforeSemanticRow 25 (eval H before).1 := by
    rw [eval_bind]
    exact beforeSemanticRow_append (beforeSemanticRow_mono fresh (by omega))
      (sumcheck_before_circles a z sem x H _)
  obtain ⟨K,hbefore,hcircle,hz0,hz1,hstate⟩ := circle_points_extension a z x o.cursor s0 s1 next hdist H before hf
    (by rw [eval_bind,List.length_append]
        change 2*((eval H p).1.length+(eval H sum).1.length+6) < 2^128
        omega)
  have htrace := congrArg Prod.fst hbefore
  have hp : eval K p = eval H p := contained_eval_preserved H K p before
    (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
  have hsum : eval K sum = eval H sum := contained_eval_preserved H K sum before
    (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
  refine ⟨K,hp,hsum,?_⟩
  intro prior
  dsimp only [sum] at hsum
  refine ⟨?_,?_,(eval K (circleCode a z x o.cursor)).2,?_,hz0,hz1,hstate⟩
  · simp only [suffixCode4,eval_bind,hsum,he,cut,eval,finishCircle4,
      hcircle,Bool.false_eq_true,ite_false]
  · simp only [suffixCode4,eval_bind,hsum,he,cut,eval,finishCircle4]
  · simp only [suffixCode4,eval_bind,hsum,he,cut,eval,finishCircle4]

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

theorem selected_opening_material {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : Q4) (helper : FixedHelperReachable s lambda chi)
    (boundaries : ClearBoundaries s) (terminal : ClearTerminal s)
    (width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (later : List Q4) (laterLength : later.length = 13)
    (alpha : List Q4) (length : alpha.length = 10) (pass : s.arith4.extraMaskOk alpha = true)
    (s0 s1 next : State) (hdist : circleSample4 false s0 ≠ circleSample4 true s1) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (K : Hash) (m5 : Material5) (ctx : Context) (seed : State),
      let fixed := {backbone21 s with padding := paddingAt14m K (backbone21 s) (padding21 s) d}
      let p4 := eval K (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)
      openingMaterial6 d s.publicInput p4.1 s.helper fixed.padding fixed.encodeC2 fixed.maskSum p4.2 =
        some (m5, ctx, seed, next) ∧
      readySources23 pivot g base layout words tower (restrictReady21 m5.material.ready) = some masks ∧
      m5.material.semantic.lambda = lambda ∧ m5.material.semantic.chi = chi ∧
      m5.material.semantic.later = later ∧ m5.alpha = alpha ∧
      m5.z0 = circleSample4 false s0 ∧ m5.z1 = circleSample4 true s1 := by
  intro d
  obtain ⟨H,m,o,hm,hpath,hcut,ho_alpha,hsource,hlam,hchi,hlater,_⟩ :=
    selected_rounds pivot g base words layout tower s store hpre guard entry u success masks
      lambda chi helper boundaries terminal width later laterLength 0 alpha length pass
  let fixedH := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  let p3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper fixedH.padding fixedH.encodeC2 fixedH.maskSum
  have hfresh : BeforeSemanticRow 15 (eval H p3).1 :=
    honest_prefix_before_arithmetic d s.publicInput s.history H guard s.helper fixedH.padding
      fixedH.encodeC2 fixedH.maskSum width
  have hroom : 2*((eval H p3).1.length+36) < 2^128 := by
    have h := prefix_room d s.publicInput s.history s.helper fixedH.padding
      fixedH.encodeC2 fixedH.maskSum H
    change 2*((eval H p3).1.length+36) < 2^128 at h
    omega
  obtain ⟨K,hkeep,_,hsuf⟩ := suffix_points_extension fixedH.arith4
    (fixedH.arith4.columns (restrictMaterial4 m)) m.semantic s.publicInput s0 s1 next hdist
    H p3 o hpath hcut hfresh hroom
  have hprelude := prefix_keeps_prelude d s.publicInput s.history s.helper fixedH.padding
    fixedH.encodeC2 fixedH.maskSum H K hkeep
  have hpad : paddingAt14m K (backbone21 s) (padding21 s) d = fixedH.padding := by
    change selectPadding14m s.fallbackPadding (padding21 s)
      (eval K (preludeProgram14m d s.publicInput)).2 =
      selectPadding14m s.fallbackPadding (padding21 s)
      (eval H (preludeProgram14m d s.publicInput)).2
    rw [hprelude]
  have hmK : prefixMaterial4 d s.publicInput (eval K p3).1 s.helper fixedH.padding
      fixedH.encodeC2 fixedH.maskSum = some m := by
    rw [hkeep]; exact hm
  dsimp only [p3] at hmK
  obtain ⟨hcut4,hsc4,circ,hcirc4,hz0,hz1,hstate⟩ := hsuf (eval K p3).2
  obtain ⟨sec,hsec,_⟩ := env_none44 _ _ _ entry
  have hsec' : getSecrets d.coins d.available = .ok sec := hsec
  let p4 := eval K (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
    s.helper fixedH.padding fixedH.encodeC2 fixedH.maskSum fixedH.arith4)
  have he4 := honestCode4_eval (fun _ : Unit => d) () s.publicInput s.history K
    s.helper fixedH.padding fixedH.encodeC2 fixedH.maskSum fixedH.arith4
  have hcut_p4 : p4.2.cut = .success := by simpa only [p4,he4,afterPrefix4,hmK] using hcut4
  have hsc_p4 : p4.2.sumcheck = some o := by simpa only [p4,he4,afterPrefix4,hmK] using hsc4
  have hcirc_p4 : p4.2.circle = some circ := by simpa only [p4,he4,afterPrefix4,hmK] using hcirc4
  have hmat_p4 : prefixMaterial4 d s.publicInput p4.1 s.helper fixedH.padding fixedH.encodeC2 fixedH.maskSum = some m :=
    (material_at_both_boundaries K fixedH d).trans hmK
  let m5 := restrictMaterial5 ⟨m, o.cursor.alpha, circ.z0, circ.z1⟩
  let pf := ExtraFrame.statement s.publicInput.pubBytes
  let digest := received p4.1 pf.address
  let bf := ExtraFrame.precommit s.publicInput.pubBytes d.variant digest sec.nonce
  let ctx : Context := ⟨digest, received p4.1 bf.address, sec.nonce⟩
  refine ⟨K, m5, ctx, sec.saltSeed, ?_, ?_, hlam, hchi, hlater, ho_alpha, hz0, hz1⟩
  · dsimp only
    rw [hpad]
    change openingMaterial6 d s.publicInput p4.1 s.helper fixedH.padding fixedH.encodeC2 fixedH.maskSum p4.2 =
      some (m5, ctx, sec.saltSeed, next)
    simp only [openingMaterial6, hcut_p4, hsc_p4, hcirc_p4, hmat_p4, hsec', hstate]
    rfl
  · change readySources23 pivot g base layout words tower (restrictReady21 (restrictReady m.ready)) = some masks
    rw [restrictReady21_twice]
    exact hsource

end ManySpend.Cover
end
#print axioms ManySpend.Cover.circle_points_extension
#print axioms ManySpend.Cover.suffix_points_extension
#print axioms ManySpend.Cover.selected_opening_material
