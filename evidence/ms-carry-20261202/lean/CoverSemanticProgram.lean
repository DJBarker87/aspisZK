import CoverSemanticFrontBounds

/-! Consistent programming of all13 later semantic challenges and the final
state while retaining one accepted native prelude and its selected masks. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode c2Code3 rowsCode3 stepCode3

theorem sequence_left_member {A B : Type} (J : Hash) (p : Program Bytes State A)
    (q : Program Bytes State B) (av : Bytes × State) (hav : av ∈ (eval J p).1) :
    av ∈ (eval J (bind p (fun _ => q))).1 := by
  rw [eval_bind]
  exact List.mem_append_left _ hav

theorem sequence_right_member {A B : Type} (J : Hash) (p : Program Bytes State A)
    (q : Program Bytes State B) (av : Bytes × State) (hav : av ∈ (eval J q).1) :
    av ∈ (eval J (bind p (fun _ => q))).1 := by
  rw [eval_bind]
  exact List.mem_append_right _ hav

theorem semantic_program (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (H : Hash) (ready : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (lambda chi : Q4) (raw hs : List Q4)
    (hh : helper lambda chi = .ok raw) (hp : pad raw = .ok hs)
    (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero)
    (width : ∀ r hs i, (enc r hs i).length = 128)
    (later : List Q4) (laterLength : later.length = 13) (next : State) :
    ∃ K : Hash,
      eval K (preludeProgram14m d x) = eval H (preludeProgram14m d x) ∧
      eval K (treeCode x (input (nonceId d.coins.1) ready) 18) =
        eval H (treeCode x (input (nonceId d.coins.1) ready) 18) ∧
      ∀ prior, ∃ sem,
        (eval K (semanticCode x (nonceId d.coins.1) d.coins
          (eval K (preludeProgram14m d x)).2.store ready
          (lastState3 (eval K (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
          prior helper pad enc mask)).2.outcome = .success sem ∧
        sem.lambda = lambda ∧ sem.chi = chi ∧ sem.later = later ∧ sem.state = next := by
  let tree1 := treeCode x (input (nonceId d.coins.1) ready) 18
  obtain ⟨J,hl,hc,hkeep⟩ := two_draws_preserving_long x (lastState3 (eval H tree1).2) lambda chi H
  have hmod := (public_guard35 x guard).1
  have h33 : x.pubBytes.length ≠ 33 := by omega
  have h39 : x.pubBytes.length ≠ 39 := by omega
  have hpre := programmed_prelude_unchanged x guard h33 h39 d.variant d.witness d.coins
    d.encoder d.available d.store H J hkeep
  have readyWidth := accepted_width35 H d x guard ready accepted
  have ht : eval J tree1 = eval H tree1 := programmed_c1_unchanged x H J _ 18
    (fun i _ => readyWidth i) hkeep
  let start := lastState3 (eval H tree1).2
  let step0 := stepCode3 x start 0 0 []
  let step1 := stepCode3 x (eval J step0).2.state 1 0 []
  have vl : (eval J step0).2.value = lambda := by simpa only [step0,start,stepCode3_eval] using hl
  have vc : (eval J step1).2.value = chi := by simpa only [step1,step0,start,stepCode3_eval] using hc
  let dtree := Semantic.c2Input (nonceId d.coins.1) ready hs (fun _ => enc (restrictReady ready))
  let tree2 := c2Code3 x dtree 18
  let front := semanticFront d x J ready start enc hs
  have fresh := semanticFront_fresh d x guard J ready start enc hs readyWidth width
  have room : 2*((eval J front).1.length+3*later.length) < 2^128 := by
    simpa only [laterLength,Nat.reduceMul] using semanticFront_room d x guard J ready start enc hs readyWidth width
  have sub0 : ∀ av ∈ (eval J step0).1, av ∈ (eval J front).1 := by
    intro av hav
    unfold front semanticFront
    apply sequence_right_member J (preludeProgram14m d x)
    apply sequence_right_member J tree1
    exact sequence_left_member J step0 _ av hav
  have sub1 : ∀ av ∈ (eval J step1).1, av ∈ (eval J front).1 := by
    intro av hav
    unfold front semanticFront
    apply sequence_right_member J (preludeProgram14m d x)
    apply sequence_right_member J tree1
    apply sequence_right_member J step0
    exact sequence_left_member J step1 _ av hav
  have subt : ∀ av ∈ (eval J tree2).1, av ∈ (eval J front).1 := by
    intro av hav
    unfold front semanticFront
    apply sequence_right_member J (preludeProgram14m d x)
    apply sequence_right_member J tree1
    apply sequence_right_member J step0
    exact sequence_right_member J step1 tree2 av hav
  obtain ⟨K,hfront,hsem⟩ := semantic_front x (nonceId d.coins.1) d.coins
    (eval J (preludeProgram14m d x)).2.store ready start J helper pad enc mask
    (eval J step0).2 (eval J step1).2 rfl rfl raw hs (by rw [vl,vc]; exact hh)
    hp hlen hsum front sub0 sub1 subt fresh later laterLength next room
  have keepPre : eval K (preludeProgram14m d x) = eval J (preludeProgram14m d x) := by
    apply contained_eval_preserved J K _ front _ (congrArg Prod.fst hfront)
    intro av hav
    unfold front semanticFront
    exact sequence_left_member J (preludeProgram14m d x) _ av hav
  have keepTree1 : eval K tree1 = eval J tree1 := by
    apply contained_eval_preserved J K _ front _ (congrArg Prod.fst hfront)
    intro av hav
    unfold front semanticFront
    apply sequence_right_member J (preludeProgram14m d x)
    exact sequence_left_member J tree1 _ av hav
  refine ⟨K,keepPre.trans hpre,keepTree1.trans ht,?_⟩
  intro prior
  have startEq : lastState3 (eval K tree1).2 = start := by rw [keepTree1,ht]
  obtain ⟨sem,hrun,hlambda,hchi,hlater,hend⟩ := hsem prior
  refine ⟨sem,?_,hlambda.trans vl,hchi.trans vc,hlater,hend⟩
  rw [keepPre,startEq]
  exact hrun

end ManySpend.Cover
end
#print axioms ManySpend.Cover.sequence_left_member
#print axioms ManySpend.Cover.sequence_right_member
#print axioms ManySpend.Cover.semantic_program
