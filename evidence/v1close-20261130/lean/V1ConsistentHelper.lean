import V1PrefixCoverage
import ComposeCheckZeroC1Lengths
import ComposeCheckZeroSuffixOracle

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeCheckZero PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

theorem two_draw_address_lengths (x : AspisRR.Public) (s u0 s1 u1 : State) (i : Fin 6) :
    (twoDrawAddresses x s u0 s1 u1 i).length = 33 ∨
      (twoDrawAddresses x s u0 s1 u1 i).length = 39 := by
  fin_cases i <;> simp [twoDrawAddresses,AspisRR.Repaired.frameAddress,semantic_length35,
    challengeInput,advanceInput,bytes_length]

/-- The existing six-address programming leaves every other address length
unchanged. It supplies one consistent Hash, not an arbitrary answer path. -/
theorem two_draws_preserving_long (x : AspisRR.Public) (s : State) (lambda chi : Q4) (H : Hash) :
    ∃ K : Hash,
      (Semantic.step x K s 0 0 []).value = lambda ∧
      (Semantic.step x K (Semantic.step x K s 0 0 []).state 1 0 []).value = chi ∧
      (∀ b, b.length ≠ 33 → b.length ≠ 39 → K b = H b) := by
  obtain ⟨K,u0,s1,u1,hl,hc,_,_,unchanged⟩ :=
    exists_two_draw_oracle x s lambda chi H ∅ (by norm_num)
  refine ⟨K,hl,hc,?_⟩
  intro b h33 h39
  apply unchanged
  intro i he
  have hb := two_draw_address_lengths x s u0 s1 u1 i
  rw [he] at hb
  exact hb.elim h33 h39

/-- Program a successful helper after an accepted prelude while retaining
that exact prelude AND its entire C1 execution. Thus replay consistency is
preserved through the helper boundary. -/
theorem consistent_helper_after_prelude (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (H : Hash) (ready : Ready)
    (accepted : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (lambda chi : Q4) (raw hs : List Q4)
    (hh : helper lambda chi = .ok raw) (hp : pad raw = .ok hs)
    (hlength : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    ∃ K : Hash,
      eval K (preludeProgram14m d x) = eval H (preludeProgram14m d x) ∧
      eval K (treeCode x (input (nonceId d.coins.1) ready) 18) =
        eval H (treeCode x (input (nonceId d.coins.1) ready) 18) ∧
      ∀ prior, ∃ sem,
        (eval K (semanticCode x (nonceId d.coins.1) d.coins
          (eval K (preludeProgram14m d x)).2.store ready
          (lastState3 (eval K (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
          prior helper pad enc mask)).2.outcome = .success sem := by
  let tree := treeCode x (input (nonceId d.coins.1) ready) 18
  obtain ⟨K,hl,hc,hkeep⟩ := two_draws_preserving_long x (lastState3 (eval H tree).2) lambda chi H
  have hmod := (public_guard35 x guard).1
  have h33 : x.pubBytes.length ≠ 33 := by omega
  have h39 : x.pubBytes.length ≠ 39 := by omega
  have hpre := programmed_prelude_unchanged x guard h33 h39 d.variant d.witness d.coins
    d.encoder d.available d.store H K hkeep
  have width := accepted_width35 H d x guard ready accepted
  have ht : eval K tree = eval H tree := programmed_c1_unchanged x H K _ 18
    (fun i _ => width i) hkeep
  refine ⟨K,hpre,ht,?_⟩
  intro prior
  rw [ht,semanticCode_eval]
  simp only [semanticFrom3,hl,hc,hh,hp,hlength,hsum,ne_eq,not_true_eq_false,ite_false]
  exact ⟨_,rfl⟩

#print axioms two_draw_address_lengths
#print axioms two_draws_preserving_long
#print axioms consistent_helper_after_prelude
end V1Close
