import ComposeCheckZeroPaddedFinding

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A finite oracle assignment; outside the displayed addresses use fallback. -/
def finiteOracle {I : Type} (addr : I → Bytes) (answer : I → State)
    (fallback : Hash) : Hash := fun b =>
  if h : ∃ i, addr i = b then answer (Classical.choose h) else fallback b

theorem finiteOracle_at {I : Type} (addr : I → Bytes) (answer : I → State)
    (fallback : Hash) (hinj : Function.Injective addr) (i : I) :
    finiteOracle addr answer fallback (addr i) = answer i := by
  unfold finiteOracle
  split
  · rename_i h
    exact congrArg answer (hinj (Classical.choose_spec h))
  · rename_i h
    exact (h ⟨i,rfl⟩).elim

/-- The six actual addresses for two semantic challenge draws. -/
def twoDrawAddresses (x : AspisRR.Public) (s u0 s1 u1 : State) : Fin 6 → Bytes :=
  ![frameAddress x (.semantic s 0 0 []), frameAddress x (.challenge u0),
    frameAddress x (.advance u0), frameAddress x (.semantic s1 1 0 []),
    frameAddress x (.challenge u1), frameAddress x (.advance u1)]

def twoDrawAnswers (u0 v0 s1 u1 v1 s2 : State) : Fin 6 → State :=
  ![u0,v0,s1,u1,v1,s2]

/-- Only the six explicit operand equations are needed; the remaining oracle
is arbitrary. These are temporary added reachability hypotheses. -/
theorem two_draws_exact (x : AspisRR.Public) (H : Hash)
    (s u0 v0 s1 u1 v1 s2 : State)
    (operands_added : ∀ i, H (twoDrawAddresses x s u0 s1 u1 i) =
      twoDrawAnswers u0 v0 s1 u1 v1 s2 i) :
    (Semantic.step x H s 0 0 []).value = Semantic.sample v0 ∧
    (Semantic.step x H s 0 0 []).state = s1 ∧
    (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).value = Semantic.sample v1 ∧
    (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).state = s2 := by
  have h0 := operands_added 0
  have h1 := operands_added 1
  have h2 := operands_added 2
  have h3 := operands_added 3
  have h4 := operands_added 4
  have h5 := operands_added 5
  change H (frameAddress x (.semantic s 0 0 [])) = u0 at h0
  change H (frameAddress x (.challenge u0)) = v0 at h1
  change H (frameAddress x (.advance u0)) = s1 at h2
  change H (frameAddress x (.semantic s1 1 0 [])) = u1 at h3
  change H (frameAddress x (.challenge u1)) = v1 at h4
  change H (frameAddress x (.advance u1)) = s2 at h5
  have hs : (Semantic.step x H s 0 0 []).state = s1 := by
    change H (frameAddress x (.advance (H (frameAddress x (.semantic s 0 0 []))))) = s1
    rw [h0,h2]
  refine ⟨?_,hs,?_,?_⟩
  · change Semantic.sample (H (frameAddress x (.challenge (H (frameAddress x (.semantic s 0 0 [])))))) = _
    rw [h0,h1]
  · rw [hs]
    change Semantic.sample (H (frameAddress x (.challenge (H (frameAddress x (.semantic s1 1 0 [])))))) = _
    rw [h3,h4]
  · rw [hs]
    change H (frameAddress x (.advance (H (frameAddress x (.semantic s1 1 0 []))))) = s2
    rw [h3,h5]

theorem programmed_two_draws (x : AspisRR.Public) (fallback : Hash)
    (s u0 v0 s1 u1 v1 s2 : State)
    (addresses_injective_added : Function.Injective (twoDrawAddresses x s u0 s1 u1)) :
    let H := finiteOracle (twoDrawAddresses x s u0 s1 u1)
      (twoDrawAnswers u0 v0 s1 u1 v1 s2) fallback
    (Semantic.step x H s 0 0 []).value = Semantic.sample v0 ∧
    (Semantic.step x H s 0 0 []).state = s1 ∧
    (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).value = Semantic.sample v1 ∧
    (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).state = s2 := by
  apply two_draws_exact
  exact finiteOracle_at _ _ _ addresses_injective_added

/-- Actual direct-style suffix stops at helperSum from its computed operands.
No prelude success or full sampled tape is inferred here. -/
theorem semanticFrom3_helperSum (x : AspisRR.Public) (H : Hash)
    (a : Nat) (coins : Coins) (store : Store) (ready : Ready) (s : State)
    (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (lam chi : Q4) (raw hs : List Q4)
    (lambda_draw_added : (Semantic.step x H s 0 0 []).value = lam)
    (chi_draw_added : (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).value = chi)
    (hh : helper lam chi = .ok raw) (hp : pad raw = .ok hs)
    (hl : hs.length = 1024) (hz : Semantic.sum hs ≠ Semantic.zero) :
    (semanticFrom3 x H a coins store ready s prior helper pad enc mask).outcome = .stopped .helperSum := by
  simp only [semanticFrom3,lambda_draw_added,chi_draw_added,hh,hp,hl,ne_eq,
    not_true_eq_false,ite_false,hz,not_false_eq_true,ite_true]

/-- Native model validity and native padding give a real helperSum suffix
whenever its two sampled operands realize the exhibited field challenges. -/
theorem exists_validCov_helperSum_suffix
    {F E A B I : Type} [Field F] [Field E] [Fintype F] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (hpivot : pivot ∉ g.inactive) (index : Nat) (variant : R0P.Variant)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) :
    let rep := canonicalRep22 base words tower
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧
      ComposeFinalW.validCov pivot base aSource bSource offCubeTerminal bTyped issued cov clear (fun _ => pre) ∧
      ∃ chi : F, helperClear23 pre index variant 1 chi ∧
      ∀ (x : AspisRR.Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
        (ready : Ready) (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum),
        (Semantic.step x H s 0 0 []).value = rep.symm 1 →
        (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).value = rep.symm chi →
        (semanticFrom3 x H a coins store ready s prior (helper23 pivot g layout rep pre index variant)
          (Semantic.applyPadding (padding23 pivot g base layout words tower rep (restrictReady21 ready))) enc mask).outcome =
          .stopped .helperSum := by
  intro rep
  obtain ⟨pre,typed,valid,_,chi,hclear,outputs⟩ :=
    exists_validCov_padded_nonzero pivot g base layout words tower hpivot index variant
      aSource bSource bTyped issued cov clear
  refine ⟨pre,typed,valid,chi,hclear,?_⟩
  intro x H a coins store ready s prior enc mask hlam hchi
  obtain ⟨raw,hs,hh,hp,hl,hz⟩ := outputs (restrictReady21 ready)
  exact semanticFrom3_helperSum x H a coins store ready s prior _ _ enc mask
    (rep.symm 1) (rep.symm chi) raw hs hlam hchi hh hp hl hz

#print axioms finiteOracle_at
#print axioms two_draws_exact
#print axioms programmed_two_draws
#print axioms semanticFrom3_helperSum
#print axioms exists_validCov_helperSum_suffix
end PTOP.ComposeCheckZero
end
