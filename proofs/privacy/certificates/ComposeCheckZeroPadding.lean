import ComposeCheckZeroRaw
import ComposeCheckZeroSpend

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot ComposeArithmetic23P ComposeArithmetic22P ComposeArithmetic18P
open PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- With zero padding values, the active-set shape is arbitrary and the
literal padding callback is the identity on every correctly sized raw list. -/
theorem padding_zero_values (p : Semantic.Padding) (hz : ∀ i, p.values i = Semantic.zero)
    (raw : List Q4) (hl : raw.length = 1024) : Semantic.applyPadding p raw = .ok raw := by
  have hv : p.values = (fun _ => Semantic.zero) := funext hz
  have filt (xs : List (Fin 1024)) (q : Q4) :
      (xs.filterMap (fun i => if p.active i then none else some Semantic.zero)).foldl Semantic.add q = q := by
    induction xs generalizing q with
    | nil => rfl
    | cons i xs ih =>
      by_cases ha : p.active i = true
      · simpa only [List.filterMap_cons,ha,ite_true] using ih q
      · simpa [List.filterMap_cons,ha,add_zeroQ] using ih q
  have bad : ¬ (raw.length ≠ 1024 ∨
      (∃ i, p.active i = true ∧ p.values i ≠ Semantic.zero) ∨
      Semantic.sum ((List.finRange 1024).filterMap (fun i => if p.active i then none else some (p.values i))) ≠ Semantic.zero) := by
    simp only [hl,ne_eq,not_true_eq_false,hv,not_false_eq_true,and_false,exists_const,
      Semantic.sum,filt,or_self,not_false_eq_true]
  simp only [Semantic.applyPadding,if_neg bad]
  have zzip (xs : List Q4) : xs.zipWith Semantic.add (List.replicate xs.length Semantic.zero) = xs := by
    induction xs with
    | nil => rfl
    | cons q xs ih => simp only [List.length_cons,List.replicate_succ,List.zipWith_cons_cons,add_zeroQ,ih]
  have mconst (xs : List (Fin 1024)) : xs.map p.values = List.replicate xs.length Semantic.zero := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.map_cons,List.length_cons,List.replicate_succ,hz,ih]
  have mp : (List.finRange 1024).map p.values = List.replicate 1024 Semantic.zero := by
    simpa only [List.length_finRange] using mconst (List.finRange 1024)
  rw [mp,← hl,zzip]

 theorem rep_symm_zero {F : Type} [Field F] (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b) : rep.symm 0 = Semantic.zero := by
  apply rep.injective
  simp only [Equiv.apply_symm_apply,rep_zero_of_add rep addLaw_added]

section Ready
variable {F E : Type} [Field F] [Field E] [Fintype F] (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)

def zeroSourcesReady : Ready21 :=
  let raw := (jointEquiv23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) base layout words tower).symm (0,0)
  ⟨fun _ => [], List.ofFn (fun i => (raw.1 i).val), List.ofFn (fun i => (raw.2 i).val)⟩

theorem zeroSourcesReady_pair :
    readyPair23 pivot g base layout words tower (zeroSourcesReady pivot g base layout words tower) = 0 := by
  unfold zeroSourcesReady readyPair23
  rw [ready_words23]
  simp only [Equiv.apply_symm_apply,Option.getD_some]

 theorem zeroSourcesReady_padding :
    ∀ i, (padding23 pivot g base layout words tower (canonicalRep22 base words tower)
      (zeroSourcesReady pivot g base layout words tower)).values i = Semantic.zero := by
  intro i
  change (canonicalRep22 base words tower).symm
    (LateRowsPivot.balanceColumnsAt pivot g.inactive
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
        (readyPair23 pivot g base layout words tower (zeroSourcesReady pivot g base layout words tower)).2) 26
      (layout.phys i)) = Semantic.zero
  rw [zeroSourcesReady_pair]
  simp only [Prod.snd_zero,map_zero,Pi.zero_apply]
  exact rep_symm_zero _ (ComposeFinal52P.addLaw52 base words tower)

end Ready
#print axioms padding_zero_values
#print axioms zeroSourcesReady_pair
#print axioms zeroSourcesReady_padding
end PTOP.ComposeCheckZero
end
