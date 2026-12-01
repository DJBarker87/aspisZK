import AspisPrivacyCertificate62n1
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
attribute [local irreducible] gameTree62 guarded33 honestCallGuarded21 Finset.univ Fintype.card S57 fresh
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The raw byte in a position log belongs to the symbolic branch support.
This induction never evaluates any concrete call. -/
theorem pos_address {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (sigma : ↥S → State) : ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State)
    (u : Fin n → State) (r : Res38 Addr O), posRun38 S ad sigma n p c u = some r →
    ∀ e ∈ r.evs, e.ra.2 ∈ ComposeP.addresses n (erase33 p) := by
  intro n
  induction n with
  | zero =>
    intro p c u r hr e he
    cases p with
    | done o => cases Option.some.inj hr; exact False.elim (List.not_mem_nil he)
    | ask ra k => cases hr
  | succ n ih =>
    intro p c u r hr e he
    cases p with
    | done o => cases Option.some.inj hr; exact False.elim (List.not_mem_nil he)
    | ask ra k =>
      cases ht : posRun38 S ad sigma n (k (read33 S c sigma (ad ra.2) (u 0)))
          (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (u 0)))) (Fin.tail u) with
      | none => simp only [posRun38,ht,Option.map_none] at hr; cases hr
      | some t =>
        simp only [posRun38,ht,Option.map_some,Option.some.injEq] at hr
        subst r
        simp only [cons38,List.mem_cons] at he
        rcases he with rfl | he
        · simp only [erase33,ComposeP.addresses,Finset.mem_insert_self]
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_biUnion.mpr
          exact ⟨read33 S c sigma (ad ra.2) (u 0),Finset.mem_univ _,ih _ _ _ _ ht e he⟩

#print axioms pos_address
end PTOP.AspisPrivacyCertificate62.AdaptiveDecoder
