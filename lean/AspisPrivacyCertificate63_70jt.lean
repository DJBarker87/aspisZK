import AspisPrivacyCertificate63_70js

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

/-- Original advance producer alternatives, retaining its literal source
address and complete original site. No consumer or cross-run assertion. -/
def AdvanceOriginBound70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) (e : (Occurrence33 × Bytes) × State) : Prop :=
  (∃ (p : SemanticRail36s H s store domain) (r : Nat), r < p.cap ∧ r < 15 ∧
    advanceInput (H (semanticAbsorb36s p r)) = e.1.2 ∧
    (p.attempt,Site33.semantic r 2) = callSite36s e.1.1) ∨
  (∃ p : ArithPoint36s H s store, p.phase.val = 2 ∧ arithPointAddress36s p = e.1.2 ∧
    arithPointSite36s p = callSite36s e.1.1) ∨
  (∃ p : OpeningRowPoint36s H s store domain, p.phase.val = 2 ∧
    advanceInput (H (openingAbsorb36s p.rail p.row)) = e.1.2 ∧
    openingRowSite36s p = callSite36s e.1.1) ∨
  (∃ (p : ScannedAttempt36s H s store) (j : Nat), j < 8 ∧
    advanceInput (advanceOrbit35 H (H (scannerRoot36s H s store p)) j) = e.1.2 ∧
    (p.attempt,Site33.queryPair j 1) = callSite36s e.1.1) ∨
  (∃ p : RhoPoint36s H s store, p.phase.val = 2 ∧ rhoPointAddress36s p = e.1.2 ∧
    rhoPointSite36s p = callSite36s e.1.1)

/-- The original prefix bound is retained rather than erased by the point union. -/
theorem native_advance_origin_bound70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State) (read_added : e ∈ nativeHistory68 s0 store x u)
    (advance_added : AdvanceSite70 (callSite36s e.1.1).2) :
    AdvanceOriginBound70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store))) e := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  have start_advance : StartAdvanceSite70 (callSite36s e.1.1).2 := by
    cases h : (callSite36s e.1.1).2 <;> simp_all only [AdvanceSite70,StartAdvanceSite70]
  obtain ⟨precheck,target,reached,reads⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at reads
  rcases reads with before | after
  · obtain ⟨p,site,addr⟩ := labelled_prelude_point36s H s store e.1.1.1 target reached e before
    exact False.elim (prelude_site_not_start_advance70 p (by rwa [site]))
  · rcases labelled_after_block36s H s e.1.1.1 target e after with block | block | block
    · obtain ⟨p,site,addr,less⟩ := labelled_after_prefix_point_lt15_36s s store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added
        e.1.1.1 target reached e after block
      cases p with
      | forest p => exact False.elim (forest_site_not_start_advance70 p (by simpa only [← site,prefixPointSite36s] using start_advance))
      | start p => simpa only [← site,prefixPointSite36s,AdvanceSite70] using advance_added
      | row p r bound phase =>
        have ph : phase.val = 2 := by simpa only [← site,prefixPointSite36s,AdvanceSite70] using advance_added
        left
        refine ⟨p,r,bound,less r phase.val rfl,?_,?_⟩
        · simpa only [prefixPointAddress36s,rawPhase36s,ph,show ¬(2:Nat)=0 by decide,if_false,
            decide_true,phaseInput35,if_true] using addr
        · simpa only [prefixPointSite36s,ph] using site
    · obtain ⟨p,site,addr⟩ := labelled_after_arith_point36s s store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) e.1.1.1 target reached e after block
      right; left
      exact ⟨p,by simpa only [← site,arithPointSite36s,AdvanceSite70] using advance_added,addr,site⟩
    · obtain ⟨p,site,addr⟩ := labelled_after_opening_point36s s store (cut38 store)
        (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) guard_added precheck
        e.1.1.1 target reached e after block
      cases p with
      | start p => simpa only [← site,openingSlotSite36s,AdvanceSite70] using advance_added
      | salt p => exact False.elim (prelude_site_not_start_advance70 p (by simpa only [← site,openingSlotSite36s] using start_advance))
      | tree p => exact False.elim (forest_site_not_start_advance70 p (by simpa only [← site,openingSlotSite36s] using start_advance))
      | tail p =>
        cases p with
        | row p =>
          have ph : p.phase.val = 2 := by simpa only [← site,openingSlotSite36s,openingTailSite36s,openingRowSite36s,AdvanceSite70] using advance_added
          right; right; left
          refine ⟨p,ph,?_,site⟩
          simpa only [openingSlotAddress36s,openingTailAddress36s,openingPointAddress36s,rawPhase36s,ph,
            show ¬(2:Nat)=0 by decide,if_false,decide_true,phaseInput35,if_true] using addr
        | query p =>
          cases p with
          | root p => simpa only [← site,openingSlotSite36s,openingTailSite36s,queryPointSite36s,AdvanceSite70] using advance_added
          | pair p j bound phase =>
            have ph : phase = true := by
              cases phase <;> simp_all only [← site,openingSlotSite36s,openingTailSite36s,queryPointSite36s,AdvanceSite70,Bool.false_eq_true,if_false,if_true,reduceCtorEq]
            subst phase
            right; right; right; left
            exact ⟨p,j,bound,by simpa only [openingSlotAddress36s,openingTailAddress36s,queryPointAddress36s,phaseInput35,if_true] using addr,site⟩
        | rho p =>
          right; right; right; right
          exact ⟨p,by simpa only [← site,openingSlotSite36s,openingTailSite36s,rhoPointSite36s,AdvanceSite70] using advance_added,addr,site⟩

#print axioms native_advance_origin_bound70
end PTOP.AspisPrivacyCertificate62
