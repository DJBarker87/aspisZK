import RplTargetCoherence

/-! Repeated positions in a sampled publication have identical leaf data.
This binds the support equations to the actual selected publication. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeArithmetic27P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Publication also identifies the actual successful sampled value. -/
theorem render_published_sampled {PC C Y R Pi : Type} (e : Environment32 PC) (gs : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) (w : Pi)
    (h : render32 e gs publish pc c r sampled = .inr (some w)) :
    ∃ y, sampled = some (some y) ∧ w = publish y r := by
  unfold render32 at h
  cases hp : e.prelude pc with
  | some tag => simp [hp] at h
  | none =>
    simp only [hp, Option.elim] at h
    cases hs : sampled with
    | none => simp [hs] at h
    | some y =>
      simp only [hs, Option.elim] at h
      cases hl : lateControl32 e gs pc c with
      | some out =>
        rw [hl] at h
        simp only [Option.getD_some] at h
        subst out
        unfold lateControl32 at hl
        split_ifs at hl <;> simp_all
      | none =>
        rw [hl] at h
        simp only [Option.getD_none] at h
        cases y with
        | none => simp at h
        | some y =>
          simp only [Option.elim, Sum.inr.injEq, Option.some.injEq] at h
          exact ⟨y, rfl, h.symm⟩

section Fields
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

theorem pubOf_leaves_coherent (qs : List Nat) (tr : TreeReader) (D : Full F E 10 64 22)
    (originals : ∀ i j : Fin 22, qs.getD i.val 0 = qs.getD j.val 0 →
      D.2.2.2.1 i = D.2.2.2.1 j)
    (folded : ∀ i j : Fin 22, qs.getD i.val 0 / 4 = qs.getD j.val 0 / 4 →
      D.2.2.2.2.2.2.2 i = D.2.2.2.2.2.2.2 j) :
    OpeningLeavesCoherent (pubOf50 g (canonicalRep22 base words tower) ext qs tr D) := by
  intro q hq q' hq' t same
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
  fin_cases t
  · change qs.getD i.val 0 = qs.getD j.val 0 at same
    have ho := originals i j same
    simp only [List.getD_eq_getElem?_getD] at same
    simp [opening, same, c1fromOrig50, ho]
  · change qs.getD i.val 0 = qs.getD j.val 0 at same
    have ho := originals i j same
    simp only [List.getD_eq_getElem?_getD] at same
    simp [opening, same, c2fromOrig50, ho]
  · change qs.getD i.val 0 / 4 = qs.getD j.val 0 / 4 at same
    have ho := folded i j same
    simp only [List.getD_eq_getElem?_getD] at same
    simp [opening, same, ho]

/-- The support's finite received positions agree with the actual decoder,
including exhaustion/default positions. -/
theorem publicIssued_query_eq (tc : Reader40) (i : Fin 22) :
    (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc).queries i =
      (decodePublic40 tc).queries.getD i.val 0 := by
  change (List.ofFn (fun j : Fin 22 => (positions40 tc).getD j.val 0 % 2^18)).getD i.val 0 =
    (positions40 tc).getD i.val 0
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (decoded_query_bounds tc i.val)

theorem sampled_pub_leaves_coherent (tc : Reader40) (tr : TreeReader)
    (y : ↥(supportT pivot base terminal
      (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc))) :
    OpeningLeavesCoherent (pubOf50 g (canonicalRep22 base words tower) ext
      (decodePublic40 tc).queries tr (injectU y.val.1.val + y.val.2.2)) := by
  apply pubOf_leaves_coherent g base words tower ext
  · intro i j same
    apply support_originals_eq pivot base terminal _ y i j
    · change (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc).queries i)).1 =
        (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc).queries j)).1
      rw [publicIssued_query_eq g base words tower ext queryPoint foldPoint,
        publicIssued_query_eq g base words tower ext queryPoint foldPoint, same]
    · change (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc).queries i)).2 =
        (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc).queries j)).2
      rw [publicIssued_query_eq g base words tower ext queryPoint foldPoint,
        publicIssued_query_eq g base words tower ext queryPoint foldPoint, same]
  · intro i j same
    apply support_folded_eq pivot base terminal _ y i j
    rw [publicIssued_query_eq g base words tower ext queryPoint foldPoint,
      publicIssued_query_eq g base words tower ext queryPoint foldPoint]
    exact same

end Fields
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.render_published_sampled
#print axioms ManySpend.Rpl.pubOf_leaves_coherent
#print axioms ManySpend.Rpl.publicIssued_query_eq
#print axioms ManySpend.Rpl.sampled_pub_leaves_coherent
