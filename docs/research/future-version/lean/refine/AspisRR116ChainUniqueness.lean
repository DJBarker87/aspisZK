import AspisRR116EarliestEligible

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round116
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance

/-- Actual chronological cuts have nested strict prefixes. In particular an
earlier cut's current input is in every later cut's strict prefix. -/
theorem cut_order {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (i j : Nat) (f g : Round72.QueryCut)
    (fi : (Round72.cuts H T [] [])[i]? = some f)
    (gj : (Round72.cuts H T [] [])[j]? = some g) (lt : i < j) :
    (∀ av ∈ f.beforeLog, av ∈ g.beforeLog) ∧ (f.address,f.answer) ∈ g.beforeLog := by
  have flen : f.beforeLog.length = i := by simpa using (Round73.indexed_cut H T [] [] i f fi).1
  have glen : g.beforeLog.length = j := by simpa using (Round73.indexed_cut H T [] [] j g gj).1
  obtain ⟨ft,fs⟩ := (Round72.cut_prefix H T [] [] f (List.mem_of_getElem? fi)).1
  obtain ⟨gt,gs⟩ := (Round72.cut_prefix H T [] [] g (List.mem_of_getElem? gj)).1
  have fw : (run H T).1 = f.beforeLog ++ (f.address,f.answer)::ft := by simpa using fs
  have gw : (run H T).1 = g.beforeLog ++ (g.address,g.answer)::gt := by simpa using gs
  have inG : ∀ b av, b < j → (run H T).1[b]? = some av → av ∈ g.beforeLog := by
    intro b av bound hit
    rw [gw,List.getElem?_append_left (by omega)] at hit
    exact List.mem_of_getElem? hit
  constructor
  · intro av mem
    obtain ⟨b,hit⟩ := List.mem_iff_getElem?.mp mem
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    apply inG b av (by omega)
    rw [fw,List.getElem?_append_left bound]
    exact hit
  · apply inG i (f.address,f.answer) lt
    rw [fw,← flen,List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl

/-- At most ONE actual index per selected chain satisfies EarliestEligible.
Chain identity here is equality of the prefix-selected absorb, not an
assumption of uniqueness or a verifier-count hypothesis. -/
theorem at_most_one_per_chain {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (i j : Nat) (f g : Round72.QueryCut) (s t : Round105.Selection)
    (fi : (Round72.cuts H T [] [])[i]? = some f)
    (gj : (Round72.cuts H T [] [])[j]? = some g)
    (first : EarliestEligible (Round105.prefixOfCut f) s)
    (second : EarliestEligible (Round105.prefixOfCut g) t)
    (same : Round113.selectedAbsorb (Round105.prefixOfCut f) s =
      Round113.selectedAbsorb (Round105.prefixOfCut g) t) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · have order := cut_order H T i j f g fi gj lt
    exact False.elim (later_excluded _ _ s t order.1 first.1 same ⟨f.answer,order.2⟩ second)
  · exact eq
  · have order := cut_order H T j i g f gj fi gt
    exact False.elim (later_excluded _ _ t s order.1 second.1 same.symm ⟨g.answer,order.2⟩ first)

#print axioms cut_order
#print axioms at_most_one_per_chain
end AspisRR.Round116
end
