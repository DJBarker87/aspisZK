import AspisPrivacyCertificate63_70hb

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Fixed
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false

/-- Address formula for the chronological transcript. Its attachment to the
indexed native history is a separate obligation, not part of this definition. -/
def transcriptChainAddress70 (x : AspisRR.Public) (g : GamePublication) (t : Fin 115) : Bytes :=
  if t.val = 0 then AspisRR.Repaired.frameAddress x (.start g.pub.roots.1)
  else if t.val ≤ 81 then
    let r := (t.val-1)/3
    let ph := (t.val-1)%3
    if ph = 0 then AspisRR.Repaired.frameAddress x (.semantic (g.answer10 (3*r)) r
      (semanticPayload10 g r).1 (semanticPayload10 g r).2)
    else if ph = 1 then challengeInput (g.answer10 (1+3*r))
    else advanceInput (g.answer10 (1+3*r))
  else if t.val = 82 then (OpeningFrame5.start 2 (g.answer10 81)).address
  else if t.val ≤ 94 then
    let r := (t.val-83)/3+27
    let ph := (t.val-83)%3
    if ph = 0 then (OpeningFrame5.absorb (g.answer10 (if r = 27 then 82 else 3*r+1)) r
      (g.payload10 r)).address
    else if ph = 1 then challengeInput (g.answer10 (3*r+2))
    else advanceInput (g.answer10 (3*r+2))
  else if t.val = 95 then (OpeningFrame5.absorb (g.answer10 94) 31 (g.payload10 31)).address
  else if t.val ≤ 111 then
    let i := (t.val-96)/2
    if (t.val-96)%2 = 0 then challengeInput (g.answer10 (95+2*i))
    else advanceInput (g.answer10 (95+2*i))
  else if t.val = 112 then
    let before := match (scanner10 g).outcome with
      | .accepted _ s => s | .exhausted _ => zero
    (OpeningFrame5.absorb before 32 []).address
  else if t.val = 113 then challengeInput (g.answer10 112)
  else advanceInput (g.answer10 112)

/-- One address step for the ENTIRE transcript, with only strictly earlier
answers and the current payload. No coordinate or family-specific lemma is
introduced. Native index alignment and reverse-use nonselection remain open. -/
theorem transcript_chain_address_step70 (x : AspisRR.Public) (g h : GamePublication) (t : Fin 115)
    (earlier_added : ∀ r, r < t.val → g.answer10 r = h.answer10 r)
    (payload_added :
      if t.val = 0 then g.pub.roots.1 = h.pub.roots.1
      else if t.val ≤ 81 ∧ (t.val-1)%3 = 0 then
        semanticPayload10 g ((t.val-1)/3) = semanticPayload10 h ((t.val-1)/3)
      else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
        g.payload10 ((t.val-83)/3+27) = h.payload10 ((t.val-83)/3+27)
      else if t.val = 95 then g.payload10 31 = h.payload10 31 else True) :
    transcriptChainAddress70 x g t = transcriptChainAddress70 x h t := by
  by_cases z : t.val = 0
  · have pay : g.pub.roots.1 = h.pub.roots.1 := by simpa only [if_pos z] using payload_added
    simp only [transcriptChainAddress70,if_pos z,pay]
  by_cases sem : t.val ≤ 81
  · by_cases ph : (t.val-1)%3 = 0
    · have pay : semanticPayload10 g ((t.val-1)/3) = semanticPayload10 h ((t.val-1)/3) := by
        simpa only [if_neg z,if_pos (And.intro sem ph)] using payload_added
      have prev := earlier_added (3*((t.val-1)/3)) (by omega)
      simp only [transcriptChainAddress70,if_neg z,if_pos sem,if_pos ph,prev,pay]
    · have prev := earlier_added (1+3*((t.val-1)/3)) (by omega)
      simp only [transcriptChainAddress70,if_neg z,if_pos sem,if_neg ph,prev]
  by_cases start : t.val = 82
  · have prev := earlier_added 81 (by omega)
    simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_pos start,prev]
  by_cases opening : t.val ≤ 94
  · have lower : 83 ≤ t.val := by omega
    by_cases ph : (t.val-83)%3 = 0
    · have upper : t.val ≤ 92 := by omega
      have pay : g.payload10 ((t.val-83)/3+27) = h.payload10 ((t.val-83)/3+27) := by
        simpa only [if_neg z,if_neg (show ¬(t.val ≤ 81 ∧ (t.val-1)%3 = 0) by omega),
          if_pos (And.intro lower (And.intro upper ph))] using payload_added
      have prev := earlier_added (if (t.val-83)/3+27 = 27 then 82 else 3*((t.val-83)/3+27)+1) (by split_ifs <;> omega)
      simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_pos opening,if_pos ph,prev,pay]
    · have prev := earlier_added (3*((t.val-83)/3+27)+2) (by omega)
      simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_pos opening,if_neg ph,prev]
  by_cases scan : t.val = 95
  · have pay : g.payload10 31 = h.payload10 31 := by
      simpa only [if_neg z,if_neg (show ¬(t.val ≤ 81 ∧ (t.val-1)%3 = 0) by omega),
        if_neg (show ¬(83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0) by omega),if_pos scan] using payload_added
    have prev := earlier_added 94 (by omega)
    simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,if_pos scan,prev,pay]
  by_cases pairs : t.val ≤ 111
  · have prev := earlier_added (95+2*((t.val-96)/2)) (by omega)
    simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,if_neg scan,if_pos pairs,prev]
  by_cases rho : t.val = 112
  · have pair_eq : (List.range 8).map (scannerPair10 g) = (List.range 8).map (scannerPair10 h) := by
      apply List.map_congr_left
      intro i hi
      have ib : i < 8 := List.mem_range.mp hi
      have p0 := earlier_added (95+2*i) (by omega)
      have p1 := earlier_added (96+2*i) (by omega)
      have p2 := earlier_added (97+2*i) (by omega)
      simp only [scannerPair10,p0,p1,p2]
    have absorbed := earlier_added 95 (by omega)
    have outcome : (scanner10 g).outcome = (scanner10 h).outcome := by
      simp only [QueryReceipt5.outcome,scanner10,pair_eq,absorbed]
    simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,if_neg scan,if_neg pairs,if_pos rho,outcome]
  · have prev := earlier_added 112 (by have := t.isLt; omega)
    simp only [transcriptChainAddress70,if_neg z,if_neg sem,if_neg start,if_neg opening,if_neg scan,if_neg pairs,if_neg rho,prev]

#print axioms transcript_chain_address_step70
end PTOP.AspisPrivacyCertificate62
