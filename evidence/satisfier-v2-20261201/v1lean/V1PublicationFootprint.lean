import ComposeReadback50cP

noncomputable section
open Classical
namespace V1Close
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P PTOP.ComposeArithmetic22P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.deprecated false

/-- Exact tree-value slots used in a published opening. -/
def pathValueSlots (b : Block33) (base q : Nat) : List (Block33 × Nat) :=
  [(b,base+q)] ++ (List.range 18).map (fun l =>
    (b,base+(PModel.offset 18 l + siblingIndex8 (q / 2^l))))

def queryValueSlots (q : Nat) : List (Block33 × Nat) :=
  [(.c1Salts,2*q+1),(.c2Salts,2*q+1),(.opening,10+(2*(q/4)+1))] ++
  pathValueSlots .prefixTranscript 0 q ++
  pathValueSlots .prefixTranscript (2*2^18+6) q ++
  pathValueSlots .opening (10+2*2^18) (q/4)

def rootValueSlots : List (Block33 × Nat) :=
  [(.prefixTranscript,PModel.offset 18 18 + 0),
   (.prefixTranscript,2*2^18+6+(PModel.offset 18 18 + 0)),
   (.opening,10+2*2^18+(PModel.offset 18 18 + 0))]

/-- A fixed query list determines all publication tree reads. No field record,
witness, or source code enters this footprint. -/
def publicationSlots (qs : List Nat) : List (Block33 × Nat) :=
  rootValueSlots ++ (List.ofFn (fun i : Fin 22 => queryValueSlots (qs.getD i.val 0))).flatten

def AgreeSlots (Q : List (Block33 × Nat)) (r r' : Block33 → Nat → State) : Prop :=
  ∀ q ∈ Q, r q.1 q.2 = r' q.1 q.2

theorem agreeSlots_mono {Q R : List (Block33 × Nat)} {r r' : Block33 → Nat → State}
    (h : AgreeSlots R r r') (hQR : ∀ q ∈ Q, q ∈ R) : AgreeSlots Q r r' :=
  fun q hq => h q (hQR q hq)

theorem pathValues_congr (b : Block33) (base q : Nat) (r r' : Block33 → Nat → State)
    (h : AgreeSlots (pathValueSlots b base q) r r') :
    r b (base+q) = r' b (base+q) ∧
    (List.range 18).map (fun l => r b (base+(PModel.offset 18 l + siblingIndex8 (q / 2^l)))) =
    (List.range 18).map (fun l => r' b (base+(PModel.offset 18 l + siblingIndex8 (q / 2^l)))) := by
  constructor
  · exact h (b,base+q) (List.mem_append_left _ (by simp))
  · apply List.map_congr_left
    intro l hl
    exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨l,hl,rfl⟩))

theorem openingsOf50_congr {F E : Type} [Field F] [Field E]
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (qs : List Nat) (r r' : Block33 → Nat → State)
    (dd : Full F E 10 64 22)
    (h : ∀ i : Fin 22, AgreeSlots (queryValueSlots (qs.getD i.val 0)) r r') :
    openingsOf50 rep ext qs r dd = openingsOf50 rep ext qs r' dd := by
  unfold openingsOf50
  congr 1
  funext i
  let q := qs.getD i.val 0
  have hq : AgreeSlots (queryValueSlots q) r r' := h i
  have hp1 : AgreeSlots (pathValueSlots .prefixTranscript 0 q) r r' := by
    apply agreeSlots_mono hq
    intro z hz
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz))
  have hp2 : AgreeSlots (pathValueSlots .prefixTranscript (2*2^18+6) q) r r' := by
    apply agreeSlots_mono hq
    intro z hz
    exact List.mem_append_left _ (List.mem_append_right _ hz)
  have hp3 : AgreeSlots (pathValueSlots .opening (10+2*2^18) (q/4)) r r' := by
    apply agreeSlots_mono hq
    intro z hz
    exact List.mem_append_right _ hz
  have hs1 : r .c1Salts (2*q+1) = r' .c1Salts (2*q+1) :=
    hq (.c1Salts,2*q+1) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))
  have hs2 : r .c2Salts (2*q+1) = r' .c2Salts (2*q+1) :=
    hq (.c2Salts,2*q+1) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))
  have hs3 : r .opening (10+(2*(q/4)+1)) = r' .opening (10+(2*(q/4)+1)) :=
    hq (.opening,10+(2*(q/4)+1)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))
  obtain ⟨hv1,hl1⟩ := pathValues_congr _ _ _ r r' hp1
  obtain ⟨hv2,hl2⟩ := pathValues_congr _ _ _ r r' hp2
  obtain ⟨hv3,hl3⟩ := pathValues_congr _ _ _ r r' hp3
  simp only [Nat.zero_add] at hv1 hl1
  change QueryOpening8.mk q _ _ _ = QueryOpening8.mk q _ _ _
  rw [hs1,hs2,hs3,hv1,hv2,hv3,hl1,hl2,hl3]

theorem pubOf50_congr {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (qs : List Nat) (r r' : Block33 → Nat → State)
    (dd : Full F E 10 64 22) (h : AgreeSlots (publicationSlots qs) r r') :
    pubOf50 g rep ext qs r dd = pubOf50 g rep ext qs r' dd := by
  have hr : AgreeSlots rootValueSlots r r' := by
    apply agreeSlots_mono h
    intro q hq
    exact List.mem_append_left _ hq
  have hq : ∀ i : Fin 22, AgreeSlots (queryValueSlots (qs.getD i.val 0)) r r' := by
    intro i q hq
    exact h q (List.mem_append_right _ (List.mem_flatten.mpr
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hq⟩))
  have h1 := hr (.prefixTranscript,PModel.offset 18 18 + 0) (by simp [rootValueSlots])
  have h2 := hr (.prefixTranscript,2*2^18+6+(PModel.offset 18 18 + 0)) (by simp [rootValueSlots])
  have h3 := hr (.opening,10+2*2^18+(PModel.offset 18 18 + 0)) (by simp [rootValueSlots])
  dsimp only at h1 h2 h3
  unfold pubOf50
  rw [h1,h2,h3,openingsOf50_congr rep ext qs r r' dd hq]

#print axioms agreeSlots_mono
#print axioms pathValues_congr
#print axioms openingsOf50_congr
#print axioms pubOf50_congr
end V1Close
