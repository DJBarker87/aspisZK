import V1PublicationFootprint
import ComposeReplayXc

noncomputable section
open Classical
namespace V1Close
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeReadback50P PTOP.ComposeFactor33P PTOP.ComposeArithmetic22P
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.deprecated false

/-- Parent replay slots follow the public position and path length only. -/
def parentSlots (b : Block33) (base : Nat) : Nat → Nat → Nat → List (Block33 × Nat)
  | _,_,0 => []
  | level,pos,n+1 => (b,base + PModel.offset treeHeightX (level+1) + pos/2) ::
      parentSlots b base (level+1) (pos/2) n

def pathReplaySlots (b : Block33) (base : Nat) (p : TreeOpening8) : List (Block33 × Nat) :=
  parentSlots b base 0 p.position p.siblings.length

def queryReplaySlots (q : QueryOpening8) : List (Block33 × Nat) :=
  pathReplaySlots .prefixTranscript 0 q.c1 ++
  pathReplaySlots .prefixTranscript (2*2^18+6) q.c2 ++
  pathReplaySlots .opening (10+2*2^18) q.folded

def forestReplaySlots (p : Publication) : List (Block33 × Nat) :=
  p.openings.flatMap queryReplaySlots

def headSlots : List (Block33 × Nat) := [(.precommit,0),(.sourceBinding,1)]

def replaySlots (p : Publication) : List (Block33 × Nat) := forestReplaySlots p ++ headSlots

theorem parentReads_congr (x : AspisRR.Public) (r r' : Block33 → Nat → State)
    (b : Block33) (base : Nat) : ∀ (ss : List State) (level pos : Nat) (current : State),
    AgreeSlots (parentSlots b base level pos ss.length) r r' →
      parentReadsX x r b base level pos current ss = parentReadsX x r' b base level pos current ss := by
  intro ss
  induction ss with
  | nil => intro level pos current h; rfl
  | cons sibling rest ih =>
    intro level pos current h
    have hh := h (b,base + PModel.offset treeHeightX (level+1) + pos/2) (List.mem_cons_self)
    have ht : AgreeSlots (parentSlots b base (level+1) (pos/2) rest.length) r r' :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    dsimp only at hh
    simp only [parentReadsX, hh, ih _ _ _ ht]

theorem pathReads_congr (x : AspisRR.Public) (r r' : Block33 → Nat → State)
    (b : Block33) (base : Nat) (p : TreeOpening8) (h : AgreeSlots (pathReplaySlots b base p) r r') :
    pathReadsX x r b base p = pathReadsX x r' b base p := by
  unfold pathReadsX
  rw [parentReads_congr x r r' b base p.siblings 0 p.position p.leaf.digest h]

theorem queryPaths_congr (x : AspisRR.Public) (r r' : Block33 → Nat → State)
    (q : QueryOpening8) (h : AgreeSlots (queryReplaySlots q) r r') :
    queryPathsX x r q = queryPathsX x r' q := by
  have h1 : AgreeSlots (pathReplaySlots .prefixTranscript 0 q.c1) r r' :=
    agreeSlots_mono h (fun _ hz => List.mem_append_left _ (List.mem_append_left _ hz))
  have h2 : AgreeSlots (pathReplaySlots .prefixTranscript (2*2^18+6) q.c2) r r' :=
    agreeSlots_mono h (fun _ hz => List.mem_append_left _ (List.mem_append_right _ hz))
  have h3 : AgreeSlots (pathReplaySlots .opening (10+2*2^18) q.folded) r r' :=
    agreeSlots_mono h (fun _ hz => List.mem_append_right _ hz)
  unfold queryPathsX
  rw [pathReads_congr x r r' _ _ _ h1,pathReads_congr x r r' _ _ _ h2,
    pathReads_congr x r r' _ _ _ h3]

theorem forestReads_congr (x : AspisRR.Public) (r r' : Block33 → Nat → State)
    (p : Publication) (h : AgreeSlots (forestReplaySlots p) r r') :
    forestReadsX x r p = forestReadsX x r' p := by
  unfold forestReadsX
  change (p.openings.map (queryPathsX x r)).flatten = (p.openings.map (queryPathsX x r')).flatten
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q hq
  exact queryPaths_congr x r r' q (fun z hz => h z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))

theorem replayLog_congr (x : AspisRR.Public) (p : Publication) (variant : PVSim.Prelude.Byte) (pv nonce : State)
    (tc tc' : Reader40) (r r' : Block33 → Nat → State)
    (ht : transcriptAnswersX tc = transcriptAnswersX tc') (h : AgreeSlots (replaySlots p) r r') :
    replayLogX x p variant pv nonce tc r = replayLogX x p variant pv nonce tc' r' := by
  have hf : AgreeSlots (forestReplaySlots p) r r' :=
    agreeSlots_mono h (fun _ hz => List.mem_append_left _ hz)
  have hh : AgreeSlots headSlots r r' :=
    agreeSlots_mono h (fun _ hz => List.mem_append_right _ hz)
  have h0 := hh (.precommit,0) (by simp [headSlots])
  have h1 := hh (.sourceBinding,1) (by simp [headSlots])
  dsimp only at h0 h1
  simp only [replayLogX,transcriptLogX,ht,forestReads_congr x r r' p hf,headReadsX,h0,h1]

/-- Replay footprint of any generated publication, without generating its
field values or tree answers. -/
def publicReplaySlots (qs : List Nat) : List (Block33 × Nat) :=
  (List.ofFn (fun i : Fin 22 =>
    parentSlots .prefixTranscript 0 0 (qs.getD i.val 0) 18 ++
    parentSlots .prefixTranscript (2*2^18+6) 0 (qs.getD i.val 0) 18 ++
    parentSlots .opening (10+2*2^18) 0 ((qs.getD i.val 0)/4) 18)).flatten ++ headSlots

theorem replaySlots_public {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (qs : List Nat) (r : Block33 → Nat → State)
    (dd : Full F E 10 64 22) : replaySlots (pubOf50 g rep ext qs r dd) = publicReplaySlots qs := by
  change ((openingsOf50 rep ext qs r dd).map queryReplaySlots).flatten ++ headSlots = _
  simp only [openingsOf50,List.map_ofFn,Function.comp_def,queryReplaySlots,pathReplaySlots,
    List.length_map,List.length_range,publicReplaySlots]

def fullPublicationSlots (qs : List Nat) : List (Block33 × Nat) :=
  publicationSlots qs ++ publicReplaySlots qs

theorem fullPublication_congr {F E Pi : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (qs : List Nat) (r r' : Block33 → Nat → State)
    (dd : Full F E 10 64 22) (publish0 : Publication → Pi)
    (x : AspisRR.Public) (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc tc' : Reader40)
    (ht : transcriptAnswersX tc = transcriptAnswersX tc')
    (h : AgreeSlots (fullPublicationSlots qs) r r') :
    (publish0 (pubOf50 g rep ext qs r dd),replayLogX x (pubOf50 g rep ext qs r dd) variant pv nonce tc r) =
    (publish0 (pubOf50 g rep ext qs r' dd),replayLogX x (pubOf50 g rep ext qs r' dd) variant pv nonce tc' r') := by
  have hp : AgreeSlots (publicationSlots qs) r r' :=
    agreeSlots_mono h (fun _ hz => List.mem_append_left _ hz)
  have hr : AgreeSlots (replaySlots (pubOf50 g rep ext qs r' dd)) r r' := by
    rw [replaySlots_public]
    exact agreeSlots_mono h (fun _ hz => List.mem_append_right _ hz)
  rw [pubOf50_congr g rep ext qs r r' dd hp,replayLog_congr x _ variant pv nonce tc tc' r r' ht hr]

#print axioms parentReads_congr
#print axioms pathReads_congr
#print axioms queryPaths_congr
#print axioms forestReads_congr
#print axioms replayLog_congr
#print axioms replaySlots_public
#print axioms fullPublication_congr
end V1Close
