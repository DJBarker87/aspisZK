import ComposeReplayXa
import CausalGamePublication10

noncomputable section
open Classical
namespace PTOP.ComposeReplayX
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open ComposeWidths35P ComposeFactor33P
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Coordinates of the 115 transcript answers in the published attempt. -/
def transcriptCoordinateX (i : Nat) : Block33 × Nat :=
  if i = 0 then (.prefixTranscript, 2 * 2^18 - 1)
  else if i ≤ 81 then
    let r := (i - 1) / 3
    let ph := (i - 1) % 3
    if r < 15 then (.prefixTranscript, posPrefix40 r ph)
    else (.arithmetic, 3 * (r - 15) + ph)
  else if i = 82 then (.opening, 0)
  else if i ≤ 94 then
    let j := i - 83
    if j < 9 then (.opening, 1+j) else (.opening, B40+9+(j-9))
  else if i = 95 then (.opening, B40+12)
  else if i ≤ 111 then (.opening, B40+13+(i-96))
  else (.opening, B40+29+(i-112))

def transcriptAnswersX (read : Reader40) : List State :=
  (List.range 115).map fun i => let c := transcriptCoordinateX i; read c.1 c.2

def transcriptLogX (x : AspisRR.Public) (p : Publication) (read : Reader40) : List (Bytes × State) :=
  transcriptReads10 x ⟨p, transcriptAnswersX read⟩

theorem flatMap_const_lengthX {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, h]; ring

theorem transcriptLogX_length (x : AspisRR.Public) (p : Publication) (read : Reader40) :
    (transcriptLogX x p read).length = 115 := by
  let g : GamePublication := ⟨p, transcriptAnswersX read⟩
  have h1 : ((List.range 27).flatMap (fun r => (semanticRow10 g r).reads x)).length = 81 := by
    rw [flatMap_const_lengthX _ _ 3 (fun _ => rfl)]; simp
  have h2 : ((List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads)).length = 12 := by
    rw [flatMap_const_lengthX _ _ 3 (fun _ => rfl)]; simp
  have h3 : (((List.range 8).map (scannerPair10 g)).flatMap Pair5.reads).length = 16 := by
    rw [flatMap_const_lengthX _ _ 2 (fun _ => rfl)]; simp
  simp only [Block5.reads] at h2
  change (transcriptReads10 x g).length = 115
  simp only [transcriptReads10, List.length_append, List.length_singleton, h1, h2,
    QueryReceipt5.reads, scanner10, List.length_cons, h3, Block5.reads, List.length_nil]

#print axioms transcriptLogX_length
end PTOP.ComposeReplayX
end
