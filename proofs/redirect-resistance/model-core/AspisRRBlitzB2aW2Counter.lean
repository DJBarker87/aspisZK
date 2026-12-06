import AspisRRBlitzB2aW2Model

/-! Zero-raw-budget preflight with one delivered chain and one hidden initial
point. This is a counterexample to the proposed CHAIN-ONLY implication, not
an accepted-payment counterexample: the two-read prefix is not an accepted
40-row verifier, and no full ProgProvider campaign is constructed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisR1

/-- Owner 0 is the delivered chain. Owner 1 is a hidden call for x whose
initial output equals owner 0's initial output. All values are coin-fixed. -/
def mergeTable (x y : AspisRR.Public) (root s : State) : List (Bytes × State × Nat) :=
  [(AspisRR.Fixed.semanticStartAddress x root,s,1),
   (AspisRR.Fixed.semanticStartAddress y root,s,0),
   (RawTranscriptFrameBytes.rowZero s,s,0),
   (AspisRR.Fixed.challengeInput s,s,0)]

def prefixLog (x : AspisRR.Public) (root s : State) : List (Bytes × State) :=
  [(AspisRR.Fixed.semanticStartAddress x root,s),
   (RawTranscriptFrameBytes.rowZero s,s), (AspisRR.Fixed.challengeInput s,s)]

theorem prefix_own_chain (x : AspisRR.Public) (root s : State) :
    ChainAt x (prefixLog x root s) root (fun _ => []) 1 1 s := by
  apply ChainAt.step 0 0 1 s s (ChainAt.start 0 s rfl) (by omega) (by omega)
  simp only [prefixLog,AspisRR.Round220.producing_one]
  rfl

def prefixProgram (x : AspisRR.Public) (root : State) : HonestCall.Program Bytes State Unit :=
  .ask (AspisRR.Fixed.semanticStartAddress x root) fun s =>
    .ask (RawTranscriptFrameBytes.rowZero s) fun t =>
      .ask (AspisRR.Fixed.challengeInput t) fun _ => .done ()

theorem merge_lookup (x y : AspisRR.Public) (root s : State) :
    findPatch (mergeTable x y root s) (AspisRR.Fixed.semanticStartAddress x root) = some (s,1) ∧
    findPatch (mergeTable x y root s) (RawTranscriptFrameBytes.rowZero s) = some (s,0) ∧
    findPatch (mergeTable x y root s) (AspisRR.Fixed.challengeInput s) = some (s,0) := by
  have xz : AspisRR.Fixed.semanticStartAddress x root ≠ RawTranscriptFrameBytes.rowZero s := by
    intro h
    have hl := AspisRR.Round220.start_length x root
    rw [h,AspisRR.Round220.rowZero_length] at hl
    omega
  have yz : AspisRR.Fixed.semanticStartAddress y root ≠ RawTranscriptFrameBytes.rowZero s := by
    intro h
    have hl := AspisRR.Round220.start_length y root
    rw [h,AspisRR.Round220.rowZero_length] at hl
    omega
  have zq : RawTranscriptFrameBytes.rowZero s ≠ AspisRR.Fixed.challengeInput s := by
    intro h
    have hl := congrArg List.length h
    rw [AspisRR.Round220.rowZero_length] at hl
    simp only [AspisRR.Fixed.challengeInput,List.length_append,bytes_length,List.length_singleton] at hl
    omega
  simp only [mergeTable,findPatch,ite_true, xz,yz,zq,
    AspisRR.Round76.start_ne_challenge x root s,AspisRR.Round76.start_ne_challenge y root s,ite_false,and_self]

/-- A delivered marker followed by the new statement's prefix uses only
installed answers. The ACTUAL coupled translator makes no raw oracle asks. -/
theorem one_delivered_hidden_prefix (x y : AspisRR.Public) (root s : State)
    (H : Bytes → State) (different : x.pubBytes ≠ y.pubBytes) (iv : State) (T : List State) :
    let ps := mergeTable x y root s
    let trace : PTrace Unit Unit Unit Bytes State Unit Unit :=
      .mark (.replyReturned 0 (some ()) true) (plift (.verifier 0) (prefixProgram x root))
    ChainAt x (prefixLog x root s) root (fun _ => []) 1 1 s ∧
    ChainAt y (prefixLog y root s) root (fun _ => []) 1 1 s ∧
    x.pubBytes ≠ y.pubBytes ∧
    coupleT (stopK (Publication := Unit)) trace ⟨ps,[]⟩ [] = .stop ∧
    ¬ BinCombinedMerkleCollision.Coll iv 0 (([] : List (Bytes × State)),()) ∧
    ¬ AspisRR.RealReuseKS.TargetHit T (([] : List (Bytes × State)),()) := by
  dsimp only
  obtain ⟨hx,hz,hq⟩ := merge_lookup x y root s
  refine ⟨prefix_own_chain x root s,prefix_own_chain y root s,different,?_,coll_zero_false iv _,?_⟩
  · simp only [coupleT,trMark,prefixProgram,plift,lift,embed,hx,hz,hq,stopK]
  · rintro ⟨z,h,_⟩
    exact List.not_mem_nil h

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.prefix_own_chain
#print axioms AspisRR.BlitzB2aW2.prefix_own_chain
#check AspisRR.BlitzB2aW2.merge_lookup
#print axioms AspisRR.BlitzB2aW2.merge_lookup
#check AspisRR.BlitzB2aW2.one_delivered_hidden_prefix
#print axioms AspisRR.BlitzB2aW2.one_delivered_hidden_prefix
