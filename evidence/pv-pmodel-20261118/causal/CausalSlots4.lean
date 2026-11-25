import CausalHonest4

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

def N4 : Nat := N3+36

theorem N4_value : N4 = 2504774 := by rw [N4,N3_value]

/-- Exact count, including the extra-mask row that has been read but not
appended. Boundary r: 3r; extra r: 3(r+1); terminal: 30; circles: 36. -/
def addedSlots4 (o : Result4) : Nat :=
  match o.cut with
  | .prefix => 0
  | .sumcheck (.boundary r) => 3*r
  | .sumcheck (.extraMask r) => 3*(r+1)
  | .sumcheck .terminal => 30
  | .equalCirclePoints | .success => 36

theorem suffixCode4_count {C : Type} (a : Arith4 C) (columns : C) (s : Semantic.Success)
    (x : Public) (H : Hash) (p : JointCall SRun) :
    let t := eval H (suffixCode4 a columns s x p)
    t.1.length = addedSlots4 t.2 ∧ t.1.length ≤ 36 := by
  obtain ⟨o,ho,he⟩ := sumcheckCode_eval a columns s x H 10 0 (initialCursor4 a columns s)
  have hc := sumcheck_count4 a columns s x H 10 0 (initialCursor4 a columns s) o ho
  simp only [suffixCode4,eval_bind,he]
  cases hh : o.cut with
  | some why =>
    simp only [hh,eval,List.append_nil]
    rw [rows_length4]
    cases why <;> simp_all [sumCount4,addedSlots4,finishSum4] <;> omega
  | none =>
    simp only [hh,eval_bind,circleCode_eval,eval,List.append_nil,List.length_append]
    rw [rows_length4]
    have hn : o.rows.length = 10 := by simpa [hh,sumCount4] using hc.1
    simp only [finishCircle4]
    split <;> simp [hn,Row4.reads,addedSlots4]

theorem afterPrefix4_count {C : Type} (a : Arith4 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × JointCall SRun) :
    let t := eval H (afterPrefix4 a d x helper padding enc mask p)
    t.1.length = addedSlots4 t.2 ∧ t.1.length ≤ 36 := by
  unfold afterPrefix4
  cases hm : prefixMaterial4 d x p.1 helper padding enc mask with
  | none => simp [eval,addedSlots4]
  | some m => exact suffixCode4_count a _ _ x H p.2

theorem honestCode4_slots {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    (eval H (honestCode4 data seed x h helper padding enc mask a)).1.length ≤ N4 := by
  rw [honestCode4_eval,List.length_append]
  have hp := honestCode3_slots data seed x h H helper padding enc mask
  have ht := afterPrefix4_count a (data seed) x H helper padding enc mask
    (eval H (honestCode3 data seed x h helper padding enc mask))
  unfold N4
  omega

theorem honestCode4_exact_added {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    let t := eval H (honestCode4 data seed x h helper padding enc mask a)
    t.1.length = (eval H (honestCode3 data seed x h helper padding enc mask)).1.length +
      addedSlots4 t.2 := by
  rw [honestCode4_eval]
  simp only [List.length_append]
  rw [(afterPrefix4_count a (data seed) x H helper padding enc mask _).1]

/-- Ordered zero-based, half-open success ranges. The prefix ranges retain
slice 3's actual prelude count P (including sampler rejections). Each row's
three singleton ranges are explicit; k=0..9 are rows 15..24, k=10,11 circles. -/
def slice4Base (P : Nat) : Nat := P+4*2^18+44

def slotClasses4 (P : Nat) : List (String × Nat × Nat) :=
  slotClasses3 P ++ (List.range 12).flatMap (fun k =>
    let b := slice4Base P+3*k
    [("determined-by-publication candidate: absorb",b,b+1),
     ("determined-by-publication candidate: squeeze",b+1,b+2),
     ("determined-by-publication candidate: advance",b+2,b+3)])

inductive ReadClass4 where | absorb | squeeze | advance
inductive CarrierKind4 where | previousChainedState | earlierAbsorbAnswer

/-- Candidate classification, not a claim of publication or a probability
law. On extra-mask refusal the current record was NOT appended: recovering
that absorb address from a published transcript needs a separate publication
premise. Squeeze/advance carry an earlier received absorb answer in all paths. -/
structure ClassifiedRead4 where
  query : Bytes × State
  kind : ReadClass4
  carrierKind : CarrierKind4
  carrier : State

def classifyRow4 (x : Public) (z : Row4) : List ClassifiedRead4 :=
  [⟨(frameAddress x (.semantic z.before z.row z.tag z.payload),z.absorbed),
      .absorb,.previousChainedState,z.before⟩,
   ⟨(frameAddress x (.challenge z.absorbed),z.squeezed),.squeeze,.earlierAbsorbAnswer,z.absorbed⟩,
   ⟨(frameAddress x (.advance z.absorbed),z.advanced),.advance,.earlierAbsorbAnswer,z.absorbed⟩]

theorem classifyRow4_exact (x : Public) (z : Row4) :
    (classifyRow4 x z).map ClassifiedRead4.query = z.reads x := by rfl

theorem classifyRows4_exact (x : Public) (zs : List Row4) :
    (zs.flatMap (classifyRow4 x)).map ClassifiedRead4.query =
      zs.flatMap (fun z => z.reads x) := by
  simp [List.map_flatMap,Function.comp_def,classifyRow4_exact]

inductive CutVisibility4 where | publicCheck | privateCheck | mixed

/-- Checks, rather than the event of reaching the checks, are classified.
Boundary reads the interpolated witness-derived 28-value polynomial and
running claim. Terminal reads columns, prefix challenges, alpha, running
(the source oracle includes claims, public terminal relation, mask and extra).
Extra-mask has ONLY round and derived alpha as operands. EqualCirclePoints
has ONLY the two sampled points. Prefix classifications remain slice 3's. -/
def cutVisibility4 : Cut4 → Option CutVisibility4
  | .prefix => none
  | .sumcheck (.boundary _) | .sumcheck .terminal => some .privateCheck
  | .sumcheck (.extraMask _) | .equalCirclePoints => some .publicCheck
  | .success => none

#print axioms N4_value
#print axioms suffixCode4_count
#print axioms afterPrefix4_count
#print axioms honestCode4_slots
#print axioms honestCode4_exact_added
#print axioms classifyRows4_exact
end PVSim.Causal
end
