import CausalHonest6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

def addedSlots6 : OpeningCut6 → Nat
  | .variant => 0
  | .weightsAllocation => 7
  | .evaluationAllocation => 10
  | .queryExhausted => 4*2^18+29
  | .success => 4*2^18+32

def N6 : Nat := N4 + 4*2^18+32

theorem N6_value : N6 = 3553382 := by
  have value (n : Nat) (h : n = 2504774) : n+4*2^18+32 = 3553382 := by
    norm_num [h]
  exact value N4 N4_value

theorem blockReads5_length (b : Block5) : b.reads.length = 3 := by rfl

theorem foldedEvents6_reads_length (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (sreads x (foldedEvents6 x H d h)).length = PModel.offset h (h+1) := by
  have he := congrArg List.length (folded_reads6 x H d h)
  simpa only [List.length_map,body_reads_length6] using he.symm

theorem queryAnswers5_reads_length (H : Hash) (s : State) (p : Bytes) :
    (queryAnswers5 H s p).reads.length = 17 := by
  simpa only [queryCode5_eval] using queryCode5_slots H s p

theorem openingCode_exact_slots {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State) :
    let o := eval H (openingCode a m x v s attempt ctx seed)
    o.1.length = addedSlots6 o.2.cut := by
  have h18 : PModel.offset 18 (18+1) = 524287 := Semantic.height18_reads
  simp only [openingCode_eval]
  unfold closedOpening6
  split
  · simp [emptyOpening6,OpeningResult6.reads,addedSlots6,sreads]
  · try dsimp only
    split
    · simp [OpeningResult6.reads,emptyOpening6,addedSlots6,sreads,blockReads5_length]
    · try dsimp only
      split
      · simp [OpeningResult6.reads,emptyOpening6,addedSlots6,sreads,blockReads5_length]
      · try dsimp only
        split <;>
          simp only [OpeningResult6.reads,emptyOpening6,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.cons_append,
            List.length_append,List.length_cons,List.length_nil,Option.map_some,Option.getD_some,
            Option.map_none,Option.getD_none,blockReads5_length,foldedEvents6_reads_length,
            h18,queryAnswers5_reads_length,addedSlots6,reads,List.length_map,
            saltTrace_length3,List.nil_append] <;> omega

theorem openingCode_slots {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State) :
    (eval H (openingCode a m x v s attempt ctx seed)).1.length ≤ 4*2^18+32 := by
  rw [openingCode_exact_slots]
  cases (eval H (openingCode a m x v s attempt ctx seed)).2.cut <;> simp [addedSlots6]

theorem afterPrefix6_slots {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    (eval H (afterPrefix6 a d x helper padding enc mask p)).1.length ≤ 4*2^18+32 := by
  unfold afterPrefix6
  split
  · simp [eval]
  · simp only [eval_bind,eval,List.append_nil]
    exact openingCode_slots ..

theorem honestCode6_slots {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    (eval H (honestCode6 data seed x h helper padding enc mask a4 a5)).1.length ≤ N6 := by
  simp only [honestCode6,eval_bind,record_eval,List.length_append]
  have hp := honestCode4_slots data seed x h H helper padding enc mask a4
  have ht := afterPrefix6_slots a5 (data seed) x H helper padding enc mask
    (eval H (honestCode4 data seed x h helper padding enc mask a4))
  unfold N6
  omega

theorem guarded6_slots {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    (eval H (honestCodeGuarded6 data seed x h helper padding enc mask a4 a5)).1.length ≤ N6 := by
  unfold honestCodeGuarded6
  split
  · exact honestCode6_slots ..
  · simp [eval]

/-- Append these ranges to slotClasses4 P. B is the actual reached prefix
length, including sampler rejections. Tree level l has width 2^(17-l).
The rho range is omitted on exhaustion; all eight query pairs remain. -/
def slotClasses6 (P : Nat) : List (String × Nat × Nat) :=
  let B := slice4Base P+36
  let L := 2^18
  slotClasses4 P ++
  [("opening start",B,B+1),("row27 gamma",B+1,B+4),
   ("row28 kappa",B+4,B+7),("row29 alpha0",B+7,B+10),
   ("folded salt derivations (binding,salt per i)",B+10,B+10+2*L),
   ("folded leaves",B+10+2*L,B+10+3*L),
   ("folded parents",B+10+3*L,B+9+4*L),
   ("row30 root||c1 then alpha1",B+9+4*L,B+12+4*L),
   ("row31 final absorb",B+12+4*L,B+13+4*L)] ++
  (List.range 8).flatMap (fun k =>
    [("query squeeze",B+13+4*L+2*k,B+14+4*L+2*k),
     ("query advance",B+14+4*L+2*k,B+15+4*L+2*k)]) ++
  [("row32 rho",B+29+4*L,B+32+4*L)]

/-- Singleton salt and parent-level subranges in source order. -/
def saltSlots6 (B i : Nat) : List (String × Nat × Nat) :=
  [("attempt binding",B+10+2*i,B+11+2*i),("salt",B+11+2*i,B+12+2*i)]
def parentSlots6 (B l : Nat) : Nat × Nat :=
  (B+10+2*2^18+PModel.offset 18 (l+1), B+10+2*2^18+PModel.offset 18 (l+2))

#print axioms N6_value
#print axioms openingCode_exact_slots
#print axioms honestCode6_slots
#print axioms guarded6_slots
end PVSim.Causal
end
