import AspisHonestScheduleTrace
import R0P.Semantics

/-! Node-compression blocks with the actual schedule and Poseidon fill.
The left digest is absorbed at rate eight; the right digest and reduced
right tweak occupy the initial capacity half. No permutation is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestNodeTrace
open R0P
variable {K : Type} [Field K]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition

def initial (right : Digest K) : Fin 16 → K := fun l =>
  if h : l.val < 8 then 0
  else if l.val = 15 then right 7 - (1051521018 : K)
  else right ⟨l.val-8, by omega⟩

def seed (A : Trace K) (left right : Fin 57 → Digest K) : Trace K := fun c b =>
  if hb : b.val/16 < 57 ∧ ScheduleNode (b.val/16) then
    if hc : c.val < 16 then
      if b.val%16 = 0 then initial (right ⟨b.val/16, hb.1⟩) ⟨c.val,hc⟩
      else if b.val%16 = 12 then
        if hl : c.val < 8 then left ⟨b.val/16,hb.1⟩ ⟨c.val,hl⟩ else 0
      else A c b
    else A c b
  else A c b

def trace (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K) : Trace K :=
  HonestScheduleTrace.trace pub (seed A left right)

theorem initial_read (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    poseidonState (trace pub A left right) block 0 = initial (right block) := by
  have hf : ¬ ScheduleFull pub.variant block.val := by
    unfold ScheduleNode ScheduleFull at *; omega
  funext l
  change HonestPoseidonTrace.fill _ (l.castAdd 13) (poseidonBlockRow block 0) = _
  rw [HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (Or.inl (by
    dsimp [poseidonBlockRow]; omega))))]
  by_cases hl : l.val < 8 <;>
    simp [HonestScheduleTrace.seed, seed, poseidonBlockRow, hf, hn, initial, hl]

theorem absorption_read (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    poseidonState (trace pub A left right) block 12 =
      fun l => if h : l.val < 8 then left block ⟨l.val,h⟩ else 0 := by
  funext l
  change HonestPoseidonTrace.fill _ (l.castAdd 13) (poseidonBlockRow block 12) = _
  rw [HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (Or.inr (by
    dsimp [poseidonBlockRow]; omega))))]
  have hs : ScheduleAbsorbs pub.variant block.val l.val ↔ 8 ≤ l.val := by
    unfold ScheduleAbsorbs ScheduleNode at *
    split_ifs <;> omega
  by_cases hl : l.val < 8 <;>
    simp [HonestScheduleTrace.seed, seed, poseidonBlockRow, hn, hs, hl,
      show (16*block.val+12)/16 = block.val by omega]

theorem absorbed_input (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    poseidonAbsorbedInput (trace pub A left right) block =
      fun l => if h : l.val < 8 then left block ⟨l.val,h⟩
        else if l.val = 15 then right block 7 - (1051521018 : K)
        else right block ⟨l.val-8, by omega⟩ := by
  have hi := initial_read pub A left right block hn
  have ha := absorption_read pub A left right block hn
  funext l
  unfold poseidonAbsorbedInput
  split_ifs with h h15
  · change poseidonState _ block 0 l + poseidonState _ block 12 l = _
    rw [congrFun hi l, congrFun ha l]
    simp [initial, h]
  · exact (congrFun hi l).trans (by simp [initial, h, h15])
  · exact (congrFun hi l).trans (by simp [initial, h, h15])

/-- Literal node output equals the unchanged spend-model node hash. -/
theorem output (pub : Public K) (A : Trace K) (left right : Fin 57 → Digest K)
    (block : Fin 57) (hn : ScheduleNode block.val) :
    digestOf (poseidonState (trace pub A left right) block 11) =
      nodeCompress (left block) (right block) := by
  rw [trace, HonestScheduleTrace.trace, HonestPoseidonTrace.output pub]
  change digestOf (poseidonPermutation (poseidonAbsorbedInput (trace pub A left right) block)) = _
  rw [absorbed_input pub A left right block hn]
  rfl

#print axioms initial_read
#print axioms absorption_read
#print axioms absorbed_input
#print axioms output
end AspisRefine.HonestNodeTrace
