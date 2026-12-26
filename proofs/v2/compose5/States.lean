import compose5.Legs
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

variable (s : PoolPubkeyBytesRow)
abbrev Copy := account_write.AccountCopyV1
def tokenCopy (s : PoolPubkeyBytesRow) (n : U64) (b : Array U8 165#usize) : Copy :=
  ⟨pk s pk_token,n,alloc.slice.Slice.into_vec b.to_slice⟩
def prepared (i : Slot) : Copy :=
  if i = 4 then ⟨pk s program,1224960#u64,alloc.slice.Slice.into_vec (zeroData 48#usize)⟩
  else if i = 5 then {copyAt s 5 with copied_lamports := 499632701280#u64}
  else copyAt s i
def middle (i : Slot) : Copy :=
  if i = 12 then tokenCopy s 2039280#u64 midVault
  else if i = 13 then tokenCopy s 10000000#u64 after_dest
  else prepared s i
def paidOut (i : Slot) : Copy :=
  if i = 12 then tokenCopy s 2039280#u64 after_vault
  else if i = 16 then tokenCopy s 10000000#u64 after_payout
  else middle s i
def physical (f : Slot → Copy) : State :=
  Function.extend (keyAt s) f (fun k => ⟨k,0#u64,alloc.vec.Vec.new U8⟩)
theorem onSlot (f : Slot → Copy) (i : Slot) : physical s f (keyAt s i) = f i :=
  (injective s).extend_apply _ _ _
theorem frame (f g : Slot → Copy)
    (h : ∀ i, (f i).copied_owner = pk s program → g i = f i) :
    AtomPoolOwnerWriteRow24 (pk s program) (physical s f) (physical s g) := by
  intro k own
  have e : physical s g k = physical s f k := by
    by_cases l : ∃ i, keyAt s i = k
    · obtain ⟨i,rfl⟩ := l
      rw [onSlot] at own
      rw [onSlot,onSlot,h i own]
    · simp [physical, Function.extend,l]
  rw [e]
  exact ⟨own,rfl,le_rfl⟩

theorem frames :
    AtomPoolOwnerWriteRow24 (pk s program) (initial s) (physical s (prepared s)) ∧
    AtomPoolOwnerWriteRow24 (pk s program) (physical s (prepared s)) (physical s (middle s)) ∧
    AtomPoolOwnerWriteRow24 (pk s program) (physical s (middle s)) (physical s (paidOut s)) := by
  have nt : pk s pk_token ≠ pk s program := unique s (by decide)
  have ns : pk s (address 6) ≠ pk s program := unique s (by decide)
  refine ⟨frame s (copyAt s) _ ?_,frame s _ _ ?_,frame s _ _ ?_⟩
  · intro i e
    unfold prepared
    split
    · subst i; exact False.elim (ns e)
    split
    · subst i; exact False.elim (ns e)
    rfl
  · intro i e
    unfold middle
    split
    · subst i; exact False.elim (nt e)
    split
    · subst i; exact False.elim (nt e)
    rfl
  · intro i e
    unfold paidOut
    split
    · subst i; exact False.elim (nt e)
    split
    · subst i; exact False.elim (nt e)
    rfl
#print axioms frames
end V2.Compose.Step3.Capture
