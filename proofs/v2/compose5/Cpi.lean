import compose5.Signed
import compose5.Payer
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open solana_instruction.account_meta
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h

def pageHeader : history.RootPageHeaderV1 := ⟨keyAt s 2,0#u64,0#u64,2#u16⟩
def layout : SpendLayout24 :=
  ⟨.SamePage (pageHeader s),4#usize,5#usize,6#usize,7#usize,9#usize,10#usize,
    11#usize,17#usize,18#usize⟩
def readMeta (i : Slot) : AccountMeta := ⟨keyAt s i,false,false⟩
def verifyIx : solana_instruction.Instruction :=
  ⟨keyAt s 9,alloc.slice.Slice.into_vec
    (Array.make 7#usize [readMeta s 10,readMeta s 0,readMeta s 1,readMeta s 2,readMeta s 7,readMeta s 8,readMeta s 17]).to_slice,
    alloc.slice.Slice.into_vec request.to_slice⟩
def passed := (Array.make 8#usize [a 10,a 0,a 1,a 2,a 7,a 8,a 17,a 9]).to_slice
def responseVec := alloc.slice.Slice.into_vec response.to_slice
theorem vector (x : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 x = .ok (alloc.slice.Slice.into_vec x) := by
  have copy (l : List U8) : List.clone core.clone.CloneU8.clone l = Result.ok ⟨l,rfl⟩ := by
    unfold List.clone
    rw [show core.clone.CloneU8.clone = fun x => Result.ok x from rfl]
    induction l with
    | nil => rfl
    | cons b xs ih => simp [List.mapM_with_length,ih,pure]
  unfold alloc.slice.Slice.to_vec Slice.clone
  simp only [copy,bind_tc_ok,bind_ok]
  apply congrArg Result.ok
  apply alloc.vec.Vec.ext
  exact Slice.from_val _ _

theorem deref (x : Slice U8) : (alloc.slice.Slice.into_vec x).deref = x := by
  apply (Slice.eq_iff _ _).mpr
  rw [alloc.vec.Vec.deref, Slice.from_val]
  rfl

/-- Witness only. The single 429-byte CPI uses seven read-only metas,
eight cloned infos and one 888-byte return from the verifier.
See programs/aspis-pool/src/account_write.rs lines 228–235. -/
structure CpiWitness : Prop where
  clone : ∀ i ∈ ([10,0,1,2,7,8,17,9] : List Slot), cloned (a i)
  readonly : ∀ i ∈ ([10,0,1,2,7,8,17] : List Slot),
    AccountMeta.new_readonly (keyAt s i) false = .ok (readMeta s i)
  call : account_write.invoke_for_return_data_v1 (verifyIx s) (passed s h) =
    .ok (.Ok (some (keyAt s 9,responseVec)))

theorem tagged (w : CpiWitness s h) :
    TaggedReturn (inputs s h) request.to_slice (layout s) response.to_slice := by
  obtain ⟨b10,c10⟩ := w.clone 10 (by decide)
  obtain ⟨b0,c0⟩ := w.clone 0 (by decide)
  obtain ⟨b1,c1⟩ := w.clone 1 (by decide)
  obtain ⟨b2,c2⟩ := w.clone 2 (by decide)
  obtain ⟨b7,c7⟩ := w.clone 7 (by decide)
  obtain ⟨b8,c8⟩ := w.clone 8 (by decide)
  obtain ⟨b17,c17⟩ := w.clone 17 (by decide)
  obtain ⟨b9,c9⟩ := w.clone 9 (by decide)
  refine ⟨a 0,a 1,a 2,a 7,a 8,a 9,a 10,a 17,
    readMeta s 10,readMeta s 0,readMeta s 1,readMeta s 2,readMeta s 7,readMeta s 8,readMeta s 17,_,
    (a 10,b10),(a 0,b0),(a 1,b1),(a 2,b2),(a 7,b7),(a 8,b8),(a 17,b17),(a 9,b9),keyAt s 9,responseVec,
    position s h 0 _ rfl,
    position s h 1 _ rfl,
    position s h 2 _ rfl,
    position s h 7 _ rfl,
    position s h 8 _ ?_,
    position s h 9 _ rfl,
    position s h 10 _ rfl,
    position s h 17 _ rfl,
    w.readonly 10 (by decide),
    w.readonly 0 (by decide),
    w.readonly 1 (by decide),
    w.readonly 2 (by decide),
    w.readonly 7 (by decide),
    w.readonly 8 (by decide),
    w.readonly 17 (by decide),
    vector _,c10,c0,c1,c2,c7,c8,c17,c9,w.call,rfl,deref _⟩
  change (Usize.wrapping_add 7#usize 1#usize).val = 8
  exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)
#print axioms tagged
end V2.Compose.Step3.Capture
