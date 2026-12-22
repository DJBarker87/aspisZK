import ClientRanges
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def evaluate (ws : WorkerScratch24) (q1_packed : Packed) (leaf_base : Usize) :
    Result (BlockDomainF5 × Output × Channels × alloc.vec.Vec speed_kernels.m31_simd.M31x4) := do
  let start ← lift (Std.Usize.wrapping_mul leaf_base 4#usize)
  let bdf1 ←
    f5w24_prover.BlockDomainF5.fill_block ws.dom ws.shared1024 start
  let a1 ← Array.index_usize q1_packed 0#usize
  let (v3, index_mut_back) ← Array.index_mut_usize ws.ch 0#usize
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v3)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut ws.scratch)
  let (s2, s3) ← f5w24_prover.BlockDomainF5.eval_256_m31x4 bdf1 a1 s s1
  let a2 ← Array.index_usize q1_packed 1#usize
  let v4 := deref_mut_back s2
  let a3 := index_mut_back v4
  let (v5, index_mut_back1) ← Array.index_mut_usize a3 1#usize
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v5)
  let v6 := deref_mut_back1 s3
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
  let (s6, s7) ←
    f5w24_prover.BlockDomainF5.eval_256_m31x4 bdf1 a2 s4 s5
  let a4 ← Array.index_usize q1_packed 2#usize
  let v7 := deref_mut_back2 s6
  let a5 := index_mut_back1 v7
  let (v8, index_mut_back2) ← Array.index_mut_usize a5 2#usize
  let (s8, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v8)
  let v9 := deref_mut_back3 s7
  let (s9, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v9)
  let (s10, s11) ←
    f5w24_prover.BlockDomainF5.eval_256_m31x4 bdf1 a4 s8 s9
  let v10 := deref_mut_back4 s10
  let a6 := index_mut_back2 v10
  let v11 ← f5w24_prover.pack_folded a6 ws.folded_leaf_bufs
  ok (bdf1,v11,a6,deref_mut_back5 s11)

def baseIndex (i : Usize) := Usize.wrapping_shl i (UScalar.cast .U32 SUBTREE_BITS)

def foldedEval (w : WorkerScratch24) (data : Slice U8) (seed : Seed) :=
  data.val.length = 12288 ∧ ∀ job, deserialize_q1_packed data = .ok (.Ok job) →
    ∀ i : Usize, i.val < 2048 → ∀ ws o,
    foldedRun seed job (cutoff 2097152#usize) 0#usize i (w,alloc.vec.Vec.new U8) = .ok (ws,o) →
    ∃ d bytes ch scratch, evaluate ws job (baseIndex i) = .ok (d,bytes,ch,scratch) ∧
      256*160 ≤ bytes.deref.val.length

def finish (ws : WorkerScratch24) (o : Output) (d : BlockDomainF5) (bytes : Output)
    (ch : Channels) (s : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (a : Hashes) :
    Result (WorkerScratch24 × Output) := do
  let (root,v) ← reduce_subtree_root Host.Insts.Aspis_coreDigestDigest32 () a true
  let out ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o root.to_slice
  ok ({ ws with dom := d, folded_leaf_bufs := bytes, ch := ch, scratch := s, sub_buf := ⟨v⟩ },out)

theorem activeEq (seed : Seed) (job : Packed) (top i : Usize) (lt : i < top)
    (ws : WorkerScratch24) (o : Output) :
    foldedStep seed job top i (ws,o) = (do
      let (d,bytes,ch,s) ← evaluate ws job (baseIndex i)
      let a ← hash_c2_leaves_batch 114#u8 seed (baseIndex i) bytes.deref ws.sub_buf.slice
      finish ws o d bytes ch s a) := by
  simp only [foldedStep,lt,ite_true,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,
    hash_folded_active_g_batch,evaluate,finish,baseIndex,Std.bind_assoc]

theorem foldedSuccess (hash : Total) (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) (eval : foldedEval w data seed)
    (b : Usize) (le : b.val ≤ 8192) :
    ∃ out last, folded_subtrees_range_24 w data seed 0#usize b = .ok (.Ok out,last) ∧
      sizes last ∧ last.shared1024 = w.shared1024 := by
  obtain ⟨job,dec⟩ := Decoding.q1Decode data eval.1
  let top := cutoff 2097152#usize
  let start := (w,alloc.vec.Vec.new U8)
  let inv := fun z : WorkerScratch24 × Output => sizes z.1 ∧ z.1.shared1024 = w.shared1024
  have done : ∃ z, foldedRun seed job top 0#usize b start = .ok z ∧ inv z := by
    apply progress (foldedIter ..) inv start ⟨widths w hw,rfl⟩
    rintro i hi ⟨ws,o⟩ h ⟨⟨hl,ht⟩,shared⟩
    change ws.sub_buf.slice.val.length = 256 at ht
    have out := foldedLength _ _ _ _ _ (Nat.zero_le _) _ _ h
    change o.val.length = 0 + (i.val-0)*32 at out
    have endStep (d u c s) (a : Hashes) (size : a.val.length = 256) :
        ∃ z, finish ws o d u c s a = .ok z ∧ inv z := by
      obtain ⟨root,v,red,len⟩ := reduced hash a (by omega)
      obtain ⟨p,add,_⟩ := appendRoot o root (by omega)
      simp only [finish,red,uncurry,bind_ok,add]
      exact ⟨_,rfl,⟨hl,len.trans size⟩,shared⟩
    by_cases lt : i < top
    · have active : i.val < 2048 := inactiveStart ▸ (show i.val < (cutoff 2097152#usize).val from lt)
      obtain ⟨d,u,c,s,e,r⟩ := eval.2 job dec i active ws o h
      obtain ⟨a,ha,len⟩ := c2Leaves hash 114#u8 u.deref seed (baseIndex i) ws.sub_buf.slice
        (by rw [ht]; exact r)
      simp only [activeEq seed job top i lt,e,uncurry,bind_ok,ha]
      exact endStep d u c s a (len.trans ht)
    obtain ⟨a,ha,len⟩ := folded_inactive_gLeaves hash seed (baseIndex i) ws.sub_buf.slice
    unfold baseIndex at ha
    simp only [foldedStep,lt,ite_false,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,ha]
    exact endStep ws.dom ws.folded_leaf_bufs ws.ch ws.scratch a (len.trans ht)
  obtain ⟨⟨last,o⟩,h,good⟩ := done
  have lower : ¬ 0#usize > b := Nat.not_lt.mpr (Nat.zero_le _)
  have upper : ¬ b > 8192#usize := Nat.not_lt.mpr le
  simp only [foldedRun,start,top,cutoff] at h
  refine ⟨o,last,?_,good⟩
  simp only [folded_subtrees_range_24,lower,upper,ite_false,top_leaves_eq,bind_ok,dec,
    core.result.Result.Insts.CoreOpsTry.branch,lift,alloc.vec.Vec.with_capacity,
    fibres,h,uncurry]

#print axioms foldedSuccess
end V2.ClientProof.Interval
