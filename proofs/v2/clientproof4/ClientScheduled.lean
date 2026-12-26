import ClientFoldRange
import ClientAllocation
import ClientReplay

namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``V2.ClientProof.Interval.c1Buffers,``V2.ClientProof.Interval.c2Buffers,
              ``V2.ClientProof.Interval.c1Success,``V2.ClientProof.Interval.c2Success,
              ``V2.ClientProof.Interval.foldedSuccess] do
      let _ ← (abstractHash n (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch
open scoped Classical
open V2.ClientProof.Interval (pos pos_val Seed Output sizes widths)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

def evaluation (p : Phase) (b : Slice U8) (s : Seed) :=
  match p with
  | .c1 => ClientHash.V2.ClientProof.Interval.c1Eval (host H) (fast H) w b s
  | .c2 => ClientHash.V2.ClientProof.Interval.c2Eval (host H) (fast H) w b s
  | .folded => ClientHash.V2.ClientProof.Interval.foldedEval (host H) (fast H) w b s

theorem runPrefix (hw : WorkerScratch24.new = .ok (.Ok w)) (p : Phase) (b : Slice U8) (s : Seed)
    (ev : evaluation H w p b s) (k : Nat) (bound : k ≤ units p) :
    ∃ out last, work H p w b s 0#usize (pos k) = .ok (.Ok out,last) ∧
      sizes last ∧ last.shared1024 = w.shared1024 := by
  have le := (pos_val p k bound).le.trans bound
  have total : ClientHash.V2.ClientProof.Interval.Total (host H) (fast H) :=
    fun _ => ⟨_,rfl⟩
  cases p
  · exact ClientHash.V2.ClientProof.Interval.c1Success (host H) (fast H) total w hw b s ev _ le
  · exact ClientHash.V2.ClientProof.Interval.c2Success (host H) (fast H) total w hw b s ev _ le
  · exact ClientHash.V2.ClientProof.Interval.foldedSuccess (host H) (fast H) total w hw b s ev _ le

def prior (p : Phase) (mid : WorkerScratch24) : WorkerScratch24 :=
  let u := { w with dom := mid.dom, ch := mid.ch, scratch := mid.scratch }
  match p with
  | .c1 => {u with c1_leaf_bufs := mid.c1_leaf_bufs}
  | .c2 => {u with c2_leaf_bufs := mid.c2_leaf_bufs}
  | .folded => {u with folded_leaf_bufs := mid.folded_leaf_bufs}

theorem resetHashes (hw : WorkerScratch24.new = .ok (.Ok w)) (p : Phase) (b : Slice U8)
    (s : Seed) (i j : Nat) (mid : WorkerScratch24)
    (len : sizes mid) (same : mid.shared1024 = w.shared1024) :
    transfer H p b s i j mid (prior w p mid) := by
  have a := len.1.trans (widths w hw).1.symm
  have t := len.2.trans (widths w hw).2.symm
  cases p
  · exact fun out last => ClientHash.V2.ClientProof.Interval.c1Buffers (host H) (fast H)
      mid (prior w .c1 mid) b s (pos i) (pos j) out last same rfl rfl rfl rfl a t
  · exact fun out last => ClientHash.V2.ClientProof.Interval.c2Buffers (host H) (fast H)
      mid (prior w .c2 mid) b s (pos i) (pos j) out last same rfl rfl rfl rfl a t
  · exact replayFolded H b s i j mid (prior w .folded mid) ⟨same,rfl,rfl,rfl,rfl,t⟩

def independent (p : Phase) (b : Slice U8) (s : Seed) :=
  ∀ k : Fin (count p), active p (k.val*chunk p) → ∀ front mid,
    work H p w b s 0#usize (pos (k.val*chunk p)) = .ok (.Ok front,mid) →
      transfer H p b s (k.val*chunk p) ((k.val+1)*chunk p) (prior w p mid) w

theorem replay (hw : WorkerScratch24.new = .ok (.Ok w)) (p : Phase) (b : Slice U8)
    (s : Seed) (ev : evaluation H w p b s) (ind : independent H w p b s) :
    Replay H w p b s := by
  intro k front mid run
  have le := (Nat.mul_le_mul_right (chunk p) k.isLt.le).trans (partition p).1.le
  obtain ⟨o,last,ok,len,same⟩ := runPrefix H w hw p b s ev _ le
  have eq := congrArg Prod.snd (Result.ok_injective (ok.symm.trans run))
  change last = mid at eq
  subst last
  split
  · rename_i active
    intro bytes u done
    obtain ⟨v,h⟩ := resetHashes H w hw p b s _ _ mid len same bytes u done
    exact ind k active front mid run bytes v h
  exact len.2.trans (widths w hw).2.symm

#print axioms runPrefix
#print axioms replay
end V2.ClientProof.Workspace
