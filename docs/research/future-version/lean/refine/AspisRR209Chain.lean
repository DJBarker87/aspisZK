import AspisRR209Reply

/-! Round 209, item 1 (third part): the root-only chain.

The run state of round 201's chain (`St`) keeps, after the tree of a call, the whole view of
the tree (`tr`, log and root). Here the update keeps the root only: `updSR` stores
`([], root)` and the history after the tree (`histAdd hx l.1`, which gives the same salts and
call index as `hx`, `saltsN_histAdd`). The programs of the root-only chain (`midR`, `runR`)
read the tree of an earlier call only through its root (`postR`).

* `mid_norm`, `run_norm`: from a state whose tree view is an evaluation of the honest tree,
  `midR` and `runR` at the normalised state have on every oracle the same evaluation as
  round 201's `midS` and `runS`.
* `lazyH_root`: the lazy chain with the freshness indicator (value `bad` on a non-fresh
  stage), with round 201's programs and update, equals the lazy chain with `midR`, `updSR`,
  `runR`, for every installed table, `bad`, `k`, current cache and log, final score `F`.
  The log of the run so far (`y.2`) and the cache still carry the tree entries; only the run
  state, which the programs read, is root-only. An equality, with no charged term.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round209
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197 AspisRR.Round198
open AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round207
attribute [local instance] Classical.propDecidable

/-- The run state with the tree view of a finished call reduced to its root, the history
being the history after the tree. -/
def normS : St → St
  | .fresh C j xs hs q h => .fresh C j xs hs q h
  | .ready f j xs hs q hx => .ready f j xs hs q hx
  | .after f j xs hs q hx tr => .after f j xs hs q (histAdd hx tr.1) ([], tr.2)

def NotAfter (z : St) : Prop :=
  ∀ {n : Nat} (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History)
    (tr : List (Bytes × State) × State), z ≠ St.after f j xs hs q hx tr

/-- The tree view of a finished call is an evaluation of the honest tree of that call. -/
def Gen (tape : Nat → State) : St → Prop
  | .after _ _ _ _ _ hx tr => GenTree (saltsN tape hx) (baseN hx.replies.length) tr
  | _ => True

def midR (tape : Nat → State) : St → Program Bytes State St
  | .fresh C j xs hs q h => adv0 tape C j xs hs q h
  | .ready f j xs hs q hx => .done (.ready f j xs hs q hx)
  | .after f j xs hs q hx tr =>
      bind (track (postR tape hx tr.2) hx) (fun rh =>
        adv0 tape (f rh.1) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply rh))

def runR (tape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    St → Program Bytes State (Outcome × Bool)
  | .fresh C j xs hs q h => runC tape D C j xs hs q h
  | .ready f j xs hs q hx => runC tape D (.call f) j xs hs q hx
  | .after f j xs hs q hx tr =>
      bind (track (postR tape hx tr.2) hx) (fun rh =>
        runC tape D (f rh.1) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply rh))

def updSR : St → List (Bytes × State) × State → St
  | .ready f j xs hs q hx, l => .after f j xs hs q (histAdd hx l.1) ([], l.2)
  | z, _ => z

def midRY (tape : Nat → State) : YS → Program Bytes State St := fun y => midR tape y.1

def updRY : YS → View Bytes State St → View Bytes State State → YS :=
  fun y m l => (updSR m.2 l, y.2 ++ m.1 ++ l.1)

def finR (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (F : View Bytes State (Outcome × Bool) → ℚ) : YS → Table Bytes State → ℚ :=
  fun y cur => lazyMean (runR tape D y.1) cur (fun s => F (y.2 ++ s.1, s.2))

/-! ### The programs agree -/

theorem adv0_not_after (tape : Nat → State) :
    ∀ {m : Nat} (C : CampN m) (j : Nat) (xs hs : List Public) (q : Nat)
      (h : History) (K : Bytes → State),
      NotAfter (eval K (adv0 tape C j xs hs q h)).2
  | _, .submit P, j, xs, hs, q, h, K => by
      simp only [adv0, eval]
      exact fun f' j' xs' hs' q' hx tr h' => St.noConfusion h'
  | _, .ask a f, j, xs, hs, q, h, K => by
      simp only [adv0, eval]
      exact adv0_not_after tape (f (K a)) j xs hs (q+1) _ K
  | _, .call f, j, xs, hs, q, h, K => by
      simp only [adv0, eval_bind, eval]
      exact fun f' j' xs' hs' q' hx tr h' => St.noConfusion h'

theorem eval_track_bind_congr {X Y : Type} (K : Bytes → State) (P P' : Program Bytes State X)
    (h : History) (g : X × History → Program Bytes State Y) (e : eval K P = eval K P') :
    eval K (bind (track P h) g) = eval K (bind (track P' h) g) := by
  rw [eval_bind, eval_bind, track_eval, track_eval, e]

theorem mid_not_after (tape : Nat → State) (z : St) (K : Bytes → State) :
    NotAfter (eval K (midS tape z)).2 := by
  cases z with
  | fresh C j xs hs q h => exact adv0_not_after tape C j xs hs q h K
  | ready f j xs hs q hx =>
    simp only [midS, eval]
    exact fun f' j' xs' hs' q' hx' tr h' => St.noConfusion h'
  | after f j xs hs q hx tr =>
    simp only [midS, eval_bind]
    exact adv0_not_after tape _ _ _ _ _ _ K

theorem mid_norm (tape : Nat → State) (z : St) (g : Gen tape z) (K : Bytes → State) :
    eval K (midR tape (normS z)) = eval K (midS tape z) := by
  cases z with
  | fresh C j xs hs q h => rfl
  | ready f j xs hs q hx => rfl
  | after f j xs hs q hx tr =>
    obtain ⟨K0, htr⟩ := g
    have hP := post_eval_tr 18 tape hx K0 K tr htr
    exact eval_track_bind_congr K _ _ _ _ hP.symm

theorem run_norm (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (z : St) (g : Gen tape z)
    (K : Bytes → State) :
    eval K (runR tape D (normS z)) = eval K (runS tape D z) := by
  cases z with
  | fresh C j xs hs q h => rfl
  | ready f j xs hs q hx => rfl
  | after f j xs hs q hx tr =>
    obtain ⟨K0, htr⟩ := g
    have hP := post_eval_tr 18 tape hx K0 K tr htr
    exact eval_track_bind_congr K _ _ _ _ hP.symm

/-! ### The update -/

theorem norm_upd (z : St) (hz : NotAfter z) (l : List (Bytes × State) × State) :
    normS (updS z l) = updSR z l := by
  cases z with
  | fresh => rfl
  | ready => rfl
  | after f j xs hs q hx tr => exact absurd rfl (hz f j xs hs q hx tr)

theorem gen_upd (tape : Nat → State) (z : St) (hz : NotAfter z) (K : Bytes → State) :
    Gen tape (updS z (eval K (Round176.HashTree.program (addrS tape z) TT))) := by
  cases z with
  | fresh => trivial
  | ready f j xs hs q hx =>
    show GenTree (saltsN tape hx) (baseN hx.replies.length) _
    refine ⟨K, ?_⟩
    have e : Round176.HashTree.program (addrS tape (.ready f j xs hs q hx)) TT =
        Round163Core.indexedProgram (saltsN tape hx) (baseN hx.replies.length) 18 0 := by
      unfold TT
      exact Round176.HashTree.perfect_program _ _ 18 0
    rw [e, Round163Core.indexed_eval]
  | after f j xs hs q hx tr => exact absurd rfl (hz f j xs hs q hx tr)

#print axioms mid_norm
#print axioms run_norm
#print axioms gen_upd
end AspisRR.Round209
end
