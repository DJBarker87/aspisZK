import AspisRR201Chain
import AspisRR196_191Fixture
import AspisRR180Collect

/-! Round 201, item 1 (program part): `genN` as a chain of (program, honest tree) stages.

`CampN` interleaves adversary reads and honest calls. Each honest call of `genN` is the
sampler, then the published code, which is the honest tree (a `capture` of
`Round176.HashTree.program` over the leaf addresses of the call's salts) followed by the
rest of the code (public semantic phase and the two opening replays). This file proves, for
every campaign, tape, decoder and oracle, that the program `erase (genN tape C D)` has the
same evaluation on every oracle as `runS tape D (fresh C ..)`, and that

  `runS y  ~  bind (midS y) (fun z => bind (capture (program (addrS z) T)) (fun tr => runS (updS z tr)))`

where `midS y` is the adversary reads and the sampler of the next honest call (and, for a
state after a tree, the rest of the previous call), `T = perfect 18 0`, and `updS` records
the tree view. Equality is of evaluations at every complete oracle (`Eqv`), the form that
transports the lazy law. No program, tape or campaign is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round201
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-! ### Program calculus -/

theorem bind_assoc' {X Y R : Type} (p : Program Bytes State X) (f : X → Program Bytes State Y)
    (g : Y → Program Bytes State R) :
    bind (bind p f) g = bind p (fun x => bind (f x) g) := by
  induction p with
  | done o => rfl
  | ask a k ih => simp only [AspisV8R19.OracleProgramOps.bind]; congr 1; funext v; exact ih v

theorem bind_done' {X Y : Type} (a : X) (f : X → Program Bytes State Y) :
    bind (Program.done a) f = f a := rfl

theorem track_bind {X Y : Type} (p : Program Bytes State X) (q : X → Program Bytes State Y)
    (h : History) :
    track (bind p q) h = bind (track p h) (fun r => track (q r.1) r.2) := by
  induction p generalizing h with
  | done o => rfl
  | ask a k ih =>
    simp only [AspisV8R19.OracleProgramOps.bind, track]; congr 1; funext v; exact ih v _

/-- Equality of evaluations at every complete oracle. -/
def Eqv {X : Type} (p q : Program Bytes State X) : Prop :=
  ∀ K : Bytes → State, eval K p = eval K q

theorem Eqv.refl {X : Type} (p : Program Bytes State X) : Eqv p p := fun _ => rfl

theorem Eqv.trans {X : Type} {p q r : Program Bytes State X} (a : Eqv p q) (b : Eqv q r) :
    Eqv p r := fun K => (a K).trans (b K)

theorem Eqv.symm {X : Type} {p q : Program Bytes State X} (a : Eqv p q) : Eqv q p :=
  fun K => (a K).symm

theorem eqv_bind {X Y : Type} {p p' : Program Bytes State X} {f g : X → Program Bytes State Y}
    (hp : Eqv p p') (hf : ∀ x, Eqv (f x) (g x)) : Eqv (bind p f) (bind p' g) := by
  intro K
  rw [eval_bind, eval_bind, hp K]
  dsimp only
  rw [hf _ K]

theorem eqv_ask {X : Type} (a : Bytes) {f g : State → Program Bytes State X}
    (h : ∀ v, Eqv (f v) (g v)) : Eqv (Program.ask a f) (Program.ask a g) := by
  intro K
  simp only [eval]
  rw [h (K a) K]

theorem lazy_eqv {X : Type} {p q : Program Bytes State X} (hpq : Eqv p q)
    (t : Table Bytes State) (F : View Bytes State X → ℚ) :
    lazyMean p t F = lazyMean q t F :=
  Round179.cached_eval_transport p q t F F (fun H => by rw [hpq])

theorem lazy_capture {X : Type} (p : Program Bytes State X) (t : Table Bytes State)
    (G : View Bytes State (List (Bytes × State) × X) → ℚ) :
    lazyMean (Round87.capture p) t G = lazyMean p t (fun r => G (r.1, r)) :=
  Round179.cached_eval_transport _ _ t G _ (fun H => by rw [Round87.capture_eval])

/-- The history after a list of reads. -/
def histAdd (h : History) (L : List (Bytes × State)) : History :=
  ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩

theorem track_capture {X Z : Type} (p : Program Bytes State X) (h : History)
    (N : (List (Bytes × State) × X) × History → Program Bytes State Z) :
    Eqv (bind (track (Round87.capture p) h) N)
      (bind (Round87.capture p) (fun tr => N (tr, histAdd h tr.1))) := by
  intro K
  rw [eval_bind, eval_bind, track_eval, Round87.capture_eval]
  rfl

/-! ### The states, the pieces of a stage -/

inductive St
  | fresh {n : Nat} (C : CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
  | ready {n : Nat} (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History)
  | after {n : Nat} (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History)
      (tr : List (Bytes × State) × State)

def St.stages : St → Nat
  | @St.fresh n _ _ _ _ _ _ => n
  | @St.ready n _ _ _ _ _ _ => n
  | @St.after n _ _ _ _ _ _ _ => n

def St.isStart : St → Prop
  | .fresh .. => True
  | .ready .. => False
  | .after .. => True

/-- The verifier on the forged input, as in `AspisRR.experiment`. -/
def Vt (D : LiteralByteProtocol.Decoder) (o : Outcome) : Program Bytes State (Outcome × Bool) :=
  bind (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery) (fun ok => .done (o, ok))

/-- The sampler of call `j`, then the published code; the reply is the code's reply. -/
def simr (tape : Nat → State) : Fin 1 → Public → History → Program Bytes State Reply :=
  fun s x h => bind (callCodeN tape s x h) (fun r => .done r.reply)

/-- Adversary reads from the campaign until the next honest call's sampler has run. -/
def adv0 (tape : Nat → State) : {n : Nat} → CampN n → Nat → List Public → List Public → Nat →
    History → Program Bytes State St
  | _, .submit P, j, xs, hs, q, h => .done (.fresh (.submit P) j xs hs q h)
  | _, .ask a f, j, xs, hs, q, h => .ask a (fun v => adv0 tape (f v) j xs hs (q+1)
      ⟨put h.table a v, h.log ++ [(a, v)], h.replies⟩)
  | _, .call f, j, xs, hs, q, h =>
      bind (track (sampleN tape j 0) h) (fun xh => .done (.ready f j xs hs q xh.2))

/-- The code of the call after its tree: the rest of the joint program, then the publication. -/
def postN (tape : Nat → State) (hx : History) (tr : List (Bytes × State) × State) :
    Program Bytes State (JointCall SRun) :=
  bind (Round87.capture (Round77.buildProgram Round155.fixedPublic tr.2 Round87.payload 71))
      fun chain => bind (.ask (Fixed.challengeInput chain.2) fun v =>
        .ask (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 0) fun u =>
        .ask (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 1) fun w =>
          .done (Round163Core.jointFinish (saltsN tape hx) (baseN hx.replies.length) 18
            Round155.fixedPublic hx tr.1 chain.1 chain.2 v u w))
    (fun c => .done (Round163Core.publish (saltsN tape hx) 18 Round155.fixedPublic c))

/-- The history after the reply of a call, the reply entering the reply list. -/
def histReply (rh : Reply × History) : History :=
  ⟨rh.2.table, rh.2.log, rh.2.replies ++ [rh.1]⟩

/-- The rest of the experiment from the campaign `C`, with the verifier. -/
def runC (tape : Nat → State) (D : LiteralByteProtocol.Decoder) : {n : Nat} → CampN n → Nat →
    List Public → List Public → Nat → History → Program Bytes State (Outcome × Bool)
  | _, .submit P, j, xs, hs, q, h =>
      bind (witnessFreeGame (sampleN tape) (simr tape) Round155.tape Round155.tape
        (Round188.advOf P) j xs hs q h) (Vt D)
  | _, .ask a f, j, xs, hs, q, h => .ask a (fun v => runC tape D (f v) j xs hs (q+1)
      ⟨put h.table a v, h.log ++ [(a, v)], h.replies⟩)
  | _, .call f, j, xs, hs, q, h =>
      bind (track (sampleN tape j 0) h) (fun xh =>
        bind (track (simr tape 0 Round155.fixedPublic xh.2) xh.2) (fun rh =>
          runC tape D (f rh.1) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
            (histReply rh)))

def runS (tape : Nat → State) (D : LiteralByteProtocol.Decoder) : St → Program Bytes State (Outcome × Bool)
  | .fresh C j xs hs q h => runC tape D C j xs hs q h
  | .ready f j xs hs q hx => runC tape D (.call f) j xs hs q hx
  | .after f j xs hs q hx tr =>
      bind (track (bind (postN tape hx tr) (fun r => .done r.reply)) (histAdd hx tr.1)) (fun rh =>
        runC tape D (f rh.1) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply rh))

/-- The program of a stage before its tree. -/
def midS (tape : Nat → State) : St → Program Bytes State St
  | .fresh C j xs hs q h => adv0 tape C j xs hs q h
  | .ready f j xs hs q hx => .done (.ready f j xs hs q hx)
  | .after f j xs hs q hx tr =>
      bind (track (bind (postN tape hx tr) (fun r => .done r.reply)) (histAdd hx tr.1)) (fun rh =>
        adv0 tape (f rh.1) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply rh))

/-- Leaf addresses of the tree of the call whose sampler has run. -/
def addrS (tape : Nat → State) : St → Nat → Bytes
  | .ready _ _ _ _ _ hx => Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length)
  | _ => fun _ => []

def updS : St → List (Bytes × State) × State → St
  | .ready f j xs hs q hx, l => .after f j xs hs q hx l
  | z, _ => z

/-- The honest tree of every call. -/
def TT : Round176.HashTree := Round176.HashTree.perfect 18 0

/-- A stage after its program: the tree (view captured), then the rest of the run. -/
def stage (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (z : St) :
    Program Bytes State (Outcome × Bool) :=
  bind (Round87.capture (Round176.HashTree.program (addrS tape z) TT)) (fun tr =>
    runS tape D (updS z tr))

/-! ### The published code is the tree followed by the rest -/

theorem callCodeN_split (tape : Nat → State) (seed : Fin 1) (hx : History) :
    callCodeN tape seed Round155.fixedPublic hx =
      bind (Round87.capture (Round176.HashTree.program
        (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length)) TT))
        (postN tape hx) := by
  unfold TT
  rw [Round176.HashTree.perfect_program]
  simp only [callCodeN, Round163Core.publishedCode, Round163Core.publishedCodeAt,
    Round163Core.codeAt, Round163Core.jointCode, if_pos Round155.fixed_public_source,
    Round163Core.jointProgram, bind_assoc']
  rfl

/-- One honest call from the history after its sampler. -/
theorem call_split (tape : Nat → State) (D : LiteralByteProtocol.Decoder) {n : Nat}
    (f : Reply → CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (hx : History) :
    Eqv (bind (track (simr tape 0 Round155.fixedPublic hx) hx) (fun rh =>
        runC tape D (f rh.1) (j+1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (histReply rh)))
      (stage tape D (.ready f j xs hs q hx)) := by
  unfold simr
  rw [callCodeN_split, bind_assoc', track_bind, bind_assoc']
  refine Eqv.trans (track_capture _ _ _) ?_
  unfold stage
  apply eqv_bind (Eqv.refl _)
  intro tr
  exact Eqv.refl _

/-! ### One stage of the campaign, for every campaign -/

theorem dec_fresh (tape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    ∀ {m : Nat} (C : CampN m) (_ : m ≠ 0) (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      Eqv (runC tape D C j xs hs q h) (bind (adv0 tape C j xs hs q h) (stage tape D))
  | _, .submit P, hm, j, xs, hs, q, h => absurd rfl hm
  | _, .ask a f, hm, j, xs, hs, q, h => by
      simp only [runC, adv0, AspisV8R19.OracleProgramOps.bind]
      exact eqv_ask a (fun v => dec_fresh tape D (f v) hm j xs hs (q+1) _)
  | _, .call f, _, j, xs, hs, q, h => by
      have e : bind (adv0 tape (.call f) j xs hs q h) (stage tape D) =
          bind (track (sampleN tape j 0) h) (fun xh => stage tape D (.ready f j xs hs q xh.2)) := by
        rw [adv0, bind_assoc']
        simp only [bind_done']
      rw [e]
      simp only [runC]
      apply eqv_bind (Eqv.refl _)
      intro xh
      exact call_split tape D f j xs hs q xh.2

theorem dec (tape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    ∀ (y : St) (n : Nat), y.stages = n + 1 → y.isStart →
      Eqv (runS tape D y) (bind (midS tape y) (stage tape D))
  | @St.fresh n' C j xs hs q h, n, hy, _ => by
      have hy' : n' = n + 1 := hy
      exact dec_fresh tape D C (by omega) j xs hs q h
  | .ready .., _, _, hs => hs.elim
  | @St.after n' f j xs hs q hx tr, n, hy, _ => by
      have hy' : n' = n + 1 := hy
      simp only [runS, midS, bind_assoc']
      apply eqv_bind (Eqv.refl _)
      intro rh
      exact dec_fresh tape D (f rh.1) (by omega) _ _ _ _ _

def St.isReady : St → Prop
  | .ready .. => True
  | _ => False

def IsReadyAt (k : Nat) (z : St) : Prop := z.isReady ∧ z.stages = k

theorem eval_bind_done_snd {X Y : Type} (K : Bytes → State) (p : Program Bytes State X) (g : X → Y) :
    (eval K (bind p (fun x => Program.done (g x)))).2 = g (eval K p).2 := by
  rw [eval_bind]
  rfl

theorem adv0_ready (tape : Nat → State) :
    ∀ {m : Nat} (C : CampN m) (_ : m ≠ 0) (j : Nat) (xs hs : List Public) (q : Nat)
      (h : History) (K : Bytes → State),
      (eval K (adv0 tape C j xs hs q h)).2.isReady ∧
        (eval K (adv0 tape C j xs hs q h)).2.stages = m - 1
  | _, .submit P, hm, j, xs, hs, q, h, K => absurd rfl hm
  | _, .ask a f, hm, j, xs, hs, q, h, K => by
      simp only [adv0, eval]
      exact adv0_ready tape (f (K a)) hm j xs hs (q+1) _ K
  | _, .call f, _, j, xs, hs, q, h, K => by
      show (eval K (bind (track (sampleN tape j 0) h)
        (fun xh => Program.done (St.ready f j xs hs q xh.2)))).2.isReady ∧
        (eval K (bind (track (sampleN tape j 0) h)
        (fun xh => Program.done (St.ready f j xs hs q xh.2)))).2.stages = _
      rw [eval_bind_done_snd]
      exact ⟨trivial, rfl⟩

theorem adv0_readyAt (tape : Nat → State) {m : Nat} (C : CampN m) (hm : m ≠ 0) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (K : Bytes → State) :
    IsReadyAt (m - 1) (eval K (adv0 tape C j xs hs q h)).2 :=
  adv0_ready tape C hm j xs hs q h K

theorem midS_ready (tape : Nat → State) :
    ∀ (y : St) (k : Nat), y.stages = k + 1 → y.isStart →
      ∀ K : Bytes → State, IsReadyAt k (eval K (midS tape y)).2
  | @St.fresh n' C j xs hs q h, k, hy, _, K => by
      have hy' : n' = k + 1 := hy
      have e : n' - 1 = k := by omega
      rw [← e]
      exact adv0_readyAt tape C (by omega) j xs hs q h K
  | .ready .., _, _, hs, _ => hs.elim
  | @St.after n' f j xs hs q hx tr, k, hy, _, K => by
      have hy' : n' = k + 1 := hy
      have e : n' - 1 = k := by omega
      rw [← e]
      simp only [midS, eval_bind]
      exact adv0_readyAt tape (f _) (by omega) _ _ _ _ _ K

/-! ### The campaign is the run -/

theorem eqv_sample_bind {Z : Type} (tape : Nat → State) (j : Nat) (h : History)
    (A B : Public × History → Program Bytes State Z)
    (hAB : ∀ hist, Eqv (A (Round155.fixedPublic, hist)) (B (Round155.fixedPublic, hist))) :
    Eqv (bind (track (sampleN tape j 0) h) A) (bind (track (sampleN tape j 0) h) B) := by
  intro K
  rw [eval_bind, eval_bind, track_eval, sampleN_eval]
  dsimp only
  rw [hAB _ K]

theorem real_runC (tape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    ∀ {n : Nat} (C : CampN n) (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      Eqv (bind (witnessFreeGame (sampleN tape) (simr tape) Round155.tape Round155.tape
        (C.toAdv j) j xs hs q h) (Vt D)) (runC tape D C j xs hs q h)
  | _, .submit P, j, xs, hs, q, h => by
      simp only [CampN.toAdv, runC]
      exact Eqv.refl _
  | _, .ask a f, j, xs, hs, q, h => by
      simp only [CampN.toAdv, witnessFreeGame, runC, AspisV8R19.OracleProgramOps.bind]
      exact eqv_ask a (fun v => real_runC tape D (f v) j xs hs (q+1) _)
  | _, .call f, j, xs, hs, q, h => by
      simp only [CampN.toAdv, witnessFreeGame, runC, bind_assoc']
      apply eqv_sample_bind
      intro hist
      apply eqv_bind (Eqv.refl _)
      intro rh
      exact real_runC tape D (f rh.1) (j+1) _ _ q _

theorem erase_genN (tape : Nat → State) {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) :
    Eqv (erase (genN tape C D)) (runS tape D (.fresh C 0 [] [] 0 Round168.Fixed.initial)) := by
  unfold genN
  rw [erase_experiment, erase_game]
  exact real_runC tape D C 0 [] [] 0 _

/-! ### The chain -/

/-- The state of the chain: the run state and the log of every earlier stage. -/
abbrev YS := St × List (Bytes × State)

def midY (tape : Nat → State) : YS → Program Bytes State St := fun y => midS tape y.1

def addrY (tape : Nat → State) : YS → St → Nat → Bytes := fun _ z => addrS tape z

def updY : YS → View Bytes State St → View Bytes State State → YS :=
  fun y m l => (updS m.2 l, y.2 ++ m.1 ++ l.1)

/-- The rest of the run from the final state of the chain, observed on the whole log. -/
def finY (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (F : View Bytes State (Outcome × Bool) → ℚ) : YS → Table Bytes State → ℚ :=
  fun y cur => lazyMean (runS tape D y.1) cur (fun s => F (y.2 ++ s.1, s.2))

theorem stage_lazy (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (z : St)
    (t : Table Bytes State) (G : View Bytes State (Outcome × Bool) → ℚ) :
    lazyMean (stage tape D z) t G =
      lazyMean (Round176.HashTree.program (addrS tape z) TT) t (fun l =>
        lazyMean (runS tape D (updS z l)) (Round167.cacheWrites l.1 t)
          (fun s => G (l.1 ++ s.1, s.2))) := by
  unfold stage
  rw [Round180.lazy_bind, lazy_capture]

theorem chain_run (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (F : View Bytes State (Outcome × Bool) → ℚ) :
    ∀ (k : Nat) (y : St) (lg : List (Bytes × State)) (cur : Table Bytes State),
      y.stages = k → y.isStart →
      lazyG TT (midY tape) (addrY tape) updY k (y, lg) cur (finY tape D F) =
        lazyMean (runS tape D y) cur (fun s => F (lg ++ s.1, s.2)) := by
  intro k
  induction k with
  | zero => intro y lg cur _ _; rfl
  | succ k ih =>
    intro y lg cur hy hs
    rw [lazy_eqv (dec tape D y k hy hs), Round180.lazy_bind]
    simp only [lazyG, midY]
    apply Round102.lazyMean_eval_congr
    intro H
    have hr := midS_ready tape y k hy hs (complete cur H)
    obtain ⟨hrd, hst⟩ := hr
    generalize (eval (complete cur H) (midS tape y)) = m at hrd hst ⊢
    obtain ⟨m1, z⟩ := m
    cases z with
    | fresh => exact hrd.elim
    | after => exact hrd.elim
    | ready f j xs hs' q hx =>
      simp only [St.stages] at hst
      subst hst
      simp only [addrY, updY]
      rw [stage_lazy]
      apply Round102.lazyMean_eval_congr
      intro H'
      dsimp only
      refine Eq.trans (ih _ _ _ ?_ ?_) ?_
      · rfl
      · trivial
      · simp only [updS, List.append_assoc]

theorem genN_chain (tape : Nat → State) {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (cur : Table Bytes State)
    (F : View Bytes State (Outcome × Bool) → ℚ) :
    lazyMean (erase (genN tape C D)) cur F =
      lazyG TT (midY tape) (addrY tape) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) cur (finY tape D F) := by
  rw [lazy_eqv (erase_genN tape C D),
    chain_run tape D F n (St.fresh C 0 [] [] 0 Round168.Fixed.initial) [] cur rfl trivial]
  simp only [List.nil_append]

#print axioms genN_chain
#print axioms chain_run
#print axioms stage_lazy
#print axioms erase_genN
#print axioms real_runC
#print axioms dec
#print axioms midS_ready
#print axioms track_capture
#print axioms lazy_capture
#print axioms lazy_eqv
#print axioms callCodeN_split
#print axioms call_split
end AspisRR.Round201
end
