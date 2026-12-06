import AspisRR196_191Run

/-! Round 193, item 1: the `N`-call visited-call classification. For every
campaign `C : CampN n` (every interleaving of adversary reads and honest calls,
every reply function), every tape, oracle and decoder, the log, the origin list
and the visit list of `genN tape C D` decompose into blocks: adversary blocks
and call blocks, the `m`-th call block being the sampler segment of call `m`
followed by that call's simulator segment, with its visit recording the exact
call record of call `m` computed from the history at the call. This is a
model-level statement about `genN`; it bounds no probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- One block of the experiment: a run of adversary reads, or one honest call
(its sampler segment, its simulator segment and its visit). -/
inductive Blk
  | adv : List (Bytes × State) → Blk
  | call : List (Bytes × State) → List (Bytes × State) → Invocation SRun → Blk

def Blk.log : Blk → List (Bytes × State)
  | .adv L => L
  | .call S CL _ => S ++ CL

def Blk.orig : Blk → List VisitTrace.Origin
  | .adv L => List.replicate L.length VisitTrace.Origin.adversary
  | .call S CL _ => List.replicate S.length VisitTrace.Origin.sampler ++
      List.replicate CL.length VisitTrace.Origin.simulator

def Blk.vis : Blk → List (Invocation SRun)
  | .adv _ => []
  | .call _ _ v => [v]

def Blk.isCall : Blk → Bool
  | .adv _ => false
  | .call _ _ _ => true

/-- The call record of honest call `m` from the history `h` at the call. -/
def callRecN (tape : Nat → State) (H : Bytes → State) (h : History) (m : Nat) : JointCall SRun :=
  Round47.replay Round155.fixedPublic h
    {Round163Core.jointRun (saltsN tape h) (baseN m) 18 H Round155.fixedPublic with
      result := some (Round155.proofInput Round155.fixedPublic
        (Round163Core.indexedValue (saltsN tape h) (baseN m) H 18 0))}

/-- The history at the call: the shared table and log after the sampler. -/
def histAt (S : List (Bytes × State)) (h : History) : History :=
  ⟨S.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ S, h.replies⟩

/-- What each call block of the list asserts, with call numbers `k, k+1, ...`. -/
def Good (tape : Nat → State) (H : Bytes → State) : List Blk → Nat → Prop
  | [], _ => True
  | .adv _ :: bs, k => Good tape H bs k
  | .call S CL v :: bs, k =>
      S = (eval H (sampleN tape k 0)).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = k ∧
      v.call = callRecN tape H v.history k ∧
      CL = Round163Core.jointLog (saltsN tape v.history) (baseN k) 18 H Round155.fixedPublic ∧
      v.after = bs.flatMap Blk.log ∧
      Good tape H bs (k+1)

/-- Generic form of one honest call, with all four components of the run
explicit (abstract sampler and code, so that no concrete term is unfolded). -/
theorem game_call_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (i : Nat) (k : Reply → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    let P := eval H (sample i (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    let rest := run H (VisitTrace.game sample code nc pc (k c.2.reply) (j+1) (P.2 :: xs) (P.2 :: hs) q h')
    run H (VisitTrace.game sample code nc pc (.prove_h i k) j xs hs q h) =
      (P.1 ++ (c.1 ++ rest.1), rest.2.1,
        List.replicate P.1.length VisitTrace.Origin.sampler ++
          (List.replicate c.1.length VisitTrace.Origin.simulator ++ rest.2.2.1),
        ⟨P.2, hx, c.2, rest.1⟩ :: rest.2.2.2) := by
  intro P hx c h' rest
  simp only [VisitTrace.game, Round97.run_seq, Round155.run_lift, track_eval, invoke, run,
    List.map_nil, List.nil_append, P, hx, c, h', rest]

/-- The same, with the data of the call named. -/
theorem game_call_named {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (i : Nat) (k : Reply → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    ∃ (P : List (Bytes × State) × Public) (hx : History)
      (c : List (Bytes × State) × JointCall SRun) (h' : History),
      P = eval H (sample i (nc j)) ∧
      hx = ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩ ∧
      c = eval H (code (pc j) P.2 hx) ∧
      h' = ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
        hx.replies ++ [c.2.reply]⟩ ∧
      run H (VisitTrace.game sample code nc pc (.prove_h i k) j xs hs q h) =
        (P.1 ++ (c.1 ++ (run H (VisitTrace.game sample code nc pc (k c.2.reply) (j+1)
            (P.2 :: xs) (P.2 :: hs) q h')).1),
          (run H (VisitTrace.game sample code nc pc (k c.2.reply) (j+1)
            (P.2 :: xs) (P.2 :: hs) q h')).2.1,
          List.replicate P.1.length VisitTrace.Origin.sampler ++
            (List.replicate c.1.length VisitTrace.Origin.simulator ++
              (run H (VisitTrace.game sample code nc pc (k c.2.reply) (j+1)
                (P.2 :: xs) (P.2 :: hs) q h')).2.2.1),
          ⟨P.2, hx, c.2, (run H (VisitTrace.game sample code nc pc (k c.2.reply) (j+1)
            (P.2 :: xs) (P.2 :: hs) q h')).1⟩ ::
            (run H (VisitTrace.game sample code nc pc (k c.2.reply) (j+1)
              (P.2 :: xs) (P.2 :: hs) q h')).2.2.2) :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl,
    game_call_data sample code nc pc i k j xs hs q h H⟩

theorem game_hash_named {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (a : Bytes) (k : State → Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (H : Bytes → State) :
    run H (VisitTrace.game sample code nc pc (.hash a k) j xs hs q h) =
      ((a, H a) :: (run H (VisitTrace.game sample code nc pc (k (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩)).1,
        (run H (VisitTrace.game sample code nc pc (k (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩)).2.1,
        VisitTrace.Origin.adversary :: (run H (VisitTrace.game sample code nc pc (k (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩)).2.2.1,
        (run H (VisitTrace.game sample code nc pc (k (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩)).2.2.2) := by
  simp only [VisitTrace.game, run]

theorem sampleN_eval_any (tape : Nat → State) (H : Bytes → State) (a : Nat) (s : Fin 1) :
    eval H (sampleN tape a s) =
      ((inputsN tape a).map (fun z => (z,H z)) ++ [([],H [])], Round155.fixedPublic) := by
  rw [Subsingleton.elim s 0]
  exact sampleN_eval tape H a

theorem callN_eval (tape : Nat → State) (H : Bytes → State) (seed : Fin 1) (hx : History) :
    eval H (callCodeN tape seed Round155.fixedPublic hx) =
      (Round163Core.jointLog (saltsN tape hx) (baseN hx.replies.length) 18 H Round155.fixedPublic,
        callRecN tape H hx hx.replies.length) :=
  Round163Core.source_eval (saltsN tape hx) (baseN hx.replies.length) 18 seed H
    Round155.fixedPublic Round155.fixed_public_source hx

theorem game_blocks (tape : Nat → State) (H : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      h.replies.length = k →
      ∃ bs : List Blk,
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv k) j xs hs q h)).1 = bs.flatMap Blk.log ∧
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv k) j xs hs q h)).2.2.1 = bs.flatMap Blk.orig ∧
        (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
          (C.toAdv k) j xs hs q h)).2.2.2 = bs.flatMap Blk.vis ∧
        (bs.filter Blk.isCall).length = n ∧ Good tape H bs k := by
  intro n C
  induction C with
  | submit P =>
    intro k j xs hs q h hk
    refine ⟨[.adv (eval H P).1], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Blk.log]
    · simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Blk.orig]
    · simp only [CampN.toAdv, Round188.game_advOf, Round188.run_advPart, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Blk.vis]
    · simp [Blk.isCall]
    · simp [Good]
  | ask a f ih =>
    intro k j xs hs q h hk
    obtain ⟨bs, l, o, v, c, g⟩ := ih (H a) k j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a,H a)], h.replies⟩ hk
    refine ⟨.adv [(a,H a)] :: bs, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CampN.toAdv]
      rw [game_hash_named, l]
      simp [Blk.log]
    · simp only [CampN.toAdv]
      rw [game_hash_named, o]
      simp [Blk.orig]
    · simp only [CampN.toAdv]
      rw [game_hash_named, v]
      simp [Blk.vis]
    · simpa [Blk.isCall] using c
    · simpa [Good] using g
  | call f ih =>
    intro k j xs hs q h hk
    simp only [CampN.toAdv]
    obtain ⟨P, hx, c, h', hP, hhx, hc, hh', e⟩ :=
      game_call_named (sampleN tape) (callCodeN tape) Round155.tape Round155.tape k
        (fun r => (f r).toAdv (k+1)) j xs hs q h H
    have hP' : P = ((inputsN tape k).map (fun z => (z,H z)) ++ [([],H [])], Round155.fixedPublic) := by
      rw [hP]; exact sampleN_eval_any tape H k _
    have hP1 : P.1 = (eval H (sampleN tape k 0)).1 := by
      rw [hP', sampleN_eval]
    have hP2 : P.2 = Round155.fixedPublic := by rw [hP']
    have hxr : hx.replies.length = k := by rw [hhx]; exact hk
    have hh'r : h'.replies.length = k + 1 := by
      rw [hh']; simp [hhx, hk]
    obtain ⟨bs, l, o, v, cnt, g⟩ := ih c.2.reply (k+1) (j+1) (P.2 :: xs) (P.2 :: hs) q h' hh'r
    have hc' : c = (Round163Core.jointLog (saltsN tape hx) (baseN k) 18 H Round155.fixedPublic,
        callRecN tape H hx k) := by
      rw [hc, hP2, callN_eval, hxr]
    refine ⟨.call P.1 c.1 ⟨P.2, hx, c.2, (run H (VisitTrace.game (sampleN tape) (callCodeN tape)
      Round155.tape Round155.tape ((f c.2.reply).toAdv (k+1)) (j+1) (P.2 :: xs) (P.2 :: hs) q h')).1⟩
      :: bs, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e, l]; simp [Blk.log]
    · rw [e, o]; simp [Blk.orig]
    · rw [e, v]; simp [Blk.vis]
    · simp only [List.filter_cons, Blk.isCall, ite_true, List.length_cons, cnt]
    · refine ⟨hP1, hP2, hxr, ?_, ?_, ?_, g⟩
      · rw [hc']
      · rw [hc']
      · exact l

#print axioms game_call_data
#print axioms game_call_named
#print axioms game_hash_named
#print axioms sampleN_eval_any
#print axioms callN_eval
#print axioms game_blocks
end AspisRR.Round196
end
