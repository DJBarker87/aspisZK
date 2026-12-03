import AspisRR226Passes
import AspisRR223Entry

/-! Round 228, item 1: the single-pass view of the `k`-submission run. For every campaign
`C : CampNK n k` (every interleaving of adversary reads, honest calls and submissions, every
reply function and every verdict function), every tape, oracle and decoder, the log, the origin
list, the visit list and the verdicts of `genNK tape C D` decompose into blocks:

* `adv L`: adversary reads (origin `adversary`);
* `call S CL v`: round 196's honest call block (sampler segment, simulator segment, visit);
* `sub L inp ok V`: one submission, the submitted program's reads `L` (origin `adversary`) and
  the verifier's pass `V` on its output `inp` (origin `verifier`), with verdict `ok`.

`GoodK` is round 193's `Good` for the call blocks, with the `after` field of a visit the whole
later log (later verifier passes included), and for the submission blocks the statement
`(V, ok) = eval H (verifier D dV inp)`: a verifier pass is the verifier's own reads on its input
whatever the history carried in. The verdicts returned in the outcome are those of the blocks.

Nothing here constrains what is submitted or queried. This is a model-level statement about
`genNK`; it bounds no probability and is not the origin-weighted FreshKS score. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round228
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round226
attribute [local instance] Classical.propDecidable

/-- One block of the `k`-submission experiment. -/
inductive KBlk
  | adv : List (Bytes × State) → KBlk
  | call : List (Bytes × State) → List (Bytes × State) → Invocation SRun → KBlk
  | sub : List (Bytes × State) → Input → Bool → List (Bytes × State) → KBlk

def KBlk.log : KBlk → List (Bytes × State)
  | .adv L => L
  | .call S CL _ => S ++ CL
  | .sub L _ _ V => L ++ V

def KBlk.orig : KBlk → List VisitTrace.Origin
  | .adv L => List.replicate L.length VisitTrace.Origin.adversary
  | .call S CL _ => List.replicate S.length VisitTrace.Origin.sampler ++
      List.replicate CL.length VisitTrace.Origin.simulator
  | .sub L _ _ V => List.replicate L.length VisitTrace.Origin.adversary ++
      List.replicate V.length VisitTrace.Origin.verifier

def KBlk.vis : KBlk → List (Invocation SRun)
  | .call _ _ v => [v]
  | _ => []

def KBlk.isCall : KBlk → Bool
  | .call _ _ _ => true
  | _ => false

def KBlk.isSub : KBlk → Bool
  | .sub _ _ _ _ => true
  | _ => false

/-- The submission record of a block, if it is a submission block. -/
def KBlk.subRec : KBlk → Option (Input × Bool)
  | .sub _ inp ok _ => some (inp, ok)
  | _ => none

@[simp] theorem subRec_adv (L : List (Bytes × State)) : (KBlk.adv L).subRec = none := rfl
@[simp] theorem subRec_call (S CL : List (Bytes × State)) (v : Invocation SRun) :
    (KBlk.call S CL v).subRec = none := rfl
@[simp] theorem subRec_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) : (KBlk.sub L i b V).subRec = some (i, b) := rfl
@[simp] theorem vis_adv (L : List (Bytes × State)) : (KBlk.adv L).vis = [] := rfl
@[simp] theorem vis_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) : (KBlk.sub L i b V).vis = [] := rfl
@[simp] theorem vis_call (S CL : List (Bytes × State)) (v : Invocation SRun) :
    (KBlk.call S CL v).vis = [v] := rfl
@[simp] theorem isCall_adv (L : List (Bytes × State)) : (KBlk.adv L).isCall = false := rfl
@[simp] theorem isCall_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) : (KBlk.sub L i b V).isCall = false := rfl
@[simp] theorem isCall_call (S CL : List (Bytes × State)) (v : Invocation SRun) :
    (KBlk.call S CL v).isCall = true := rfl
@[simp] theorem isSub_adv (L : List (Bytes × State)) : (KBlk.adv L).isSub = false := rfl
@[simp] theorem isSub_call (S CL : List (Bytes × State)) (v : Invocation SRun) :
    (KBlk.call S CL v).isSub = false := rfl
@[simp] theorem isSub_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) : (KBlk.sub L i b V).isSub = true := rfl

@[simp] theorem fm_adv (L : List (Bytes × State)) (bs : List KBlk) :
    (KBlk.adv L :: bs).filterMap KBlk.subRec = bs.filterMap KBlk.subRec := rfl
@[simp] theorem fm_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List KBlk) :
    (KBlk.call S CL v :: bs).filterMap KBlk.subRec = bs.filterMap KBlk.subRec := rfl
@[simp] theorem fm_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) (bs : List KBlk) :
    (KBlk.sub L i b V :: bs).filterMap KBlk.subRec = (i, b) :: bs.filterMap KBlk.subRec := rfl
@[simp] theorem fc_adv (L : List (Bytes × State)) (bs : List KBlk) :
    (KBlk.adv L :: bs).filter KBlk.isCall = bs.filter KBlk.isCall := rfl
@[simp] theorem fc_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) (bs : List KBlk) :
    (KBlk.sub L i b V :: bs).filter KBlk.isCall = bs.filter KBlk.isCall := rfl
@[simp] theorem fc_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List KBlk) :
    (KBlk.call S CL v :: bs).filter KBlk.isCall = KBlk.call S CL v :: bs.filter KBlk.isCall := rfl
@[simp] theorem fs_adv (L : List (Bytes × State)) (bs : List KBlk) :
    (KBlk.adv L :: bs).filter KBlk.isSub = bs.filter KBlk.isSub := rfl
@[simp] theorem fs_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List KBlk) :
    (KBlk.call S CL v :: bs).filter KBlk.isSub = bs.filter KBlk.isSub := rfl
@[simp] theorem fs_sub (L : List (Bytes × State)) (i : Input) (b : Bool)
    (V : List (Bytes × State)) (bs : List KBlk) :
    (KBlk.sub L i b V :: bs).filter KBlk.isSub = KBlk.sub L i b V :: bs.filter KBlk.isSub := rfl

/-- What each block of the list asserts, with call numbers `j, j+1, ...`. -/
def GoodK (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    List KBlk → Nat → Prop
  | [], _ => True
  | .adv _ :: bs, j => GoodK tape D H bs j
  | .sub _ inp ok V :: bs, j =>
      (V, ok) = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) ∧ GoodK tape D H bs j
  | .call S CL v :: bs, j =>
      S = (eval H (sampleN tape j 0)).1 ∧
      v.publicInput = Round155.fixedPublic ∧
      v.history.replies.length = j ∧
      v.call = callRecN tape H v.history j ∧
      CL = Round163Core.jointLog (saltsN tape v.history) (baseN j) 18 H Round155.fixedPublic ∧
      v.after = bs.flatMap KBlk.log ∧
      GoodK tape D H bs (j+1)

/-- The run of a submitted program as adversary reads: its own log, its output, the history
extended by its reads, the read counter advanced, origin `adversary`, no visits. -/
theorem run_subRun (H : Bytes → State) (P : Program Bytes State Input) (h : History) (q : Nat) :
    run H (subRun (Tape := SRun) P h q) =
      ((eval H P).1,
        ((eval H P).2, ⟨(eval H P).1.foldl (fun tab av => put tab av.1 av.2) h.table,
          h.log ++ (eval H P).1, h.replies⟩, q + (eval H P).1.length),
        List.replicate (eval H P).1.length VisitTrace.Origin.adversary, []) := by
  induction P generalizing h q with
  | done i => simp [subRun, run, eval]
  | ask a next ih =>
    simp only [subRun, run, eval, ih, List.foldl_cons, List.length_cons, List.replicate_succ,
      List.cons_append, List.append_assoc, List.nil_append]
    have : q + 1 + (eval H (next (H a))).1.length = q + ((eval H (next (H a))).1.length + 1) := by
      omega
    rw [this]

/-- One submission: the experiment's run is the adversary reads, the verifier's pass, then the
rest of the experiment at the history extended by both, with the verdict returned. -/
theorem gameNK_sub_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (P : Program Bytes State Input) (f : Bool → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let L := (eval H P).1
    let inp := (eval H P).2
    let h1 : History := ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩
    let v := eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)
    let h2 : History := ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1,
      h1.replies⟩
    let rest := run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
      (acc ++ [(inp, v.2)]))
    run H (gameNK sample code nc pc D (.submit P f) j xs hs q h acc) =
      (L ++ (v.1 ++ rest.1), rest.2.1,
        List.replicate L.length VisitTrace.Origin.adversary ++
          (List.replicate v.1.length VisitTrace.Origin.verifier ++ rest.2.2.1),
        rest.2.2.2) := by
  intro L inp h1 v h2 rest
  simp only [gameNK, Round97.run_seq, run_subRun, Round155.run_lift, track_eval,
    List.map_nil, List.nil_append, L, inp, h1, v, h2, rest]

/-- One honest call, with the data of the run explicit (as round 193's `game_call_data`). -/
theorem gameNK_call_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (f : Reply → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    let P := eval H (sample j (nc j))
    let hx : History := ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩
    let c := eval H (code (pc j) P.2 hx)
    let h' : History := ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
      hx.replies ++ [c.2.reply]⟩
    let rest := run H (gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2 :: xs) (P.2 :: hs) q h' acc)
    run H (gameNK sample code nc pc D (.call f) j xs hs q h acc) =
      (P.1 ++ (c.1 ++ rest.1), rest.2.1,
        List.replicate P.1.length VisitTrace.Origin.sampler ++
          (List.replicate c.1.length VisitTrace.Origin.simulator ++ rest.2.2.1),
        ⟨P.2, hx, c.2, rest.1⟩ :: rest.2.2.2) := by
  intro P hx c h' rest
  simp only [gameNK, Round97.run_seq, Round155.run_lift, track_eval, invoke, run,
    List.map_nil, List.nil_append, P, hx, c, h', rest]

/-- The same, with the data of the call named. -/
theorem gameNK_call_named {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (f : Reply → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ (P : List (Bytes × State) × Public) (hx : History)
      (c : List (Bytes × State) × JointCall SRun) (h' : History),
      P = eval H (sample j (nc j)) ∧
      hx = ⟨P.1.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ P.1, h.replies⟩ ∧
      c = eval H (code (pc j) P.2 hx) ∧
      h' = ⟨c.1.foldl (fun tab av => put tab av.1 av.2) hx.table, hx.log ++ c.1,
        hx.replies ++ [c.2.reply]⟩ ∧
      run H (gameNK sample code nc pc D (.call f) j xs hs q h acc) =
        (P.1 ++ (c.1 ++ (run H (gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2 :: xs)
            (P.2 :: hs) q h' acc)).1),
          (run H (gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2 :: xs)
            (P.2 :: hs) q h' acc)).2.1,
          List.replicate P.1.length VisitTrace.Origin.sampler ++
            (List.replicate c.1.length VisitTrace.Origin.simulator ++
              (run H (gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2 :: xs)
                (P.2 :: hs) q h' acc)).2.2.1),
          ⟨P.2, hx, c.2, (run H (gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2 :: xs)
            (P.2 :: hs) q h' acc)).1⟩ ::
            (run H (gameNK sample code nc pc D (f c.2.reply) (j+1) (P.2 :: xs)
              (P.2 :: hs) q h' acc)).2.2.2) :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, gameNK_call_data sample code nc pc D f j xs hs q h acc H⟩

/-- The same for a submission, with the data named. -/
theorem gameNK_sub_named {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (P : Program Bytes State Input) (f : Bool → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    ∃ (L : List (Bytes × State)) (inp : Input) (h1 : History)
      (v : List (Bytes × State) × Bool) (h2 : History),
      L = (eval H P).1 ∧ inp = (eval H P).2 ∧
      h1 = ⟨L.foldl (fun tab av => put tab av.1 av.2) h.table, h.log ++ L, h.replies⟩ ∧
      v = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp) ∧
      h2 = ⟨v.1.foldl (fun tab av => put tab av.1 av.2) h1.table, h1.log ++ v.1, h1.replies⟩ ∧
      run H (gameNK sample code nc pc D (.submit P f) j xs hs q h acc) =
        (L ++ (v.1 ++ (run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
            (acc ++ [(inp, v.2)]))).1),
          (run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
            (acc ++ [(inp, v.2)]))).2.1,
          List.replicate L.length VisitTrace.Origin.adversary ++
            (List.replicate v.1.length VisitTrace.Origin.verifier ++
              (run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
                (acc ++ [(inp, v.2)]))).2.2.1),
          (run H (gameNK sample code nc pc D (f v.2) j xs hs (q + L.length) h2
            (acc ++ [(inp, v.2)]))).2.2.2) :=
  ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, gameNK_sub_data sample code nc pc D P f j xs hs q h acc H⟩

theorem gameNK_ask_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (a : Bytes) (f : State → CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) (H : Bytes → State) :
    run H (gameNK sample code nc pc D (.ask a f) j xs hs q h acc) =
      ((a, H a) :: (run H (gameNK sample code nc pc D (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).1,
        (run H (gameNK sample code nc pc D (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.1,
        VisitTrace.Origin.adversary :: (run H (gameNK sample code nc pc D (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.2.1,
        (run H (gameNK sample code nc pc D (f (H a)) j xs hs (q+1)
          ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc)).2.2.2) := by
  simp only [gameNK, run]

/-- ITEM 1.  The blocks of the `k`-submission experiment. -/
theorem gameNK_blocks (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∀ {n k : Nat} (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
      (acc : List (Input × Bool)), h.replies.length = j →
      ∃ bs : List KBlk,
        (run H (gameNK (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D C
          j xs hs q h acc)).1 = bs.flatMap KBlk.log ∧
        (run H (gameNK (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D C
          j xs hs q h acc)).2.2.1 = bs.flatMap KBlk.orig ∧
        (run H (gameNK (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D C
          j xs hs q h acc)).2.2.2 = bs.flatMap KBlk.vis ∧
        (run H (gameNK (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D C
          j xs hs q h acc)).2.1.subs = acc ++ bs.filterMap KBlk.subRec ∧
        (run H (gameNK (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D C
          j xs hs q h acc)).2.1.proverCalls = j + (bs.filter KBlk.isCall).length ∧
        (bs.filter KBlk.isCall).length = n ∧ (bs.filter KBlk.isSub).length = k ∧
        GoodK tape D H bs j := by
  intro n k C
  induction C with
  | stop =>
    intro j xs hs q h acc hj
    refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gameNK, run, GoodK]
  | ask a f ih =>
    intro j xs hs q h acc hj
    obtain ⟨bs, l, o, v, s, pc, cn, sn, g⟩ := ih (H a) j xs hs (q+1)
      ⟨put h.table a (H a), h.log ++ [(a, H a)], h.replies⟩ acc hj
    refine ⟨.adv [(a, H a)] :: bs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gameNK_ask_data, l]; simp [KBlk.log]
    · rw [gameNK_ask_data, o]; simp [KBlk.orig]
    · rw [gameNK_ask_data, v]; simp [KBlk.vis]
    · rw [gameNK_ask_data]; simpa using s
    · rw [gameNK_ask_data]; simpa using pc
    · simpa using cn
    · simpa using sn
    · simpa [GoodK] using g
  | call f ih =>
    intro j xs hs q h acc hj
    obtain ⟨P, hx, c, h', hP, hhx, hc, hh', e⟩ :=
      gameNK_call_named (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D f j xs hs q
        h acc H
    have hP' : P = ((inputsN tape j).map (fun z => (z, H z)) ++ [([], H [])], Round155.fixedPublic) := by
      rw [hP]; exact sampleN_eval_any tape H j _
    have hP1 : P.1 = (eval H (sampleN tape j 0)).1 := by
      rw [hP', sampleN_eval]
    have hP2 : P.2 = Round155.fixedPublic := by rw [hP']
    have hxr : hx.replies.length = j := by rw [hhx]; exact hj
    have hh'r : h'.replies.length = j + 1 := by
      rw [hh']; simp [hhx, hj]
    obtain ⟨bs, l, o, v, s, pc, cn, sn, g⟩ := ih c.2.reply (j+1) (P.2 :: xs) (P.2 :: hs) q h' acc hh'r
    have hc' : c = (Round163Core.jointLog (saltsN tape hx) (baseN j) 18 H Round155.fixedPublic,
        callRecN tape H hx j) := by
      rw [hc, hP2, callN_eval, hxr]
    refine ⟨.call P.1 c.1 ⟨P.2, hx, c.2, (run H (gameNK (sampleN tape) (callCodeN tape)
      Round155.tape Round155.tape D (f c.2.reply) (j+1) (P.2 :: xs) (P.2 :: hs) q h' acc)).1⟩
      :: bs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e, l]; simp [KBlk.log]
    · rw [e, o]; simp [KBlk.orig]
    · rw [e, v]; simp [KBlk.vis]
    · rw [e]; simpa using s
    · rw [e]; simp only [fc_call, List.length_cons]; omega
    · simp only [fc_call, List.length_cons, cn]
    · simpa using sn
    · refine ⟨hP1, hP2, hxr, ?_, ?_, ?_, g⟩
      · rw [hc']
      · rw [hc']
      · exact l
  | submit P f ih =>
    intro j xs hs q h acc hj
    obtain ⟨L, inp, h1, vr, h2, hL, hinp, hh1, hv, hh2, e⟩ :=
      gameNK_sub_named (sampleN tape) (callCodeN tape) Round155.tape Round155.tape D P f j xs
        hs q h acc H
    have hr2 : h2.replies.length = j := by rw [hh2, hh1]; exact hj
    obtain ⟨bs, l, o, v, s, pc, cn, sn, g⟩ := ih vr.2 j xs hs (q + L.length) h2
      (acc ++ [(inp, vr.2)]) hr2
    refine ⟨.sub L inp vr.2 vr.1 :: bs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e, l]; simp [KBlk.log, List.append_assoc]
    · rw [e, o]; simp [KBlk.orig, List.append_assoc]
    · rw [e, v]; simp
    · rw [e]; simp only [fm_sub, s, List.append_assoc, List.singleton_append]
    · rw [e]; simpa using pc
    · simpa using cn
    · simp only [fs_sub, List.length_cons, sn]
    · refine ⟨?_, g⟩
      rw [hv]

/-- The view of `genNK`: the blocks of the whole run, the verdicts and the counters. -/
theorem genNK_blocks {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
      (run H (genNK tape C D)).2.1.subs = bs.filterMap KBlk.subRec ∧
      (bs.filter KBlk.isCall).length = n ∧ (bs.filter KBlk.isSub).length = k ∧
      GoodK tape D H bs 0 := by
  obtain ⟨bs, l, o, v, s, pc, cn, sn, g⟩ := gameNK_blocks tape D H C 0 [] [] 0
    Round168.Fixed.initial [] rfl
  have s' : (run H (genNK tape C D)).2.1.subs = [] ++ bs.filterMap KBlk.subRec := s
  exact ⟨bs, l, o, v, by simpa using s', cn, sn, g⟩

#print axioms run_subRun
#print axioms gameNK_sub_data
#print axioms gameNK_call_data
#print axioms gameNK_blocks
#print axioms genNK_blocks
end AspisRR.Round228
end
