import AspisRRRealKSBridge
import AspisRRRealNativeDead
import AspisRRRealAssemble

/-! The second bridge (RR-REAL-KSBRIDGE2-RECORD.md): from a call-free program
`CProg` to the ORIGIN-SPLIT campaign theorem (`campaign_split_live`), so that the
simulator segment's reads at decoder-dead addresses are not charged at the
per-read rate.

* The origin-marked map `advO pad P : OriginAdv`. Caller-segment and
  internal-verification (iv) reads are ASK reads; simulator-segment reads are
  HONEST-tagged. Erasing the tags gives the first bridge's `advOf pad P`
  (`eraseAdv_advO`), so the first bridge's event part (`cfail_campaign`,
  `bridge_le`) and its guard carry over unchanged.
* Counts, on every oracle: `segmentAsks ≤ caller + iv` (`asks_le`), all reads
  `≤ caller + sim + iv` (`reads2_le`, the first bridge's `reads_le`), honest reads
  at addresses that are not `DeadAddr NodeDec` `≤ simLive` (`live_le`), where
  `simLive` counts simulator-segment reads at non-dead addresses.
* The bound `ksbridge2_count`: `Ksplit (caller+iv) N (caller+sim+iv) k`, i.e.
  `(asks + N)·capMax + k·verifierCharge40 + collision(all reads) + k/2^126`.
* The premise variant `AvgCallFreeExtractionBoundSplitOn` (simulator count and
  live count kept separate), its instance `avgSplit_instance`, its relation to the
  first bridge's premise (`split_of_avg`, `avg_of_split`), and the composition
  with the generic chain (`verifierPatchFreeFailure_le_avg_split`,
  `hK_split`, `vpfC_avg_le_split`).

No existing file is edited. Not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealKSBridge2
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.OracleResampling (mean mean_congr)
open AspisRR.RoundKSC2 (OriginProgram OriginAdv eraseAdv eraseOrigin originEval campOrigins segmentAsks Segments)
open AspisRR.RealNativeDead (DeadAddr NativeShape native_dead liveHonest segLive)
attribute [local instance] Classical.propDecidable

/-! ## 1. The origin-marked map -/
section Map

/-- The tag of an own read: `true` = ASK, `false` = HONEST. Caller and iv reads
are asks; simulator reads are honest. -/
def tagOf : CASeg → Bool
  | .caller => true
  | .sim => false
  | .iv => true

/-- One origin-tagged read node. -/
def nodeO {O : Type} (b : Bool) (q : Bytes) (k : State → OriginProgram O) : OriginProgram O :=
  match b with
  | true => .ask q k
  | false => .honest q k

/-- The origin-tagged live segment (the analogue of `liveSeg`). -/
def segO (pad : Input) : CProg Input Bytes State → OriginProgram Input
  | .stop => .done pad
  | .ask g q next => nodeO (tagOf g) q (fun a => segO pad (next a))
  | .submit pub _ => .done pub

/-- THE ORIGIN-MARKED MAP. -/
def advO (pad : Input) (P : CProg Input Bytes State) : OriginAdv :=
  fun L h => segO pad (replay (lookupLog L) P (h.map Prod.snd))

theorem erase_nodeO {O : Type} (b : Bool) (q : Bytes) (k : State → OriginProgram O) :
    eraseOrigin (nodeO b q k) = .ask q (fun v => eraseOrigin (k v)) := by
  cases b <;> rfl

theorem originEval_nodeO {O : Type} (H : Bytes → State) (b : Bool) (q : Bytes) (k : State → OriginProgram O) :
    originEval H (nodeO b q k) = ((b, (q, H q)) :: (originEval H (k (H q))).1, (originEval H (k (H q))).2) := by
  cases b <;> rfl

theorem erase_segO (pad : Input) (P : CProg Input Bytes State) : eraseOrigin (segO pad P) = liveSeg pad P := by
  induction P with
  | stop => rfl
  | ask g q next ih =>
    show eraseOrigin (nodeO (tagOf g) q (fun a => segO pad (next a))) = liveSeg pad (.ask g q next)
    rw [erase_nodeO]
    show _ = AspisV8R19.MemoizedProgramLaw.Program.ask q (fun a => liveSeg pad (next a))
    congr 1
    funext a
    exact ih a
  | submit pub next => rfl

/-- Erasing the tags gives the first bridge's adversary. -/
theorem eraseAdv_advO (pad : Input) (P : CProg Input Bytes State) : eraseAdv (advO pad P) = advOf pad P := by
  funext L h
  exact erase_segO pad _

/-- The guard is the same: the lane campaign of the erased adversary is the
first bridge's campaign. -/
theorem guard_same (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) (pad : Input)
    (P : CProg Input Bytes State) (k : Nat) :
    RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (eraseAdv (advO pad P)) k [] []) ↔
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []) := by
  rw [eraseAdv_advO]

/-- The event part carries over unchanged (first bridge, `cfail_campaign`). -/
theorem cfail_campaign2 (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State)
    (k : Nat) (c : Coins) (hk : subCount (P.run (verifyI D) H) ≤ k)
    (hC : CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H)) :
    ∃ r ∈ (eval H (AspisRR.RoundKS2.camp D dsep (eraseAdv (advO pad P)) k [] [])).2,
      AspisRR.RoundKSC2.nodeFails D r c := by
  rw [eraseAdv_advO]
  exact cfail_campaign D pad P H k c hk hC

def tg (x : CASeg × Bytes × State) : AspisRR.RoundKSC1.Tagged := (tagOf x.1, rpair x)

theorem tg_snd (W : List (CASeg × Bytes × State)) : (W.map tg).map Prod.snd = W.map rpair := by
  rw [List.map_map]; rfl

theorem originEval_segO (pad : Input) (H : Bytes → State) (P : CProg Input Bytes State) :
    originEval H (segO pad P) = ((segWalk H P).1.map tg, outOf pad (segWalk H P).2) := by
  induction P with
  | stop => rfl
  | ask g q next ih =>
    show originEval H (nodeO (tagOf g) q (fun a => segO pad (next a))) = _
    simp only [originEval_nodeO, ih, segWalk, List.map_cons, tg, rpair]
  | submit pub next => rfl

end Map

/-! ## 2. Weighted counts along the campaign and along the program run -/
section Counts

/-- A weight on tagged reads, summed. -/
def tagW (w : Bool → Bytes → Nat) : List AspisRR.RoundKSC1.Tagged → Nat
  | [] => 0
  | x :: xs => w x.1 x.2.1 + tagW w xs

def segW (w : Bool → Bytes → Nat) : Segments → Nat
  | [] => 0
  | x :: rest => tagW w x.1 + segW w rest

/-- The same weight on a program-run entry, by segment mark (real-verifier reads weigh 0). -/
def cw (w : Bool → Bytes → Nat) : CSeg → Bytes → Nat
  | .caller, q => w true q
  | .sim, q => w false q
  | .iv, q => w true q
  | .verifier, _ => 0

def runW (w : Bool → Bytes → Nat) : List (CEntry Input Bytes State) → Nat
  | [] => 0
  | .read g q _ :: R => cw w g q + runW w R
  | .submitted _ _ :: R => runW w R

theorem runW_append (w : Bool → Bytes → Nat) (R1 R2 : List (CEntry Input Bytes State)) :
    runW w (R1 ++ R2) = runW w R1 + runW w R2 := by
  induction R1 with
  | nil => simp [runW]
  | cons x R1 ih =>
    cases x with
    | read g q a => simp only [List.cons_append, runW, ih]; omega
    | submitted pub v => simp only [List.cons_append, runW, ih]

theorem runW_ver (w : Bool → Bytes → Nat) (V : List (Bytes × State)) :
    runW w (V.map (fun z => (CEntry.read .verifier z.1 z.2 : CEntry Input Bytes State))) = 0 := by
  induction V with
  | nil => rfl
  | cons z V ih => simp only [List.map_cons, runW, cw, ih]

theorem runW_sub (w : Bool → Bytes → Nat) (pub : Input) (v : Bool) (R : List (CEntry Input Bytes State)) :
    runW w (.submitted pub v :: R) = runW w R := rfl

theorem runW_walk (w : Bool → Bytes → Nat) (W : List (CASeg × Bytes × State)) :
    runW w (W.map rentry) = tagW w (W.map tg) := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rcases x with ⟨g, q, a⟩
    cases g <;> simp only [List.map_cons, runW, tagW, rentry, tg, CASeg.toSeg, cw, tagOf, rpair, ih]

theorem campO_succ (D : Decoder) (A : OriginAdv) (H : Bytes → State) (n : Nat)
    (L : List (Bytes × State)) (h : List (Input × Bool)) :
    (eval H (campOrigins D A (n+1) L h)).2.2 =
      ((originEval H (A L h)).1,
        (eval H (AspisR33.HitMass.verifier D dsep (originEval H (A L h)).2)).1) ::
      (eval H (campOrigins D A n
        (L ++ ((originEval H (A L h)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D dsep (originEval H (A L h)).2)).1))
        (h ++ [((originEval H (A L h)).2,
          (eval H (AspisR33.HitMass.verifier D dsep (originEval H (A L h)).2)).2)]))).2.2 := by
  simp only [campOrigins, AspisV8R19.OracleProgramOps.eval_bind, AspisRR.RoundKSC2.recordOrigin_eval,
    AspisR1.OracleProgramRecording.eval_record, eval, List.append_nil] <;> rfl

/-- The segment induction (same invariant as the first bridge's `bridge_step`):
the weighted count of the tagged lane segments is at most the weighted count of
the program's own reads. -/
theorem seg_step (D : Decoder) (pad : Input) (P0 : CProg Input Bytes State) (H : Bytes → State)
    (w : Bool → Bytes → Nat) :
    ∀ (n : Nat) (Pc : CProg Input Bytes State) (L : List (Bytes × State)) (h : List (Input × Bool)),
    (∀ look : Bytes → State, (∀ z ∈ L, look z.1 = z.2) → replay look P0 (h.map Prod.snd) = Pc) →
    (∀ z ∈ L, z.2 = H z.1) →
    segW w (eval H (campOrigins D (advO pad P0) n L h)).2.2 ≤ runW w (Pc.run (verifyI D) H) := by
  intro n
  induction n with
  | zero => intro Pc L h _ _; exact Nat.zero_le _
  | succ n ih =>
    intro Pc L h hgood hgraph
    have hA : advO pad P0 L h = segO pad Pc := by
      show segO pad (replay (lookupLog L) P0 (h.map Prod.snd)) = segO pad Pc
      rw [hgood (lookupLog L) (fun z hz => lookupLog_graph H L hgraph z hz)]
    have hseg := originEval_segO pad H Pc
    have hrun := run_walk (verifyI D) H Pc
    have hres := fun look v => resume_walk H look v Pc
    have hwg := walk_graph H Pc
    rw [campO_succ, hA, hseg]
    generalize segWalk H Pc = wk at hseg hrun hres hwg ⊢
    rcases wk with ⟨W, _ | ⟨pub, next⟩⟩
    · simp only [outOf, tailOf, List.append_nil] at hrun ⊢
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pad)
      generalize eval H (AspisR33.HitMass.verifier D dsep pad) = V at hgraphV ⊢
      rw [tg_snd]
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pad, V.2)]).map Prod.snd) = CProg.stop := by
        intro look hl
        rw [List.map_append, List.map_singleton, resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      have ihR := ih CProg.stop (L ++ (W.map rpair ++ V.1)) (h ++ [(pad, V.2)]) hgood' hgraph'
      have hstop : runW w (CProg.run (verifyI D) H CProg.stop) = 0 := rfl
      rw [hstop] at ihR
      simp only [segW]
      rw [hrun, runW_walk]
      omega
    · simp only [outOf, tailOf] at hrun ⊢
      rw [run_submit] at hrun
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pub)
      generalize eval H (AspisR33.HitMass.verifier D dsep pub) = V at hrun hgraphV ⊢
      rw [tg_snd]
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pub, V.2)]).map Prod.snd) = next V.2 := by
        intro look hl
        rw [List.map_append, List.map_singleton, resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      have ihR := ih (next V.2) (L ++ (W.map rpair ++ V.1)) (h ++ [(pub, V.2)]) hgood' hgraph'
      simp only [segW]
      rw [hrun, runW_append, runW_walk, runW_append, runW_ver, runW_sub]
      omega

theorem segW_root (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat)
    (w : Bool → Bytes → Nat) :
    segW w (eval H (campOrigins D (advO pad P) k [] [])).2.2 ≤ runW w (P.run (verifyI D) H) :=
  seg_step D pad P H w k P [] [] (fun look _ => resume_nil look P) (fun z hz => by simp at hz)

/-! ### The ask weight -/

def wAsk : Bool → Bytes → Nat := fun b _ => if b = true then 1 else 0

theorem tagW_ask (xs : List AspisRR.RoundKSC1.Tagged) : tagW wAsk xs = AspisRR.RoundKSC1.askCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b, a, v⟩
    cases b <;> simp [tagW, AspisRR.RoundKSC1.askCount, wAsk, ih]

theorem segW_ask (s : Segments) : segW wAsk s = segmentAsks s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rcases x with ⟨xs, vtr⟩
    simp only [segW, segmentAsks, tagW_ask, ih]

theorem runW_ask (R : List (CEntry Input Bytes State)) :
    runW wAsk R = segCount .caller R + segCount .iv R := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    cases x with
    | read g q a => cases g <;> simp [runW, cw, wAsk, segCount, ih] <;> omega
    | submitted pub v => simp only [runW, segCount, ih]

/-- THE ASK COUNT: asks of the lane run ≤ caller + iv reads of the program. -/
theorem asks_le (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat) :
    segmentAsks (eval H (campOrigins D (advO pad P) k [] [])).2.2 ≤
      segCount .caller (P.run (verifyI D) H) + segCount .iv (P.run (verifyI D) H) := by
  rw [← segW_ask, ← runW_ask]
  exact segW_root D pad P H k wAsk

/-- THE READ COUNT (collision terms): all adversary reads ≤ caller + sim + iv. -/
theorem reads2_le (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat) :
    AspisRR.RoundKS4.advReads D dsep (eraseAdv (advO pad P)) H k [] [] ≤ ownReads (P.run (verifyI D) H) := by
  rw [eraseAdv_advO]
  exact reads_le D pad P H k

/-! ### The live weight -/

/-- Honest reads at addresses that are not dead for `NodeDec`. -/
def wLive : Bool → Bytes → Nat := fun b a => if b = false ∧ ¬ DeadAddr AspisRR.RoundKSW4.NodeDec a then 1 else 0

/-- THE LIVE COUNT on a program run: simulator-segment reads at addresses that are
not `DeadAddr NodeDec`. -/
def simLive : List (CEntry Input Bytes State) → Nat
  | [] => 0
  | .read g q _ :: R => (if g = .sim ∧ ¬ DeadAddr AspisRR.RoundKSW4.NodeDec q then 1 else 0) + simLive R
  | .submitted _ _ :: R => simLive R

theorem tagW_live (xs : List AspisRR.RoundKSC1.Tagged) :
    tagW wLive xs = liveHonest AspisRR.RoundKSW4.NodeDec xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b, a, v⟩
    cases b <;> by_cases hd : DeadAddr AspisRR.RoundKSW4.NodeDec a <;>
      simp [tagW, liveHonest, wLive, hd, ih]

theorem segW_live (s : Segments) : segW wLive s = segLive AspisRR.RoundKSW4.NodeDec s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rcases x with ⟨xs, vtr⟩
    simp only [segW, segLive, tagW_live, ih]

theorem runW_live (R : List (CEntry Input Bytes State)) : runW wLive R = simLive R := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    cases x with
    | read g q a =>
      cases g <;> by_cases hd : DeadAddr AspisRR.RoundKSW4.NodeDec q <;>
        simp [runW, simLive, cw, wLive, hd, ih]
    | submitted pub v => simp only [runW, simLive, ih]

/-- THE LIVE BUDGET: live honest reads of the lane run ≤ `simLive` of the program run. -/
theorem live_le (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat) :
    segLive AspisRR.RoundKSW4.NodeDec (eval H (campOrigins D (advO pad P) k [] [])).2.2 ≤
      simLive (P.run (verifyI D) H) := by
  rw [← segW_live, ← runW_live]
  exact segW_root D pad P H k wLive

theorem simLive_le_sim (R : List (CEntry Input Bytes State)) : simLive R ≤ segCount .sim R := by
  induction R with
  | nil => exact le_refl _
  | cons x R ih =>
    cases x with
    | read g q a =>
      cases g <;> by_cases hd : DeadAddr AspisRR.RoundKSW4.NodeDec q <;>
        simp [simLive, segCount, hd] <;> omega
    | submitted pub v => exact ih

/-! ### The provider-level form: sim reads off the native shapes -/

/-- Simulator-segment reads at addresses that are not `NativeShape`. -/
def simOff : List (CEntry Input Bytes State) → Nat
  | [] => 0
  | .read g q _ :: R => (if g = .sim ∧ ¬ NativeShape q then 1 else 0) + simOff R
  | .submitted _ _ :: R => simOff R

/-- Every `NativeShape` address is dead (`native_dead`), so the live count is at
most the off-shape count. -/
theorem simLive_le_simOff (R : List (CEntry Input Bytes State)) : simLive R ≤ simOff R := by
  induction R with
  | nil => exact le_refl _
  | cons x R ih =>
    cases x with
    | read g q a =>
      by_cases hn : NativeShape q
      · have hd : DeadAddr AspisRR.RoundKSW4.NodeDec q := native_dead q hn
        simp [simLive, simOff, hd, hn] <;> omega
      · by_cases hd : DeadAddr AspisRR.RoundKSW4.NodeDec q <;> cases g <;>
          simp [simLive, simOff, hd, hn] <;> omega
    | submitted pub v => exact ih

theorem simOff_append (R1 R2 : List (CEntry Input Bytes State)) : simOff (R1 ++ R2) = simOff R1 + simOff R2 := by
  induction R1 with
  | nil => simp [simOff]
  | cons x R1 ih =>
    cases x with
    | read g q a => simp only [List.cons_append, simOff, ih]; omega
    | submitted pub v => simp only [List.cons_append, simOff, ih]

/-- Per-block form: a run split into blocks (e.g. one per call), each with at most
`a` off-shape simulator reads, has at most `blocks · a`. -/
theorem simOff_flatten (a : Nat) : ∀ Bs : List (List (CEntry Input Bytes State)),
    (∀ B ∈ Bs, simOff B ≤ a) → simOff Bs.flatten ≤ Bs.length * a
  | [], _ => by simp [simOff]
  | B :: Bs, h => by
    rw [List.flatten_cons, simOff_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h B List.mem_cons_self
    have h2 := simOff_flatten a Bs (fun B' hB' => h B' (List.mem_cons_of_mem _ hB'))
    omega

/-- THE LIVE-COUNT PREMISE on a program (per run). -/
def SimLiveBelow (D : Decoder) (P : CProg Input Bytes State) (N : Nat) : Prop :=
  ∀ H : Bytes → State, simLive (P.run (verifyI D) H) ≤ N

/-- The provider-level form: at most `N` simulator reads off the native shapes. -/
def SimShapeBelow (D : Decoder) (P : CProg Input Bytes State) (N : Nat) : Prop :=
  ∀ H : Bytes → State, simOff (P.run (verifyI D) H) ≤ N

theorem simLiveBelow_of_shape (D : Decoder) (P : CProg Input Bytes State) (N : Nat)
    (h : SimShapeBelow D P N) : SimLiveBelow D P N :=
  fun H => le_trans (simLive_le_simOff _) (h H)

end Counts

/-! ## 3. The bound -/
section Bound

/-- The right-hand side of `campaign_split_live`: asks `Z`, live honest reads `N`,
all reads `Qt` (collision terms), submissions `k`. -/
def Ksplit (Z N Qt k : Nat) : ℚ :=
  ((Z:ℚ) + N) * AspisPerStep.RowStarts.capMax + (k:ℚ) * AspisRowStarts40.verifierCharge40 +
    (6 * ((Qt+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      AspisR1.BinCombinedMerkleCollision.kappa (Qt+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126

theorem Ksplit_mono {Z Z' N N' Qt Qt' k k' : Nat} (hZ : Z ≤ Z') (hN : N ≤ N') (hQ : Qt ≤ Qt') (hk : k ≤ k') :
    Ksplit Z N Qt k ≤ Ksplit Z' N' Qt' k' := by
  unfold Ksplit AspisR1.BinCombinedMerkleCollision.kappa
  have hm : ((Qt+(k+1)*1111 : Nat) : ℚ) ≤ ((Qt'+(k'+1)*1111 : Nat) : ℚ) := by
    exact_mod_cast (show Qt+(k+1)*1111 ≤ Qt'+(k'+1)*1111 by omega)
  have hm0 : (0:ℚ) ≤ ((Qt+(k+1)*1111 : Nat) : ℚ) := Nat.cast_nonneg _
  have hsq : ((Qt+(k+1)*1111 : Nat) : ℚ)^2 ≤ ((Qt'+(k'+1)*1111 : Nat) : ℚ)^2 := by
    rw [sq, sq]; exact mul_le_mul hm hm hm0 (le_trans hm0 hm)
  have hcap := AspisPerStep.RowStarts.capMax_nonneg
  have hvc : (0:ℚ) ≤ AspisRowStarts40.verifierCharge40 :=
    le_trans (by positivity) AspisNumeric.verifierCharge40_ge
  have hZq : (Z:ℚ) + N ≤ Z' + N' := by
    have a : (Z:ℚ) ≤ Z' := by exact_mod_cast hZ
    have b : (N:ℚ) ≤ N' := by exact_mod_cast hN
    linarith
  have hkq : (k:ℚ) ≤ k' := by exact_mod_cast hk
  have t1 : 6 * ((Qt+(k+1)*1111 : Nat) : ℚ)^2 / (2:ℚ)^256 ≤ 6 * ((Qt'+(k'+1)*1111 : Nat) : ℚ)^2 / (2:ℚ)^256 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t2 : 6 * ((Qt+(k+1)*1111 : Nat) : ℚ)^2 / (256^32:ℚ) ≤ 6 * ((Qt'+(k'+1)*1111 : Nat) : ℚ)^2 / (256^32:ℚ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t3 : ((Z:ℚ) + N) * AspisPerStep.RowStarts.capMax ≤ ((Z':ℚ) + N') * AspisPerStep.RowStarts.capMax :=
    mul_le_mul_of_nonneg_right hZq hcap
  have t4 : (k:ℚ) * AspisRowStarts40.verifierCharge40 ≤ k' * AspisRowStarts40.verifierCharge40 :=
    mul_le_mul_of_nonneg_right hkq hvc
  have t5 : (k:ℚ)/(2:ℚ)^126 ≤ k'/(2:ℚ)^126 := div_le_div_of_nonneg_right hkq (by positivity)
  linarith

/-- The new bound is never above the first bridge's when the live count is at
most the simulator count (`simLive_le_sim`). -/
theorem Ksplit_le_Kcount (Qc S N I k : Nat) (hN : N ≤ S) :
    Ksplit (Qc + I) N (Qc + S + I) k ≤ Kcount (Qc + S + I) k := by
  unfold Ksplit Kcount
  have hcap := AspisPerStep.RowStarts.capMax_nonneg
  have h : (((Qc + I : Nat) : ℚ) + N) ≤ ((Qc + S + I : Nat) : ℚ) := by
    have : (N:ℚ) ≤ S := by exact_mod_cast hN
    push_cast; linarith
  have := mul_le_mul_of_nonneg_right h hcap
  linarith

/-- THE BRIDGE, split form. Same guard as the first bridge. -/
theorem ksbridge2_count (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) (pad : Input)
    (P : CProg Input Bytes State) (Qc S N I k : Nat)
    (hR : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
    (hb : ∀ H, segCount .caller (P.run (verifyI D) H) ≤ Qc ∧ segCount .sim (P.run (verifyI D) H) ≤ S ∧
      simLive (P.run (verifyI D) H) ≤ N ∧ segCount .iv (P.run (verifyI D) H) ≤ I ∧
      subCount (P.run (verifyI D) H) ≤ k) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H))) ≤
      Ksplit (Qc + I) N (Qc + S + I) k := by
  have e := eraseAdv_advO pad P
  refine (bridge_le D olaw pad P k hR (fun H => (hb H).2.2.2.2)).trans ?_
  rw [← e]
  refine AspisRR.RealNativeDead.campaign_split_live D (advO pad P) k (Qc + S + I) (Qc + I) N ?_ ?_ ?_
  · intro H
    exact le_trans (reads2_le D pad P H k) (by have h2 := hb H; unfold ownReads; omega)
  · intro H
    exact le_trans (asks_le D pad P H k) (by have h2 := hb H; omega)
  · intro H
    exact le_trans (live_le D pad P H k) (hb H).2.2.1

/-- The split premise: as `AvgCallFreeExtractionBoundOn`, with the caller count,
the simulator count, a live count `live` and the iv count kept separate. -/
def AvgCallFreeExtractionBoundSplitOn {Publication Public W' Q A Coins : Type} [Fintype Coins]
    (verify : Publication → HonestCall.Program Q A Bool) (stmt : Publication → Public)
    (Rel : Public → W' → Prop)
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : HonestCall.Law (Q → A)) (live : List (CEntry Publication Q A) → Nat)
    (Good : CProg Publication Q A → Nat → Prop) (K : Nat → Nat → Nat → Nat → Nat → ℚ) : Prop :=
  (∀ a a' b b' c c' d d' e e', a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' → e ≤ e' → K a b c d e ≤ K a' b' c' d' e') ∧
  ∀ (P : CProg Publication Q A) (Qc S N I k : Nat), Good P k →
    (∀ H, segCount .caller (P.run verify H) ≤ Qc ∧ segCount .sim (P.run verify H) ≤ S ∧
      live (P.run verify H) ≤ N ∧ segCount .iv (P.run verify H) ≤ I ∧ subCount (P.run verify H) ≤ k) →
    mean (fun c => olaw.mass (fun H => CFail stmt Rel (extract c) (P.run verify H))) ≤ K Qc S N I k

/-- The instance. -/
theorem avgSplit_instance (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) :
    AvgCallFreeExtractionBoundSplitOn (Coins := Coins) (verifyI D) AspisR1.OraclePortStoredExperimentC4.Input.statement
      RelS (extF D) olaw simLive
      (fun P k => ∃ pad : Input, RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
      (fun Qc S N I k => Ksplit (Qc + I) N (Qc + S + I) k) := by
  refine ⟨fun a a' b b' c c' d d' e e' h1 h2 h3 h4 h5 => Ksplit_mono (by omega) h3 (by omega) h5, ?_⟩
  intro P Qc S N I k ⟨pad, hR⟩ hb
  exact ksbridge2_count D olaw pad P Qc S N I k hR hb

/-- The first bridge's premise gives the split premise (the live count unused). -/
theorem split_of_avg {Publication Public W' Q A Coins : Type} [Fintype Coins]
    (verify : Publication → HonestCall.Program Q A Bool) (stmt : Publication → Public) (Rel : Public → W' → Prop)
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : HonestCall.Law (Q → A)) (live : List (CEntry Publication Q A) → Nat)
    (Good : CProg Publication Q A → Nat → Prop) (K : Nat → Nat → Nat → ℚ)
    (h : AvgCallFreeExtractionBoundOn verify stmt Rel extract olaw Good K) :
    AvgCallFreeExtractionBoundSplitOn verify stmt Rel extract olaw live Good (fun Qc S _ I k => K (Qc + S) I k) := by
  refine ⟨fun a a' b b' c c' d d' e e' h1 h2 _ h4 h5 => h.1 _ _ _ _ _ _ (by omega) h4 h5, ?_⟩
  intro P Qc S N I k hG hb
  exact h.2 P (Qc + S) I k hG (fun H => ⟨by have := hb H; omega, (hb H).2.2.2.1, (hb H).2.2.2.2⟩)

/-- The split premise gives the first bridge's premise when the live count is at
most the simulator count (`simLive_le_sim`): caller, sim and live are each at most
`Qn`. So the old premise is the special case `K' Qn I k = K Qn Qn Qn I k`. -/
theorem avg_of_split {Publication Public W' Q A Coins : Type} [Fintype Coins]
    (verify : Publication → HonestCall.Program Q A Bool) (stmt : Publication → Public) (Rel : Public → W' → Prop)
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : HonestCall.Law (Q → A)) (live : List (CEntry Publication Q A) → Nat)
    (hlive : ∀ R, live R ≤ segCount .sim R)
    (Good : CProg Publication Q A → Nat → Prop) (K : Nat → Nat → Nat → Nat → Nat → ℚ)
    (h : AvgCallFreeExtractionBoundSplitOn verify stmt Rel extract olaw live Good K) :
    AvgCallFreeExtractionBoundOn verify stmt Rel extract olaw Good (fun Qn I k => K Qn Qn Qn I k) := by
  refine ⟨fun a a' b b' c c' h1 h2 h3 => h.1 _ _ _ _ _ _ _ _ _ _ h1 h1 h1 h2 h3, ?_⟩
  intro P Qn I k hG hb
  refine h.2 P Qn Qn Qn I k hG (fun H => ⟨?_, ?_, ?_, (hb H).2.1, (hb H).2.2⟩)
  · have := (hb H).1; omega
  · have := (hb H).1; omega
  · have := (hb H).1; have := hlive (P.run verify H); omega

end Bound

/-! ## 4. Composition with the generic chain -/
section Compose
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}
variable [DecidableEq Q]

/-- `verifierPatchFreeFailure_le_avg` for the split premise: the live count of the
coupled program enters as its own budget `N`. -/
theorem verifierPatchFreeFailure_le_avg_split {Coins : Type} [Fintype Coins]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (olaw : HonestCall.Law (Q → A))
    (live : List (CEntry Publication Q A) → Nat)
    (Good : CProg Publication Q A → Nat → Prop) (K : Nat → Nat → Nat → Nat → Nat → ℚ)
    (hK : AvgCallFreeExtractionBoundSplitOn E.verify RP.base.publicationStatement Rel extract olaw live Good K)
    (hL : ∀ c, LookupDetermined (extract c)) (hI : OracleResample law olaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (Qh S N I k : Nat)
    (hG : ∀ d, Good (coupledOf RP E ctx C d) k)
    (hb : ∀ d, readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C d)) ≤ k)
    (hlive : ∀ d H, live ((coupledOf RP E ctx C d).run E.verify H) ≤ N) :
    mean (fun c => law.mass (fun d => VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      K Qh S N I k := by
  have inner : ∀ d : Draw Secrets Q A Seed,
      mean (fun c => olaw.mass (fun H =>
        VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H }))) ≤
      K Qh S N I k := by
    intro d
    refine le_trans (mean_mono2 (fun c => ?_)) (hK.2 (coupledOf RP E ctx C d) Qh S N I k (hG d) ?_)
    · apply mass_mono
      intro H hpf
      have h1 := vpf_cfail RP V Rel (extract c) E ctx (hL c) C { d with oracle := H } hpf
      rw [coupledOf_oracle] at h1
      exact h1
    · intro H
      obtain ⟨r1, r2, r3, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
      obtain ⟨b1, b2, b3, b4⟩ := hb { d with oracle := H }
      rw [coupledOf_oracle] at r1 r2 r3 r5
      dsimp only at r1 r2 r3 r5
      exact ⟨by omega, by omega, hlive d H, by omega, by omega⟩
  have step : ∀ c, law.mass (fun d => VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))).sum :=
    fun c => hI _
  rw [mean_congr step, mean_wsum (fun c (d : Draw Secrets Q A Seed) => olaw.mass (fun H =>
        VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H })))]
  have h1 := wsum_le (K Qh S N I k) law.weights
    (fun d => mean (fun c => olaw.mass (fun H =>
      VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H }))))
    law.nonnegative (fun z _ => inner z.1)
  rw [law.normalized, one_mul] at h1
  exact h1

end Compose

section Instance
local notation "Pub" => AspisR1.RawCutProverCompiler.Public

/-- The per-draw soundness-branch bound of the generic chain at the instance, in
split form (what `rr_delivered_avg` and `vpfC_avg_le` take as `hK`). -/
theorem hK_split {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (Qh S N I k : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RP.base.publicationStatement = AspisR1.OraclePortStoredExperimentC4.Input.statement)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RP E ctx C d) N) :
    ∀ d ∈ law.weights.map Prod.fst, cmean (fun c : Coins => olaw.mass (fun H =>
      CFail RP.base.publicationStatement RelS (extF D c) ((coupledOf RP E ctx C d).run E.verify H))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k := by
  intro d hd
  obtain ⟨pad, hR⟩ := hG d hd
  have hbP : ∀ H, segCount .caller ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ Qh ∧
      segCount .sim ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ S ∧
      simLive ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ N ∧
      segCount .iv ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ I ∧
      subCount ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ k := by
    intro H
    obtain ⟨r1, r2, r3, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
    obtain ⟨b1, b2, b3, b4⟩ := hb d hd H
    rw [coupledOf_oracle, hver] at r1 r2 r3 r5
    dsimp only at r1 r2 r3 r5
    exact ⟨by omega, by omega, hLive d hd H, by omega, by omega⟩
  rw [hstmt, hver]
  exact ksbridge2_count D olaw pad (coupledOf RP E ctx C d) Qh S N I k hR hbP

/-- The soundness branch of the generic chain (`vpfC_avg_le`) at the split bound. -/
theorem vpfC_avg_le_split {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (Qh S N I k : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RP.base.publicationStatement = AspisR1.OraclePortStoredExperimentC4.Input.statement)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RP E ctx C d) N) :
    cmean (fun c : Coins => law.mass (fun d => VPFailC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k :=
  vpfC_avg_le RP E V ctx RelS (extF D) law olaw hI C _ (hK_split RP E ctx D law olaw C Qh S N I k hver hstmt hG hb hLive)

end Instance

#print axioms erase_segO
#print axioms eraseAdv_advO
#print axioms guard_same
#print axioms cfail_campaign2
#print axioms originEval_segO
#print axioms campO_succ
#print axioms seg_step
#print axioms asks_le
#print axioms reads2_le
#print axioms live_le
#print axioms simLive_le_sim
#print axioms simLive_le_simOff
#print axioms simOff_flatten
#print axioms simLiveBelow_of_shape
#print axioms Ksplit_mono
#print axioms Ksplit_le_Kcount
#print axioms ksbridge2_count
#print axioms avgSplit_instance
#print axioms split_of_avg
#print axioms avg_of_split
#print axioms verifierPatchFreeFailure_le_avg_split
#print axioms hK_split
#print axioms vpfC_avg_le_split
end AspisRR.RealKSBridge2
end
