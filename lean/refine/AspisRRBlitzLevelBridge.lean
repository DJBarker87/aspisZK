import AspisRRRealKSBridge2
import AspisRRBlitzLevelPass
import AspisRRBlitzLevelShape

/-! Caller reads alone are ASK; simulator and internal-verification reads are
HONEST. Exact route-mass bridge; this file does not assume a pass-budget bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevelBridge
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

/-- The tag of an own read: `true` = ASK, `false` = HONEST. Caller reads are asks; simulator and iv reads are honest. -/
def tagOf : CASeg → Bool
  | .caller => true
  | .sim => false
  | .iv => false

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
  | .iv, q => w false q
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
    runW wAsk R = segCount .caller R := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    cases x with
    | read g q a => cases g <;> simp [runW, cw, wAsk, segCount, ih] <;> omega
    | submitted pub v => simp only [runW, segCount, ih]

/-- Only caller reads count as asks. -/
theorem asks_le (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat) :
    segmentAsks (eval H (campOrigins D (advO pad P) k [] [])).2.2 ≤
      segCount .caller (P.run (verifyI D) H) := by
  rw [← segW_ask, ← runW_ask]
  exact segW_root D pad P H k wAsk

/-- THE READ COUNT (collision terms): all adversary reads ≤ caller + sim + iv. -/
theorem reads2_le (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat) :
    AspisRR.RoundKS4.advReads D dsep (eraseAdv (advO pad P)) H k [] [] ≤ ownReads (P.run (verifyI D) H) := by
  rw [eraseAdv_advO]
  exact reads_le D pad P H k


end Counts

/-- Exact route-mass soundness expression. All reads remain in collision terms. -/
def Kroute (Qc Qt k : Nat) (route : ℚ) : ℚ :=
  (Qc:ℚ) * AspisPerStep.RowStarts.capMax + (k:ℚ) * AspisRowStarts40.verifierCharge40 + route +
    (6 * ((Qt+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      AspisR1.BinCombinedMerkleCollision.kappa (Qt+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126

/-- Prospective scalar bound: one internal and one real pass per submission.
This is a definition; the coupled route-budget obligation is not assumed here. -/
def Klevel (Qc N Qt k : Nat) : ℚ :=
  ((Qc:ℚ) + N) * AspisPerStep.RowStarts.capMax + 2 * (k:ℚ) * AspisRowStarts40.verifierCharge40 +
    (6 * ((Qt+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      AspisR1.BinCombinedMerkleCollision.kappa (Qt+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126

/-- The exact bridge. No property restricting arbitrary iv marks is needed:
all honest reads retain their full route charge. -/
theorem ksbridge_route (D : Decoder) (olaw : HonestCall.Law (Bytes → State))
    (pad : Input) (P : CProg Input Bytes State) (Qc S I k : Nat)
    (hG : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
    (hb : ∀ H, segCount .caller (P.run (verifyI D) H) ≤ Qc ∧
      segCount .sim (P.run (verifyI D) H) ≤ S ∧ segCount .iv (P.run (verifyI D) H) ≤ I ∧
      subCount (P.run (verifyI D) H) ≤ k) :
    mean (fun c => olaw.mass (fun H => CFail Input.statement RelS (extF D c) (P.run (verifyI D) H))) ≤
      Kroute Qc (Qc+S+I) k (AspisRR.RoundKSC3.routeMassDec AspisRR.RoundKSW4.NodeDec D (advO pad P) k) := by
  have h1 := bridge_le D olaw pad P k hG (fun H => (hb H).2.2.2)
  rw [← eraseAdv_advO pad P] at h1
  apply h1.trans
  apply AspisRR.RoundKSC5.campaign_split_final D (advO pad P) k (Qc+S+I) Qc
  · intro H
    have h := reads2_le D pad P H k
    have b := hb H
    unfold ownReads dsep at h
    omega
  · intro H
    exact (asks_le D pad P H k).trans (hb H).1

end AspisRR.BlitzLevelBridge
#check @AspisRR.BlitzLevelBridge.eraseAdv_advO
#print axioms AspisRR.BlitzLevelBridge.eraseAdv_advO
#check @AspisRR.BlitzLevelBridge.asks_le
#print axioms AspisRR.BlitzLevelBridge.asks_le
#check @AspisRR.BlitzLevelBridge.ksbridge_route
#print axioms AspisRR.BlitzLevelBridge.ksbridge_route
end
