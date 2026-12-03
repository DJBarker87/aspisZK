import AspisRRBlitzBoundaryMap
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzBoundary
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC caseR_union kernelC_nonneg)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State bytes bytes_length)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean mean_congr)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.BinCombinedMerkleCollision (Coll kappa)

open AspisRR.RealReuseKS
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)

def TranscriptInclusion {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extPub toIn D c) cls .transcript (simJournal RPL E ctx C { d with oracle := H }) →
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))


def RootInclusion {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extPub toIn D c) cls .root (simJournal RPL E ctx C { d with oracle := H }) →
      (∃ j, EventAt (sel d) iv Q [] j (eval H (prog d))) ∨ Coll iv Q (eval H (prog d)) ∨
        TargetHit (tgt d) (eval H (prog d))


def HeadInclusion {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (Q : Nat) (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
    ShownKindFailureC RPL V RelS (extPub toIn D c) cls .head (simJournal RPL E ctx C { d with oracle := H }) →
      Coll iv Q (eval H (prog d)) ∨ TargetHit (tgt d) (eval H (prog d))


variable (olaw : HonestCall.Law (Bytes → State))

theorem transcript_le {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hTgt : TargetHitBound law prog tgt beta)
    (hincl : TranscriptInclusion RPL E V ctx D toIn law C cls prog iv N tgt) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extPub toIn D c) cls .transcript (simJournal RPL E ctx C d))) ≤ 0 + kappa N + beta :=
  cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ v => Coll iv N v) (fun d v => TargetHit (tgt d) v)
    0 (kappa N) beta (fun c d hd H h => Or.inr (hincl d hd H c h))
    (fun d _ => lazy_false (prog d)) (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt

theorem head_le {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hTgt : TargetHitBound law prog tgt beta)
    (hincl : HeadInclusion RPL E V ctx D toIn law C cls prog iv N tgt) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extPub toIn D c) cls .head (simJournal RPL E ctx C d))) ≤ 0 + kappa N + beta :=
  cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ v => Coll iv N v) (fun d v => TargetHit (tgt d) v)
    0 (kappa N) beta (fun c d hd H h => Or.inr (hincl d hd H c h))
    (fun d _ => lazy_false (prog d)) (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt

theorem root_le {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law prog tgt beta)
    (hincl : RootInclusion RPL E V ctx D toIn law C cls prog sel iv N tgt) :
    cmean (fun c : Coins => law.mass (fun d =>
      ShownKindFailureC RPL V RelS (extPub toIn D c) cls .root (simJournal RPL E ctx C d))) ≤
        (N:ℚ) * kernelC 264 + kappa N + beta :=
  cmean_le_lazy3 law olaw hI prog hG _ (fun d v => ∃ j, EventAt (sel d) iv N [] j v) (fun _ v => Coll iv N v)
    (fun d v => TargetHit (tgt d) v) _ (kappa N) beta (fun c d hd H h => hincl d hd H c h)
    (fun d hd => caseR_lazy (sel d) iv N (hvalid d) (prog d) (hcount d hd))
    (fun d hd => coll_lazy iv N (prog d) (hcount d hd)) hTgt


theorem B2_reuse {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hP : ProviderClassified cls RPL)
    (hI : OracleResample law olaw) (hG : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law prog tgt beta)
    (hTr : TranscriptInclusion RPL E V ctx D toIn law C cls prog iv N tgt)
    (hHd : HeadInclusion RPL E V ctx D toIn law C cls prog iv N tgt)
    (hRt : RootInclusion RPL E V ctx D toIn law C cls prog sel iv N tgt) :
    mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤
        (N:ℚ) * kernelC 264 + 3 * kappa N + 3 * beta := by
  have ht := transcript_le RPL E V ctx D toIn law C cls olaw prog iv N tgt beta hI hG hcount hTgt hTr
  have hh := head_le RPL E V ctx D toIn law C cls olaw prog iv N tgt beta hI hG hcount hTgt hHd
  have hr := root_le RPL E V ctx D toIn law C cls olaw prog sel iv N tgt beta hI hG hcount hvalid hTgt hRt
  have h := B2_of_branches RPL E V ctx RelS cls hP (extPub toIn D) law C _ _ _ ht hh hr
  rw [← cmean_eq_mean]
  linarith

open AspisRR.BlitzGlue
theorem targetHitBound_of_patchCap
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) {O : Type}
    (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O) (Nr P n : Nat)
    (starts : Draw Secrets Bytes State Seed → Fin n → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (hP : ProviderPatchCap RP P)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr) :
    TargetHitBound law prog (patchTargets RP n starts extra)
      ((Nr : ℚ) * ((extra.length + n * P : Nat) : ℚ) / Fintype.card State) :=
  targetHitBound_of law prog (patchTargets RP n starts extra) Nr (extra.length + n * P) hcount
    (fun d => patchTargets_length RP P n hP starts extra d)
theorem hidden_bound
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps delta : ℚ) (Qh S I k n : Nat) (heps : 0 ≤ eps) (hd : 0 ≤ delta)
    (hC : CoinResample law slaw) (hPF : Hidden.PatchFresh RP slaw eps delta)
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    (∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta)) ∧
      mean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta) := by
  have hT : ∀ d ∈ law.weights.map Prod.fst, nReads (entries (simJournal RP E ctx C d)) ≤ Qh + S + I ∧
      requestCount (entries (simJournal RP E ctx C d)) ≤ n := by
    intro d hd
    obtain ⟨b1, b2, b3, _⟩ := hb d hd d.oracle
    have c1 : readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh := b1
    have c2 : readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S := b2
    have c3 : readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I := b3
    refine ⟨?_, hn d hd⟩
    rw [nReads_eq]
    omega
  have hc : ∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) ≤
      n * (((Qh + S + I : Nat) : ℚ) * eps + delta) :=
    fun c => Hidden.b3_le RP E ctx V RelS (extPub toIn D c) law slaw eps delta heps hd hC hPF C n (Qh + S + I) hT
  refine ⟨hc, ?_⟩
  rw [← cmean_eq_mean]
  calc cmean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)))
      ≤ cmean (fun _ : Coins => (n : ℚ) * (((Qh + S + I : Nat) : ℚ) * eps + delta)) := cmean_mono hc
    _ = n * (((Qh + S + I : Nat) : ℚ) * eps + delta) := cmean_const _


set_option pp.maxSteps 20 in
#check @B2_reuse
#print axioms B2_reuse
set_option pp.maxSteps 20 in
#check @targetHitBound_of_patchCap
#print axioms targetHitBound_of_patchCap
set_option pp.maxSteps 20 in
#check @hidden_bound
#print axioms hidden_bound
end AspisRR.BlitzBoundary
end
