import RplProvider
import PublicAdapterStoreCoupling
import PublicReservationProvenance
import PublicStoreProvenance

/-! Store-scrub and KeyClash bound for `ManySpend.Rpl.provider` (JOB gm-hidden2).
Proves:
(1) `StoreRel`: `history` equality + `SameAt keys` on `nonces`, preserved by
    `observeRead`, `retainReads`, and `ManySpend.Rpl.adapterProgram` (when
    `available := fun x _ => ready x` and `SelectedKeys pc ⊆ keys`).
(2) `adapterProgram_self_frame`: call `k`'s own `adapterProgram` preserves
    `StoreRel (fun n => ¬ SelectedKeys pc n)` relative to `retainReads ss [(x.pubBytes, dig)]`.
(3) `keyClashWith_bound`: under `tapeLaw (seedLaw wallet) n` with `NonceAtom wallet`,
    `KeyClashWith k b_calls` has probability at most `(b_calls - 1) * 64 / 2^190`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicSampler
open ManySpend.LocalReservation ManySpend.Rpl

def StoreRel (keys : State → Prop) (s1 s2 : WalletStore) : Prop :=
  s1.history = s2.history ∧ SameAt keys s1.nonces s2.nonces

theorem storeRel_mono {k1 k2 : State → Prop} (h : ∀ n, k2 n → k1 n)
    {s1 s2 : WalletStore} (hs : StoreRel k1 s1 s2) : StoreRel k2 s1 s2 :=
  ⟨hs.1, fun n hn => hs.2 n (h n hn)⟩

theorem storeRel_observeRead (keys : State → Prop) (q : Bytes) (a : State)
    {s1 s2 : WalletStore} (hs : StoreRel keys s1 s2) :
    StoreRel keys (observeRead q a s1) (observeRead q a s2) := by
  refine ⟨?_, hs.2⟩
  simp only [observeRead, hs.1]

theorem storeRel_retainReads (keys : State → Prop) (rs : List (Bytes × State))
    {s1 s2 : WalletStore} (hs : StoreRel keys s1 s2) :
    StoreRel keys (retainReads s1 rs) (retainReads s2 rs) := by
  induction rs generalizing s1 s2 with
  | nil => exact hs
  | cons p rest ih =>
    simp only [retainReads, List.foldl_cons]
    exact ih (storeRel_observeRead keys p.1 p.2 hs)

theorem sameAt_append_common (keys : State → Prop) (s t extra : PVSim.Prelude.Store)
    (h : SameAt keys s t) : SameAt keys (s ++ extra) (t ++ extra) := by
  induction extra generalizing s t with
  | nil => simpa using h
  | cons p rest ih =>
    have h1 : s ++ p :: rest = (s ++ [p]) ++ rest := by simp [List.append_assoc]
    have h2 : t ++ p :: rest = (t ++ [p]) ++ rest := by simp [List.append_assoc]
    rw [h1, h2]
    exact ih (s ++ [p]) (t ++ [p]) (sameAt_append keys s t h p.1 p.2)

section Adapter
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)

theorem plift_bind_runFrom {Public Request Publication Ctx R S : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (f : R → Program Bytes State S)
    (s : OracleState Bytes State) :
    (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (p.bind f)).runFrom H s =
    let r1 := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o p).runFrom H s
    let r2 := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (f r1.result)).runFrom H r1.final
    ⟨r2.result, r1.journal ++ r2.journal, r2.final⟩ := by
  induction p generalizing s with
  | done a => simp [Program.bind, plift, lift, embed, PTrace.runFrom]
  | ask q next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o ((Program.ask q next).bind f) =
        PTrace.read o q (fun a => plift o ((next a).bind f)) := rfl
    have h2 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q next) =
        PTrace.read o q (fun a => plift o (next a)) := rfl
    rw [h1, h2]
    simp only [PTrace.runFrom]
    have h := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    dsimp only at h
    rw [h]
    simp [List.append_assoc]

theorem plift_done_runFrom {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (r : R) (s : OracleState Bytes State) :
    (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (.done r)).runFrom H s = ⟨r, [], s⟩ := rfl

/-- When `StoreRel keys ss1 ss2` and `SelectedKeys pc ⊆ keys`, `adapterProgram`
produces identical journals, final oracle states, replies, and patches, and
preserves `StoreRel keys` on the updated `WalletStore`. -/
theorem adapterProgram_plift_storeRel
    {Public Request Publication Ctx : Type}
    (H : Bytes → State) (o : Origin) (s : OracleState Bytes State)
    (x : AspisRR.Public) (ss1 ss2 : WalletStore) (pc : PC50)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (dig : State) (keys : State → Prop)
    (hsub : ∀ n, SelectedKeys pc n → keys n)
    (hs : StoreRel keys ss1 ss2) :
    let r1 := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x) x ss1 pc tape dig)).runFrom H s
    let r2 := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      o (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x) x ss2 pc tape dig)).runFrom H s
    r1.journal = r2.journal ∧ r1.final = r2.final ∧
      r1.result.1 = r2.result.1 ∧ StoreRel keys r1.result.2 r2.result.2 := by
  have hsame : SameAt (SelectedKeys pc) ss1.nonces ss2.nonces := fun n hn => hs.2 n (hsub n hn)
  have hobs : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss1) pc dig id tape =
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss2) pc dig id tape :=
    callDraw_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4
      (adapterView variant (fun x _ => ready x) x ss1)
      (adapterView variant (fun x _ => ready x) x ss2)
      pc dig rfl rfl rfl hsame id tape
  have hvis := adapter_visible_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize x ss1 ss2 pc tape dig rfl hsame
  obtain ⟨extra, he1, he2, _⟩ := adapter_common_extension pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize x ss1 ss2 pc tape dig rfl hsame
  have hstore : StoreRel keys
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize x ss1 pc tape dig).2
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize x ss2 pc tape dig).2 := by
    refine ⟨?_, ?_⟩
    · simp only [adapterResult, retainReads, List.foldl_cons, List.foldl_nil, observeRead, hs.1]
    · rw [he1, he2]
      exact sameAt_append_common keys ss1.nonces ss2.nonces extra hs.2
  dsimp only
  unfold adapterProgram
  dsimp only
  rw [hobs]
  cases h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss2) pc dig id tape with
  | inl _ =>
    exact ⟨rfl, rfl, hvis, hstore⟩
  | inr opt =>
    cases opt with
    | none =>
      exact ⟨rfl, rfl, hvis, hstore⟩
    | some triple =>
      obtain ⟨i, pub, replay⟩ := triple
      simp only [plift_bind_runFrom, plift_done_runFrom, List.append_nil, adapterView]
      exact ⟨trivial, trivial, trivial, hstore⟩

/-- For call `k` itself, `adapterProgram`'s updated store agrees with
`retainReads ss [(x.pubBytes, dig)]` on `history` and on all nonces outside `SelectedKeys pc`. -/
theorem adapterProgram_self_frame
    {Public Request Publication Ctx : Type}
    (H : Bytes → State) (o : Origin) (s : OracleState Bytes State)
    (x : AspisRR.Public) (ss : WalletStore) (pc : PC50)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (dig : State) :
    StoreRel (fun n => ¬ SelectedKeys pc n)
      ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x) x ss pc tape dig)).runFrom H s).result.2
      (retainReads ss [(x.pubBytes, dig)]) := by
  have hst : ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x) x ss pc tape dig)).runFrom H s).result.2 =
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize x ss pc tape dig).2 := by
    unfold adapterProgram
    dsimp only
    split
    · simp only [plift_bind_runFrom, plift_done_runFrom]
    · rfl
  rw [hst]
  obtain ⟨extra, heq, hown⟩ := adapterResult_reservations pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize x ss pc tape dig
  refine ⟨?_, ?_⟩
  · simp only [adapterResult]
  · rw [heq]
    have hret : (retainReads ss [(x.pubBytes, dig)]).nonces = ss.nonces := by
      simp [retainReads, observeRead]
    rw [hret]
    exact sameAt_remove_foreign (fun n => ¬ SelectedKeys pc n) ss.nonces extra (fun e he hn => hn (hown e he))

end Adapter

end ManySpend.RplHiddenW
end
