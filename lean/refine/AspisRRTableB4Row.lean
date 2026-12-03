import AspisRRTableDispatch
import RplRootData
import RplPremB2aFrames
import RplPremClassified
import AspisRRRealDelivered
import AspisRRBlitzB2aW3Frames

/-! Abstract table-provider B4 seam, Part 0 (`tbl4`):
lightweight per-row `adapterProgram` decomposition (`row_adapter_decomp`)
without importing `AspisRRSeamGeneric` or `AspisRRBlitzAllFinal`, keeping
the `-M5000` import footprint small. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableB4

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.BlitzB2aW3
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table

/-- Lightweight evaluator of an `HonestCall.Program` (matches `AspisRR.Seam.Generic.progEval`). -/
def evalProg {Q A R : Type} (O : Q → A) : HonestCall.Program Q A R → List (Q × A) × R
  | .done r => ([], r)
  | .ask q next =>
      let res := evalProg O (next (O q))
      ((q, O q) :: res.1, res.2)

theorem evalProg_bind {Q A R S : Type} (O : Q → A)
    (p : HonestCall.Program Q A R) (f : R → HonestCall.Program Q A S) :
    evalProg O (p.bind f) =
      ((evalProg O p).1 ++ (evalProg O (f (evalProg O p).2)).1,
       (evalProg O (f (evalProg O p).2)).2) := by
  induction p with
  | done r => simp [HonestCall.Program.bind, evalProg]
  | ask q next ih => simp [HonestCall.Program.bind, evalProg, ih (O q)]

theorem evalProg_readTasks (O : Bytes → State) (tasks : List ManySpend.Rpl.Task)
    (tr : ManySpend.Rpl.TreeReader) :
    (evalProg O (ManySpend.Rpl.readTasks tasks tr)).1 =
      (ManySpend.Rpl.B2c.execute O tasks tr).2.map Prod.snd ∧
    (evalProg O (ManySpend.Rpl.readTasks tasks tr)).2 =
      (ManySpend.Rpl.B2c.execute O tasks tr).1 := by
  induction tasks generalizing tr with
  | nil => exact ⟨rfl, rfl⟩
  | cons task rest ih =>
    simp only [ManySpend.Rpl.readTasks, evalProg, ManySpend.Rpl.B2c.execute, List.map_cons]
    obtain ⟨h1, h2⟩ := ih (ManySpend.Rpl.setLabel tr task.target (O (task.address tr)))
    exact ⟨congrArg (List.cons _) h1, h2⟩

theorem evalProg_returns {Q A R : Type} (O : Q → A) (p : HonestCall.Program Q A R) :
    AspisRR.RealDelivered.returns p (evalProg O p).2 := by
  induction p with
  | done r => rfl
  | ask q next ih => exact ⟨O q, ih (O q)⟩

private theorem frame40_not_rootT (x : AspisRR.Public) (q : Bytes)
    (h : ManySpend.RplPrem.B2a.TranscriptFrame40 x q) :
    ¬ AspisRR.RealReuseKS.RootShape q := by
  have h1 : AspisRR.BlitzB2aW3.TranscriptFrame40 x q := by
    rcases h with ⟨root, rfl⟩ | ⟨s, row, payload, hrow, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact Or.inl ⟨root, rfl⟩
    · exact Or.inr (Or.inl ⟨s, row, payload, hrow, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl⟩)))
  have hb := AspisRR.BlitzB2aW3.frame40_bytes x q h1
  rintro ⟨l, r, rfl⟩
  have hfirst : ((AspisRR.Fixed.nodeAddress l r).getD 0 0).val = 18 := by
    simp [AspisRR.Fixed.nodeAddress]
  have hlen : (AspisRR.Fixed.nodeAddress l r).length = 66 := by
    simp [AspisRR.Fixed.nodeAddress, bytes_length]
  have hlabel : ((AspisRR.Fixed.nodeAddress l r).getD 33 0).val = 255 := by
    simp [AspisRR.Fixed.nodeAddress, List.getD_eq_getElem?_getD, bytes_length]
  rcases hb with h0 | h1 | h2 | h3 <;> omega

theorem transcriptLogX_not_rootT (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) :
    ∀ qa ∈ PTOP.ComposeReplayX.transcriptLogX x pub tc,
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
  intro qa hqa
  let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
  have hs : ∀ qa ∈ [(AspisRR.Repaired.frameAddress x (.start pub.roots.1), g.answer10 0)],
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
    intro qa h; simp only [List.mem_singleton] at h; subst qa
    exact frame40_not_rootT x _ (Or.inl ⟨pub.roots.1, rfl⟩)
  have hr : ∀ qa ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x),
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
    intro qa h
    obtain ⟨r, hm, hr⟩ := List.mem_flatMap.mp h
    have rb := List.mem_range.mp hm
    exact frame40_not_rootT x qa.1 (ManySpend.RplPrem.B2a.row_frame40 x _ (by change r < 40; omega) qa hr)
  have ht : ∀ qa ∈ [((OpeningFrame5.start 2 (g.answer10 81)).address, g.answer10 82)],
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
    intro qa h; simp only [List.mem_singleton] at h; subst qa
    have hd : PVSim.Prelude.ascii "UNPROVED:R1:PRIVATE-SALTED:P3" =
        AspisR1.RawTranscriptFrameBytes.openingDomain := by decide +kernel
    exact frame40_not_rootT ⟨[0, 0, 0, 161], by decide, 2⟩ _
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨g.answer10 81, by
        simp only [OpeningFrame5.address, AspisR1.RawTranscriptFrameBytes.reseed, hd]⟩))))
  have ho : ∀ qa ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads),
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
    intro qa h
    obtain ⟨r, hm, hr⟩ := List.mem_flatMap.mp h
    have rb := List.mem_range'.mp hm
    exact frame40_not_rootT x qa.1 (ManySpend.RplPrem.B2a.block_frame40 x _ (by change r < 40; omega) qa hr)
  have hq : ∀ qa ∈ (scanner10 g).reads,
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
    intro qa h
    change qa ∈ _ :: _ at h
    rcases List.mem_cons.mp h with rfl | h
    · exact frame40_not_rootT x _ (Or.inr (Or.inl ⟨(scanner10 g).before, 31, _, by omega, rfl⟩))
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
      exact frame40_not_rootT x qa.1 (ManySpend.RplPrem.B2a.pair_frame40 x _ qa hr)
  have happ : ∀ xs ys : List (Bytes × State),
      (∀ qa ∈ xs, ¬ AspisRR.RealReuseKS.RootShape qa.1) →
      (∀ qa ∈ ys, ¬ AspisRR.RealReuseKS.RootShape qa.1) →
      ∀ qa ∈ xs ++ ys, ¬ AspisRR.RealReuseKS.RootShape qa.1 := fun _ _ hx hy qa h =>
    (List.mem_append.mp h).elim (hx qa) (hy qa)
  exact (happ _ _ (happ _ _ (happ _ _ (happ _ _ (happ _ _ hs hr) ht) ho) hq)
    (fun qa h => frame40_not_rootT x qa.1 (ManySpend.RplPrem.B2a.block_frame40 x _ (by change 32 < 40; omega) qa h)))
    qa hqa

theorem headReadsX_not_rootT (x : AspisRR.Public) (variant : Fin 256) (dig nonce : State)
    (tr : ManySpend.Rpl.TreeReader) :
    ∀ qa ∈ headReadsX x variant dig nonce tr,
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
  intro qa hqa hroot
  have hc := ManySpend.RplPrem.head_classified x variant dig nonce tr qa hqa
  rcases hroot with ⟨l, r, hnode⟩
  have h18 : (qa.1.getD 0 0).val = 18 := by
    rw [hnode]; simp [AspisRR.Fixed.nodeAddress]
  rcases hc with ⟨x', v, dg, n, he⟩ | ⟨p, dg, n, he⟩
  · have h85 : (qa.1.getD 0 0).val = 85 := by
      rw [he]; simp [AspisRR.Fixed.precommitAddress]
    omega
  · have h97 : (qa.1.getD 0 0).val = 97 := by
      rw [he]
      unfold AspisRR.Round121.bindingFrame
      simp only [List.append_assoc, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by decide +kernel)]
      decide +kernel
    omega

theorem topPatches_mem_exists_rootPatchT (tr : ManySpend.Rpl.TreeReader)
    (addr : Bytes) (a : State) (h : (addr, a) ∈ ManySpend.Rpl.topPatches tr) :
    ∃ t : Fin 3, addr = (ManySpend.Rpl.B2c.rootPatch tr t).1 := by
  obtain ⟨t, _, ht⟩ := List.mem_map.mp h
  exact ⟨t, (congrArg Prod.fst ht).symm⟩

section RowDecomp

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

/-- One-row `evalProg` reduction for `p.phases.code` with atomic `p : RowParams`. -/
theorem row_phases_evalProg
    (p : RowParams pivot F E) (O : Bytes → State)
    (owner : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
    (sc : PC50) (pt : RowTape p) (ss : WalletStore) (rc : RowSeed p) :
    evalProg O (p.phases.code owner c r x (sc, pt) ss rc) =
    let dig := O x.pubBytes
    let pA := adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
      p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
      p.serialize p.variant p.available x ss sc pt dig
    ((x.pubBytes, dig) :: (evalProg O pA).1, (evalProg O pA).2) := rfl

/-- One-row decomposition of a publishing `adapterProgram` run with a root-shaped installed patch. -/
theorem row_adapter_decomp
    (p : RowParams pivot F E) (O : Bytes → State)
    (x : AspisRR.Public) (ss : WalletStore) (sc : PC50) (pt : RowTape p)
    (addr : Bytes) (hroot : AspisRR.RealReuseKS.RootShape addr)
    (hpub_pA : ∃ pubw,
      (evalProg O (adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        p.serialize p.variant p.available x ss sc pt (O x.pubBytes))).2.1.1 = some pubw)
    (ha_pA : ∃ a, (addr, a) ∈
      (evalProg O (adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        p.serialize p.variant p.available x ss sc pt (O x.pubBytes))).2.1.2) :
    ∃ (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State)),
      let v := adapterView p.variant p.available x ss
      let dig := O x.pubBytes
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (pt j).tc)).queries)
        (pt j).tr
      let after := (execute O (treeTasks pub) before).1
      callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        v sc dig id pt = .inr (some (j, pub, replay)) ∧
      (∃ t : Fin 3, addr = (rootPatch after t).1) ∧
      (evalProg O (adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        p.serialize p.variant p.available x ss sc pt dig)).1 =
        (execute O (treeTasks pub) before).2.map Prod.snd := by
  let v := adapterView p.variant p.available x ss
  let dig := O x.pubBytes
  cases ho : callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
      p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
      v sc dig id pt with
  | inl tag =>
    exfalso
    obtain ⟨pubw, hpubw⟩ := hpub_pA
    unfold adapterProgram at hpubw
    dsimp only at hpubw
    rw [ho] at hpubw
    simp only [evalProg] at hpubw
    unfold adapterResult at hpubw
    dsimp only at hpubw
    rw [ho] at hpubw
    cases hpubw
  | inr opt =>
    cases opt with
    | none =>
      exfalso
      obtain ⟨pubw, hpubw⟩ := hpub_pA
      unfold adapterProgram at hpubw
      dsimp only at hpubw
      rw [ho] at hpubw
      simp only [evalProg] at hpubw
      unfold adapterResult at hpubw
      dsimp only at hpubw
      rw [ho] at hpubw
      cases hpubw
    | some triple =>
      rcases triple with ⟨j, pub, replay⟩
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (pt j).tc)).queries)
        (pt j).tr
      let after := (execute O (treeTasks pub) before).1
      have hpA :
          evalProg O (adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
            p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
            p.serialize p.variant p.available x ss sc pt dig) =
          ((execute O (treeTasks pub) before).2.map Prod.snd,
           ((some (ManySpend2.AspisPublication.wire p.serialize x (replacePublication after pub)
              (publicCoins sc j.val).1),
             transcriptLogX x (replacePublication after pub) (publicTCReader (pt j).tc) ++
               headReadsX x v.variant dig (publicCoins sc j.val).1 after ++ topPatches after),
            (adapterResult pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
              p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
              p.variant p.available p.serialize x ss sc pt dig).2)) := by
        unfold adapterProgram
        dsimp only
        rw [ho, evalProg_bind]
        simp only [evalProg, List.append_nil]
        obtain ⟨hlog, hresTR⟩ := evalProg_readTasks O (treeTasks pub) before
        dsimp only [before] at hlog hresTR
        rw [hlog, hresTR]
      obtain ⟨a, ha_mem⟩ := ha_pA
      rw [hpA] at ha_mem
      have htop : (addr, a) ∈ topPatches after := by
        rcases List.mem_append.mp ha_mem with h12 | h3
        · exfalso
          rcases List.mem_append.mp h12 with h1 | h2
          · exact transcriptLogX_not_rootT x (replacePublication after pub)
              (publicTCReader (pt j).tc) (addr, a) h1 hroot
          · exact headReadsX_not_rootT x v.variant dig (publicCoins sc j.val).1 after
              (addr, a) h2 hroot
        · exact h3
      have ht : ∃ t : Fin 3, addr = (rootPatch after t).1 :=
        topPatches_mem_exists_rootPatchT after addr a htop
      refine ⟨j, pub, replay, ho, ht, ?_⟩
      rw [hpA]

end RowDecomp

end AspisRR.TableB4

set_option pp.maxSteps 20 in
#check @AspisRR.TableB4.row_adapter_decomp
#print axioms AspisRR.TableB4.row_adapter_decomp
