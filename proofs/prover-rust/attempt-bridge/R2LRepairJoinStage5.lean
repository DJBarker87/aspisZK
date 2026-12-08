import R2LRepairJoinRows

/-!
# Stage 5 entry facts for the row model (`R2LRepairJoinStage5`)

`stage5_entry_for_row`: `R2LGlueStage5Entry.stage5_entry_relation_of_payment` instantiated at the
row model's OWN public record `P.g = publicTemplate unissuedPublic`, its own layout
`protocolLayout P`, its own `pre`/`index`/`variant`/witness, so that the `ready`/`pad` of the
Stage 5 entry relation are exactly the model's `ready` (`preludeProgram14m_accepted`) and
`s.padding (restrictReady21 ready)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.AspisPrivacyCertificate50P V1Close

attribute [local instance high] AspisV8R15.ExactTowerBase.m31PrimeFact
  AspisV8R15.ExactTowerBase.cm31Rootless AspisV8R15.ExactTowerBase.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- The model `ready` of attempt `k` once the prelude has accepted the streams `(ms, ds)`. -/
def readyOfRow (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat) (store : Store)
    (H : Hash) (sec : Secrets) (ms ds : List Nat) : Ready :=
  let s := rowOf c g4
  let d := modelAttemptData s k store
  let pf := ExtraFrame.statement s.publicInput.pubBytes
  let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
  let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
  finiteReady
    ⟨eraseEncoder d.encoder d.witness ⟨ms⟩ ds,
     (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)),
     (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)), ms, ds⟩

/-- Cell facts of the compiler `pre` table: `preOf39` reads `semantic_c1` at the row index. -/
theorem hpre_of_preOf39 (compiled : I1.Compilation) :
    ∀ l : Fin 16, ∀ i : Fin 1024,
      I3.preOf39 (I3.canonicalEmbedding42 PTOP.Satisfier.base) compiled ⟨l.val, by omega⟩
        (TracePhysP.physEquiv i) =
      (((compiled.semantic_c1.c1[l.val]!).val[i.val]!.val : Nat) : PTOP.Satisfier.F) := by
  intro l i
  unfold I3.preOf39
  rw [if_pos l.isLt]
  have h : I3.rowIndex39 (TracePhysP.physEquiv i) = i.val := rowIndex39_physicalRow i
  rw [h]
  rfl

/-- Row-model views. -/
abbrev PR (c : CompiledPayment) := (compiledRow c).protocol
abbrev WR (c : CompiledPayment) := (compiledRow c).witness

theorem WR_pre (c : CompiledPayment) :
    (WR c).pre = I3.preOf39 (I3.canonicalEmbedding42 PTOP.Satisfier.base) c.compiled := rfl

set_option maxHeartbeats 40000 in
theorem PR_base (c : CompiledPayment) : (PR c).base = MBase := rfl
set_option maxHeartbeats 40000 in
theorem PR_words (c : CompiledPayment) : HEq (PR c).words MWords := HEq.rfl
set_option maxHeartbeats 40000 in
theorem PR_tower (c : CompiledPayment) : HEq (PR c).tower MTower := HEq.rfl
set_option maxHeartbeats 40000 in
theorem PR_domain (c : CompiledPayment) : (PR c).domain = Native.domain := rfl
set_option maxHeartbeats 40000 in
theorem PR_ext (c : CompiledPayment) : HEq (PR c).ext PTOP.Satisfier.ext := HEq.rfl

set_option maxHeartbeats 100000 in
theorem rowOf_encoder_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat) :
    ((rowOf c g4).data k).encoder =
      encoderC123 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant Native.domain := rfl

set_option maxHeartbeats 100000 in
theorem modelAttemptData_encoder (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat)
    (store : Store) :
    (modelAttemptData (rowOf c g4) k store).encoder = ((rowOf c g4).data k).encoder := rfl

set_option maxHeartbeats 100000 in
theorem modelAttemptData_witness (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat)
    (store : Store) :
    (modelAttemptData (rowOf c g4) k store).witness = ((rowOf c g4).data k).witness := rfl

set_option maxHeartbeats 50000 in
theorem rowOf_padding_d (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowOf c g4).padding =
      (rowQuickInput (fun _ : Fin 1 => compiledRow c) g4 0).padding := by
  dsimp only [rowOf, rowQuickInputAllSlots]

set_option maxHeartbeats 50000 in
theorem rowOf_padding_e (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    (rowQuickInput (fun _ : Fin 1 => compiledRow c) g4 0).padding =
      padding23 Compile.maskPivot (PR c).g (PR c).base (protocolLayout (PR c)) (PR c).words
        (PR c).tower (canonicalRep22 (PR c).base (PR c).words (PR c).tower) := by
  dsimp only [rowQuickInput, ManySpend.input, PTOP.ComposeFinal52P.I52,
    PTOP.ComposeArithmetic23P.instance23]

set_option maxHeartbeats 50000 in
theorem rowOf_padding_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (r : Ready21) :
    (rowOf c g4).padding r =
      padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep r := by
  rw [rowOf_padding_d, rowOf_padding_e]
  rfl

set_option maxHeartbeats 100000 in
theorem readyOfRow_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) (k : Nat)
    (store : Store) (H : Hash) (sec : Secrets) (ms ds : List Nat) :
    readyOfRow c g4 k store H sec ms ds =
      finiteReady
        ⟨eraseEncoder
          (encoderC123 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
            (WR c).pre (WR c).index (WR c).variant Native.domain)
          ((rowOf c g4).data k).witness ⟨ms⟩ ds,
         (fun i => answer H (saltFrame H
           ⟨answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes),
            answer H (ExtraFrame.precommit (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes 2
              (answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)) sec.nonce),
            sec.nonce⟩ sec.saltSeed 0x71 i)),
         (fun i => answer H (saltFrame H
           ⟨answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes),
            answer H (ExtraFrame.precommit (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes 2
              (answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)) sec.nonce),
            sec.nonce⟩ sec.saltSeed 0xf1 i)), ms, ds⟩ := rfl

/-- **Stage 5 entry facts at the row model's own objects.** -/
theorem stage5_entry_for_row (L : JoinRows) (c : CompiledPayment) (g4 : PublicChallenges7 → Bool)
    (st : StateOnlyMaskNonceStore Store)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (k : Nat) (H : Hash) (attempt : StateOnlyAttemptSecrets) (store ns : Store)
    (sec : Secrets) (hroot : nonzero sec.root) (ms ds : List Nat)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hsalt_seed : attempt.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds) :
    ∃ w14 : Stage1To4SuccessWitness st c.payment c.compiled H attempt sec.nonce store,
      w14.store1 = ns ∧
      Stage5EntryRelation c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1
        w14.d_arr w14.g_arr w14.h1_pad_arr w14.c1_salts w14.c2_salts
        w14.domain w14.messages0 (readyOfRow c g4 k store H sec ms ds)
        ((rowOf c g4).padding (restrictReady21 (readyOfRow c g4 k store H sec ms ds))) ∧
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.g_arr.val[i.val]!) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi 27
            (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.d_arr.val[i.val]!) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi 28
            (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (l : Fin 16) (i : Fin 1024),
        (((w14.noised_c1'.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi
            ⟨l.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (cc : Fin 10) (i : Fin 1024),
        (((w14.val1.mask_only_c1[cc.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
            (WR c).pre (WR c).index (WR c).variant
            (restrictReady21 (readyOfRow c g4 k store H sec ms ds)) lambda chi
            ⟨16 + cc.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      w14.reserved.precommit_binding = sourceState (answer H (ExtraFrame.precommit
        (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes 2
        (answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)) sec.nonce)) ∧
      w14.reserved.mask_nonce = sourceState sec.nonce ∧
      w14.reserved.reserved_context = timedSourceContext
        (sourceState (answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
        (sourceState sec.nonce) ∧
      w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
  have hg : (PR c).g.inactive = modelInactiveCode.erase modelPivot := rfl
  have hord : (PR c).g.order = TracePhysP.coefficientChart := rfl
  have hphys : (protocolLayout (PR c)).phys = TracePhysP.physEquiv := rfl
  have h := stage5_entry_relation_of_payment st c.payment c.compiled L.platform
    L.contents_exact L.reserve72 L.hrange L.hpair L.sortTotal L.sortPerm L.dedupTotal L.dedupMem
    L.intoIter L.mt1 L.mt2 L.mt3 L.zRow L.hrev L.htry_arr L.guard2 L.hAlloc57
    L.halloc returned (PR c).g hg hord (PR c).terminalShape.toSelectedShape.toPublicShape
    (protocolLayout (PR c)) hphys (WR c).pre
    (fun l i => by rw [WR_pre]; exact hpre_of_preOf39 c.compiled l i)
    (WR c).index (WR c).variant ((rowOf c g4).data k).witness H attempt store ns sec hroot ms ds
    wrap32 hattempt_nonce hsalt_seed hderef hasref hsalt_asref hres_rust hm hd
  rw [rowOf_padding_eq, readyOfRow_eq]
  exact h

end PTOP.R2L.Repair
end
