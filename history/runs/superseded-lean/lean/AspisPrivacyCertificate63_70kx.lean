import AspisPrivacyCertificate63_70kt
import AspisPrivacyCertificate63_70ec
import AspisPrivacyCertificate63_70iu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeArithmetic27P PTOP.ComposeFactor38P PTOP.ComposeArithmetic17P PTOP.ComposeArithmetic25P
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] guarded33 sim62 stream

/-- Original successful prelude: its sourceBinding/1 read is the FIRST
poolBinding site in that prelude. The whole preceding rejection stream is
retained symbolically; no finite recurrence or concrete normalization. -/
theorem successful_prelude_first_binding70 (H : Hash) (k : Nat) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (source : PreludeSource35 H d x ready) :
    let ctx := PTOP.ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ source.sec
    ∃ (lead tail : List ((Occurrence33 × Bytes) × State)),
      (eval (nativeLabelHash36s H) (prelude33 k ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 =
        lead ++ (((k,.sourceBinding,1),(bindingFrame ctx).address),answer H (bindingFrame ctx)) :: tail ∧
      (∀ b ∈ lead, (callSite36s b.1.1).2 ≠ .poolBinding) ∧
      lead.length = 4 + (eval H (streamCode false (answer H (maskFrame ctx source.sec.root)) 21375 initial)).1.length := by
  intro ctx
  let pre := (ExtraFrame.precommit x.pubBytes d.variant (H x.pubBytes) source.sec.nonce).address
  let head : List ((Occurrence33 × Bytes) × State) :=
    [(((k,.statement,0),x.pubBytes),H x.pubBytes),(((k,.precommit,0),pre),H pre)]
  let mask := (eval H (streamCode false (answer H (maskFrame ctx source.sec.root)) 21375 initial)).1
  let lead := head ++ markReads36s k .maskSeed 0 [((maskFrame ctx source.sec.root).address,answer H (maskFrame ctx source.sec.root))] ++
    markReads36s k .maskStream 0 mask ++ [(((k,.sourceBinding,0),(sourceFrame ctx source.sec.root).address),answer H (sourceFrame ctx source.sec.root))]
  have streams := material_accepted25 H (eraseEncoder d.encoder) d.witness ctx source.sec source.nextStore source.raw source.accepted
  simp only [maskSeedOf17,dSeedOf17,answer] at streams
  have shape : (eval (nativeLabelHash36s H) (prelude33 k ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 =
      head ++ materialReads36s H k d.encoder d.witness ctx source.sec := by
    rw [labelled_prelude_reads36s,source.secrets]
    dsimp only
    rw [show reserve (H x.pubBytes) source.sec.nonce d.store = some source.nextStore from source.reservation]
    dsimp only
    rw [labelled_material_reads36s]
    simpa only [head,pre,ctx,prelude_context_record70]
  let tail := markReads36s k .dSeed 0 [((ExtraFrame.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx source.sec.root))).address,
      answer H (ExtraFrame.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx source.sec.root))))] ++
    markReads36s k .dStream 0 (eval H (streamCode true (answer H (ExtraFrame.dSeed (answer H (bindingFrame ctx))
      (answer H (sourceFrame ctx source.sec.root)))) 4096 initial)).1 ++
    markReads36s k .c1Salts 0 (eval H (saltsCode ctx source.sec.saltSeed 0x71 (List.range (2^18)))).1 ++
    markReads36s k .c2Salts 0 (eval H (saltsCode ctx source.sec.saltSeed 0xf1 (List.range (2^18)))).1
  refine ⟨lead,tail,?_,?_,?_⟩
  · rw [shape]
    simp only [materialReads36s,materialReadsAt36s,materialOptionReads36s,streamCode_eval,streams.1,streams.2.1,
      lead,tail,mask,answer,markReads36s,List.append_assoc,List.cons_append,List.nil_append]
  · intro b member
    simp only [lead,List.mem_append] at member
    rcases member with ((h | h) | h) | h
    · simp only [head,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> intro impossible <;> cases impossible
    · obtain ⟨i,ib,rfl⟩ := mark_reads_member36s k .maskSeed 0 _ b h
      intro impossible; cases impossible
    · obtain ⟨i,ib,rfl⟩ := mark_reads_member36s k .maskStream 0 _ b h
      intro impossible; cases impossible
    · have eq := List.mem_singleton.mp h
      subst b; intro impossible; cases impossible
  · simp only [lead,head,List.length_append,mark_reads_length36s,List.length_cons,List.length_nil,mask]
    omega

#print axioms successful_prelude_first_binding70
end PTOP.AspisPrivacyCertificate62
