import AspisCampaignReachedCodePublic
import AspisCampaignReachedOpeningReplay

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
private def dummy : aspis_core.digest.Digest32 Unit := dig (fun _ => 0)

def openingCode (sem : r1_semantic.Verified Unit) (v : verifier.View) : DigCode OpeningOut := do
  let a ← .ofResult (r1_wire.SemanticTranscript.impl.state dummy sem.transcript)
  let t ← Transcript.start a v.variant
  let (gamma,t1) ← Transcript.scalar t 27#u8 v.y1 true
  let a1 ← .ofResult (aspis_core.field.wide_exact.WideExact.to_le_bytes v.inactive)
  let s ← .ofResult (lift (Array.to_slice a1))
  let (kappa,t2) ← Transcript.scalar t1 28#u8 s false
  let (alpha0,t3) ← Transcript.scalar t2 29#u8 v.round0 false
  let (alpha1,t4) ← secondAlpha t3 v
  .done (gamma,kappa,alpha0,alpha1,t4)

theorem openingCode_source (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View) :
    (openingCode sem v).run inst = openingPrefix inst sem v := by
  unfold openingCode openingPrefix
  simp only [Bind.bind,DigCode.run_bind,DigCode.run_ofResult,DigCode.run,
    Transcript.start_source,Transcript.scalar_source,secondAlpha_source,
    run_pair,uncurry,bind_tc_eq,bind_ok]

  apply congrArg (Aeneas.Std.bind _)
  funext a
  apply congrArg (Aeneas.Std.bind _)
  funext t
  apply congrArg (Aeneas.Std.bind _)
  funext pair2
  rcases pair2 with ⟨gamma,t1⟩
  apply congrArg (Aeneas.Std.bind _)
  funext a1
  apply congrArg (Aeneas.Std.bind _)
  funext s
  apply congrArg (Aeneas.Std.bind _)
  funext pair5
  rcases pair5 with ⟨kappa,t2⟩
  apply congrArg (Aeneas.Std.bind _)
  funext pair6
  rcases pair6 with ⟨alpha0,t3⟩
  apply congrArg (Aeneas.Std.bind _)
  funext pair7
  rcases pair7 with ⟨alpha1,t4⟩
  rfl

/-- The pure row-30 builder is reified too; no byte-interface assumption is added. -/
theorem second_alpha_code_payload (t : Transcript.T) (v : verifier.View)
    (root : DigestBytes) (hv : v.variant = .S2) (hroot : v.folded_root = some root)
    (hlen : v.round1.val.length ≤ 224) :
    ∃ payload : Slice U8, secondAlpha t v = Transcript.scalar t 30#u8 payload false ∧
      payload.val = root.val ++ v.round1.val := by
  have hcap : Usize.wrapping_add 32#usize 224#usize = 256#usize :=
    Parser.usize_wrapping_add_eq 32#usize 224#usize 256#usize (by scalar_tac)
  let empty := alloc.vec.Vec.with_capacity U8 256#usize
  have hempty : empty.val = [] := rfl
  have hfits : 256 ≤ Usize.max := by
    rcases Usize.bounds_eq with h|h <;> rw [h] <;>
      norm_num [U32.max,U64.max,U32.numBits,U64.numBits]
  obtain ⟨a,ha,hav⟩ := Semantic.extend_bytes empty (Array.to_slice root) (by
    rw [hempty]
    simp only [List.length_nil,Nat.zero_add,Array.to_slice,Slice.from_val,root.property,
      show (32#usize).val = 32 from rfl]
    omega)
  obtain ⟨b,hb,hbv⟩ := Semantic.extend_bytes a v.round1 (by
    rw [hav,hempty]
    simp only [List.nil_append,Array.to_slice,Slice.from_val,root.property,
      show (32#usize).val = 32 from rfl]
    omega)
  refine ⟨alloc.vec.Vec.deref b,?_,?_⟩
  · unfold secondAlpha
    rw [hv,Messages.folds_s2]
    simp only [Bind.bind,code_pure_ok,code_bind_done,lift,hcap,hroot,
      core.option.Option.unwrap,Result.ofOption]
    change ((DigCode.ofResult (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 empty (Array.to_slice root))).bind _) = _
    rw [ha]
    simp only [code_pure_ok,code_bind_done]
    rw [hb]
    simp only [code_pure_ok,code_bind_done]
  · simpa only [alloc.vec.Vec.deref,Slice.from_val,hav,hempty,Array.to_slice,List.nil_append] using hbv

#print axioms openingCode_source
#print axioms second_alpha_code_payload
end AspisCampaign.SemanticCode
end
