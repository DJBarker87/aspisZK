import AspisPrivacyCertificate63_70kx
import AspisPrivacyCertificate63_70ea
import AspisPrivacyCertificate63_70kj
import ComposeReadback50bP
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P PTOP.ComposeFactor38P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The ORIGINAL sourceBinding/1 head is fresh, including prior refused
attempts and every later binding reread. The source, first-binding prefix,
actual native index and cached-repeat classification are joined internally. -/
theorem native_publishing_binding_head_fresh70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (k : Fin 8) (pu : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (i : Nat) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i]? = some a)
    (label_added : a.1.1 = (k.val,.sourceBinding,1)) :
    cacheAfter67 (fun _ => none) ((sim62 s0 store publish0 (sharedHash62 s0 store x) u).1.take i) a.1.2 = none := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨precheck,target,reached,⟨q⟩⟩ := native_published_stage63 s store H k.val pu hu
  let d := attemptData7 (backbone21 s).data k.val target
  obtain ⟨source⟩ := prelude_source35 H d s0.publicInput q.ready q.accepted
  let ctx := PTOP.ComposeObligations26P.preludeContext26 H ⟨s0.publicInput,d.variant⟩ source.sec
  obtain ⟨lead,tail,prelude,absent,count⟩ := successful_prelude_first_binding70 H k.val d s0.publicInput q.ready source
  let first : (Occurrence33 × Bytes) × State := (((k.val,.sourceBinding,1),(bindingFrame ctx).address),answer H (bindingFrame ctx))
  let attemptReads := (eval (nativeLabelHash36s H) (attempt33 s k.val target)).1
  have shape : attemptReads = lead ++ first :: (tail ++ (eval (nativeLabelHash36s H) (labelledAfter36s H s k.val target)).1) := by
    have prelude' : (eval (nativeLabelHash36s H) (labelledPrelude36s s k.val target)).1 = lead ++ first :: tail := by
      simpa only [labelled_prelude_identity70,s,(withCoins_public50 s0 (jointCoins62 u)).1] using prelude
    dsimp only [attemptReads]
    rw [labelled_attempt_reads36s,prelude']
    simp only [List.append_assoc,List.cons_append]
  obtain ⟨before,after,segment⟩ := native_reached_attempt_segment69 s0 store x u k.val target precheck reached
  have slot (r : Nat) (b : (Occurrence33 × Bytes) × State) (localRead : attemptReads[r]? = some b) :
      (nativeHistory68 s0 store x u)[before.length+r]? = some b := by
    have bound := (List.getElem?_eq_some_iff.mp localRead).1
    rw [segment,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left bound]
    exact localRead
  have firstSlot : attemptReads[lead.length]? = some first := by
    rw [shape,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
  have firstGlobal := slot lead.length first firstSlot
  have unique := eval_roles_nodup33 (guarded33 s store) (nativeLabelHash36s H) (guarded_range33 s store).2
  have atFirst : i = before.length+lead.length := chain_label_index_unique70 (fun e : (Occurrence33 × Bytes) × State => e.1.1)
    (nativeHistory68 s0 store x u) unique i _ a first read_added firstGlobal label_added
  obtain ⟨kind,kindEq,shapeA⟩ := native_head_shape70 s0 store x u guard_added a (List.mem_of_getElem? read_added)
    (Or.inr (congrArg Prod.snd label_added))
  have nonshared : a.1.2 ≠ s0.publicInput.pubBytes := by
    apply different_kinds35 s0.publicInput.pubBytes.length (public_guard35 s0.publicInput guard_added).1
      kind .statement a.1.2 s0.publicInput.pubBytes shapeA
      (extra_shape35 s0.publicInput guard_added (.statement s0.publicInput.pubBytes) rfl)
    rcases kindEq with rfl | rfl <;> intro impossible <;> cases impossible
  by_contra cached
  obtain ⟨j,b,ji,hb,earliest,value,poola,poolb,sameAttempt,rest⟩ := distinct_cached_structural68 s0 store publish0 x u
    guard_added precheck c2width_added gu i a read_added nonshared cached
  have bk : b.1.1.1 = k.val := sameAttempt.symm.trans (congrArg Prod.fst label_added)
  obtain ⟨_,targetB,reachedB,memberB⟩ := labelled_guarded_read_attempt36s H s store b (List.mem_of_getElem? hb)
  rw [bk] at reachedB memberB
  have targets : targetB = target := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 H s 8 0 store k.val targetB reachedB
    obtain ⟨n,hn,sn⟩ := reached_threaded35 H s 8 0 store k.val target reached
    have mn : m = n := by omega
    rw [mn] at sm
    exact sm.trans sn.symm
  rw [targets] at memberB
  obtain ⟨r,rb,br⟩ := List.mem_iff_getElem.mp memberB
  have localRead : attemptReads[r]? = some b := by exact List.getElem?_eq_some_iff.mpr ⟨rb,br⟩
  have globalRead := slot r b localRead
  have index : j = before.length+r := chain_label_index_unique70 (fun e : (Occurrence33 × Bytes) × State => e.1.1)
    (nativeHistory68 s0 store x u) unique j _ b b hb globalRead rfl
  have lower : r < lead.length := by omega
  rw [shape,List.getElem?_append_left lower] at localRead
  exact absent b (List.mem_of_getElem? localRead) poolb

#print axioms native_publishing_binding_head_fresh70
end PTOP.AspisPrivacyCertificate62
