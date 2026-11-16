import AspisRRScopePrefetch

/-! S6' replaces the fresh-address escape in S6. The simulator, its
call-local draw provenance, and the address grammar remain uninstantiated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.ReadScope
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Public metadata of THIS call. The source attachment must show the nonce
and digests are reached public data, not another statement's private history. -/
structure CallPublic where
  nonces : List Bytes
  digests : List State

/-- Data only: labels and roots drawn in THIS call, not arbitrary fresh reads.
A concrete simulator must supply the provenance of these lists. -/
structure Draws where
  labels : List Bytes
  roots : List State
  pubData : CallPublic

/-- `pubPrefix` depends only on the served statement and reached public metadata. `build` is the
fixed address grammar on that statement and this call's draws. It must not be
instantiated with a list of all uncached addresses or another statement's log. -/
def footprint (pubPrefix : Public → CallPublic → List Bytes) (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (x : Public) (h : History) (r : CallRecord) : List Bytes :=
  pubPrefix x (drawn x h r).pubData ++ build x (drawn x h r)

/-- Tightened read scope: no `h.table a = none` alternative. S2/S3 separately
control programming; S6' itself restricts reads, as the lead requested. -/
def S6' (S : Simulator) (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log, av.1 ∈ footprint pubPrefix build drawn x h ow.1

/-- OPEN source-order premise: every pole-challenge read follows a salted
commitment absorption in the same call. `isSaltedCommit` and `isPole` must be
instantiated from the emitted grammar. Public-pubPrefix reads are retained, never
erased or counted as pole challenges by fiat. No instance is proved here. -/
def PoleAfterCommit (S : Simulator)
    (isSaltedCommit isPole : Public → Bytes → Prop) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ (i : Nat) (av : Bytes × State),
    ow.1.log[i]? = some av → isPole x av.1 →
      ∃ (j : Nat) (cv : Bytes × State), j < i ∧ ow.1.log[j]? = some cv ∧ isSaltedCommit x cv.1

/-- Off the charged address-alias event every S read is separated from the
selected squeeze/advance pair. Freshness alone never licenses a read. -/
theorem tightened_separation (S : Simulator) (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn) (x : Public) (h : History)
    (ow : CallRecord × ℚ) (hm : ow ∈ S x h) (hp : 0 < ow.2) (s : State)
    (good : ¬ BadState (footprint pubPrefix build drawn x h ow.1) (bytes s)) :
    ∀ av ∈ ow.1.log,
      av.1 ≠ squeeze (bytes s) ∧ av.1 ≠ advance (bytes s) := by
  intro av hav
  have mem := hs x h ow hm hp av hav
  exact ⟨fun he => good ⟨av.1,mem,Or.inl he⟩,
    fun he => good ⟨av.1,mem,Or.inr he⟩⟩

/-- S2 already records every programmed pair in the call log. Thus the same
S6' separation covers programming without adding a new programming premise. -/
theorem tightened_programming_separation (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (pubPrefix : Public → CallPublic → List Bytes) (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn) (hs2 : S2 S spec)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) (s : State)
    (good : ¬ BadState (footprint pubPrefix build drawn x h ow.1) (bytes s)) :
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ≠ squeeze (bytes s) ∧ av.1 ≠ advance (bytes s) := by
  intro av hav
  apply tightened_separation S pubPrefix build drawn hs x h ow hm hp s good av
  rcases List.mem_append.mp hav with hr | hw
  · exact hr
  · exact (((hs2 x h).2 ow hm hp).2 av hw).1

/-- The old prefetch program cannot meet S6' when its first target pubPrefix is
outside the serving call's permitted grammar. Empty incoming tables do not
change this result. Coincidence with an allowed drawn-root address still needs
the charged alias analysis, rather than an unconditional exclusion claim. -/
theorem prefetch_excluded (H : Bytes → State) (pub : Bytes) (root : State)
    (allowed : List Bytes)
    (outside : AspisR1.RawTranscriptFrameBytes.publicInit pub root ∉ allowed) :
    ¬ (∀ av ∈ (eval H (AspisRR.ScopePrefetch.prefetch pub root)).1,
      av.1 ∈ allowed) := by
  intro hs
  apply outside
  apply hs (AspisR1.RawTranscriptFrameBytes.publicInit pub root,
    H (AspisR1.RawTranscriptFrameBytes.publicInit pub root))
  simp only [AspisRR.ScopePrefetch.prefetch_trace, List.mem_cons]
  exact Or.inl True.intro

/-- In particular the round-4 empty-own/empty-draw permission is gone, for
both the arbitrary-oracle and collision-free prefetch examples. -/
theorem empty_prefetch_excluded (H : Bytes → State) (pub : Bytes) (root : State) :
    ¬ (∀ av ∈ (eval H (AspisRR.ScopePrefetch.prefetch pub root)).1,
      av.1 ∈ ([] : List Bytes)) :=
  prefetch_excluded H pub root [] (by simp)

/-- Exact framing fact: equality of publicInit addresses implies equality of
public bytes even when the roots differ. No hash injectivity is involved. -/
theorem publicInit_public_injective (target own : Bytes) (targetRoot ownRoot : State)
    (he : AspisR1.RawTranscriptFrameBytes.publicInit target targetRoot =
      AspisR1.RawTranscriptFrameBytes.publicInit own ownRoot) : target = own := by
  unfold AspisR1.RawTranscriptFrameBytes.publicInit at he
  have hh := List.append_inj_left' he (by simp only [bytes_length])
  have hl := congrArg List.length hh
  simp only [List.length_append, AspisR1.RawTranscriptFrameBytes.lengthBytes,
    List.length_ofFn] at hl
  have hlen : target.length = own.length := by omega
  rw [hlen] at hh
  exact List.append_cancel_left hh

/-- Concrete nonempty own-pubPrefix check, with no call-local draws: the old
prefetch of DIFFERENT public bytes is excluded, for every choice of roots and
oracle, including the collision-free round-4 oracle. Nonempty drawn footprints
still need a charged alias analysis for accidental address coincidences. -/
theorem other_prefix_prefetch_excluded (H : Bytes → State)
    (target own : Bytes) (targetRoot ownRoot : State) (different : target ≠ own) :
    ¬ (∀ av ∈ (eval H (AspisRR.ScopePrefetch.prefetch target targetRoot)).1,
      av.1 ∈ [AspisR1.RawTranscriptFrameBytes.publicInit own ownRoot]) := by
  apply prefetch_excluded
  intro hm
  exact different (publicInit_public_injective target own targetRoot ownRoot
    (List.mem_singleton.mp hm))

#check @tightened_separation
#print axioms tightened_separation
#check @tightened_programming_separation
#print axioms tightened_programming_separation
#check @prefetch_excluded
#print axioms prefetch_excluded
#check @empty_prefetch_excluded
#print axioms empty_prefetch_excluded
#check @publicInit_public_injective
#print axioms publicInit_public_injective
#check @other_prefix_prefetch_excluded
#print axioms other_prefix_prefetch_excluded
end AspisRR.ReadScope
end
