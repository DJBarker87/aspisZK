import CoverFieldSupport
import V1ConsistentHelper

/-! Realize the selected joint words in ONE byte oracle. Expansion widths
separate the two received tapes; seed addresses use zero. No collision-free
source construction or zero-word replacement is needed for this prelude. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeWidths35P PTOP.ComposeArithmetic17P
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic23P PTOP.LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode stream List.ofFn

/-- The two expansion streams are disjoint even if their seeds coincide. -/
def pairedTapeHash (nm nd : Nat) (u : ReceivedTape18 nm nd) : Hash := fun b =>
  if b.length = 79 then tapeOracle17 false zero nm u.1 b
  else tapeOracle17 true zero nd u.2 b

theorem pairedTapeHash_answers (nm nd : Nat) (u : ReceivedTape18 nm nd)
    (bm : nm ≤ 2^64) (bd : nd ≤ 2^64) :
    Answers17 (pairedTapeHash nm nd u) false zero nm u.1 ∧
    Answers17 (pairedTapeHash nm nd u) true zero nd u.2 := by
  have widths (seed : State) (i : Nat) :=
    (extra_lengths35 [] 0 0 zero zero zero zero zero seed i).2.2.2.2.2.2
  constructor
  · intro j
    have h := tapeOracle_answers17 false zero nm u.1 bm j
    simpa only [block17,answer,pairedTapeHash,(widths zero _).1,ite_true] using h
  · intro j
    have h := tapeOracle_answers17 true zero nd u.2 bd j
    simpa only [block17,answer,pairedTapeHash,(widths zero _).2.1,
      show ¬(83:Nat) = 79 by omega,ite_false] using h

/-- Every non-expansion width retains zero, in particular both seed queries. -/
theorem pairedTapeHash_zero (nm nd : Nat) (u : ReceivedTape18 nm nd) (b : Bytes)
    (hm : b.length ≠ 79) (hd : b.length ≠ 83) : pairedTapeHash nm nd u b = zero := by
  unfold pairedTapeHash
  rw [if_neg hm]
  unfold tapeOracle17
  rw [dif_neg]
  rintro ⟨j,hj⟩
  have width := (extra_lengths35 [] 0 0 zero zero zero zero zero zero j.val).2.2.2.2.2.2.2.1
  exact hd ((congrArg List.length hj).symm.trans width)

/-- Symbolic material-success core: do not normalize concrete retained lists. -/
theorem material_of_streams (H : Hash) (enc : Encoder) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (ms ds : List Nat)
    (hm : (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : (stream H true (dSeedOf17 H ctx sec) 4096 initial).value = some ds) :
    ∃ ready : Prelude.Ready,
      (material H enc w ctx sec store).outcome = .Accepted ready ∧
      ready.maskWords = ms ∧ ready.dWords = ds ∧
      ready.payload = enc w ⟨ready.maskWords⟩ ready.dWords := by
  unfold material
  dsimp only
  rw [hm]
  dsimp only
  unfold dSeedOf17 at hd
  rw [hd]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- One fixed pair of successful received tapes is executed by the actual
material sampler, retaining the exact selected lists and encoder output. -/
theorem pairedTapeHash_material (u : ReceivedTape18 42690 8192) (raw : RawWords18)
    (success : receivedPair18 zero zero 42690 8192 u = some raw)
    (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets) (store : Store) :
    ∃ ready : Prelude.Ready,
      (material (pairedTapeHash 42690 8192 u) enc w ctx sec store).outcome = .Accepted ready ∧
      ready.maskWords = List.ofFn (fun i => (raw.1 i).val) ∧
      ready.dWords = List.ofFn (fun i => (raw.2 i).val) ∧
      ready.payload = enc w ⟨ready.maskWords⟩ ready.dWords := by
  let H := pairedTapeHash 42690 8192 u
  have tapes := pairedTapeHash_answers 42690 8192 u (by norm_num) (by norm_num)
  have pair := success
  rw [receivedPair_eq18 zero zero 42690 8192 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)] at pair
  obtain ⟨hms,hds⟩ := (SerialSampler.pair_some _ _ _ _).mp pair
  have hm := received_fixed17 H false zero 21345 42690 u.1 (by norm_num) tapes.1
  have hd := received_fixed17 H true zero 4096 8192 u.2 (by norm_num) tapes.2
  rw [ComposeArithmetic15P.receivedSampler_eval15,hms] at hm
  rw [ComposeArithmetic15P.receivedSampler_eval15,hds] at hd
  have maskSeed : answer H (maskFrame ctx sec.root) = zero := by
    apply pairedTapeHash_zero
    all_goals
      have width := (extra_lengths35 [] 0 0 ctx.binding ctx.digest ctx.nonce sec.root zero zero 0).2.2.1
      change (maskFrame ctx sec.root).address.length ≠ _
      change (ExtraFrame.maskSeed _ _ _ _).address.length = 182 at width
      simp only [maskFrame] at *
      omega
  have dSeed : ∀ a b, answer H (.dSeed a b) = zero := by
    intro a b
    apply pairedTapeHash_zero
    all_goals
      have width := (extra_lengths35 [] 0 0 zero zero zero zero a b 0).2.2.2.2.2.1
      omega
  have hm' : (stream H false zero 21345 initial).value =
      some (List.ofFn (fun i => (raw.1 i).val)) := hm
  have hd' : (stream H true zero 4096 initial).value =
      some (List.ofFn (fun i => (raw.2 i).val)) := hd
  apply material_of_streams H enc w ctx sec store
  · rw [maskSeed]
    exact hm'
  · unfold dSeedOf17
    rw [dSeed]
    exact hd'

end ManySpend.Cover
end
#print axioms ManySpend.Cover.pairedTapeHash_answers
#print axioms ManySpend.Cover.pairedTapeHash_zero
#print axioms ManySpend.Cover.pairedTapeHash_material

#print axioms ManySpend.Cover.material_of_streams
