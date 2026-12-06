import AspisPrivacyCertificate63_66l

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The oracle cache, distinct from the nonce-reservation Store. -/
def cacheAfter67 (c : Bytes → Option State) : List (Bytes × State) → Bytes → Option State
  | [] => c
  | e :: es => cacheAfter67 (Function.update c e.1 (some e.2)) es

/-- Exact cache criterion, including arbitrary initial cache. All ADDED
inputs are merely the queried address and the chronological prefix. -/
theorem cached_read_iff67 (c : Bytes → Option State) (prior_reads : List (Bytes × State))
    (a : Bytes) :
    cacheAfter67 c prior_reads a ≠ none ↔ c a ≠ none ∨ ∃ e ∈ prior_reads, e.1 = a := by
  induction prior_reads generalizing c with
  | nil => simp [cacheAfter67]
  | cons e es ih =>
    rw [cacheAfter67,ih]
    by_cases same_added : e.1 = a
    · subst a
      simp
    · have reverse : a ≠ e.1 := Ne.symm same_added
      simp [Function.update_of_ne reverse,same_added]

/-- Every salt loop retains its redundant binding read. This exact native
prefix has two equal addresses, without equality of distinct key coordinates. -/
theorem salt_binding_repeat67 (H : Hash) (c : Context) (seed : State) (tag : Fin 256)
    (i j : Nat) (rest : List Nat) :
    (eval H (saltsCode c seed tag (i :: j :: rest))).1[0]? =
      some ((bindingFrame c).address,answer H (bindingFrame c)) ∧
    (eval H (saltsCode c seed tag (i :: j :: rest))).1[2]? =
      some ((bindingFrame c).address,answer H (bindingFrame c)) := by
  simp [saltsCode_eval,reads,List.flatMap_cons]

/-- The second binding read is cached for every initial oracle cache.
No initial-reservation-store condition is involved. -/
theorem salt_binding_cached67 (H : Hash) (c : Context) (seed : State) (tag : Fin 256)
    (i j : Nat) (rest : List Nat) (initial_added : Bytes → Option State) :
    cacheAfter67 initial_added
      ((eval H (saltsCode c seed tag (i :: j :: rest))).1.take 2)
      (bindingFrame c).address ≠ none := by
  apply (cached_read_iff67 _ _ _).2
  right
  refine ⟨((bindingFrame c).address,answer H (bindingFrame c)),?_,rfl⟩
  simp [saltsCode_eval,reads,List.flatMap_cons]

/-- A cached duplicate answer changes when its original binding answer
changes. ADDED changed_added is only this local two-oracle fact. -/
theorem salt_binding_answer_changed67 (H H' : Hash) (c : Context) (seed : State)
    (tag : Fin 256) (i j : Nat) (rest : List Nat)
    (changed_added : answer H (bindingFrame c) ≠ answer H' (bindingFrame c)) :
    ((eval H (saltsCode c seed tag (i :: j :: rest))).1[2]?).map Prod.snd ≠
    ((eval H' (saltsCode c seed tag (i :: j :: rest))).1[2]?).map Prod.snd := by
  rw [(salt_binding_repeat67 H c seed tag i j rest).2,
    (salt_binding_repeat67 H' c seed tag i j rest).2]
  intro equal_added
  exact changed_added (Option.some.inj equal_added)

#print axioms cached_read_iff67
#print axioms salt_binding_repeat67
#print axioms salt_binding_cached67
#print axioms salt_binding_answer_changed67
end PTOP.AspisPrivacyCertificate62
