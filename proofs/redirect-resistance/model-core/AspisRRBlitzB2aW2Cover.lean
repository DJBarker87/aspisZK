import AspisRRBlitzB2aBridge

/-! A finite, explicit parser cover for ONE address inventory. The remaining
provider question is whether a coin-fixed inventory contains every later-H point. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open AspisRR.BlitzB2a AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS60

/-- At most five parsed states per address, preserving multiplicities. -/
def addressTargets (qs : List Bytes) : List State :=
  qs.flatMap fun q => (List.finRange 5).filterMap fun j => nodeCTarget j q

theorem mem_addressTargets (qs : List Bytes) (s : State) :
    s ∈ addressTargets qs ↔ ∃ q ∈ qs, ∃ j : Fin 5, nodeCTarget j q = some s := by
  simp [addressTargets, List.mem_flatMap, List.mem_filterMap]

theorem addressTargets_cover (qs : List Bytes) :
    ParsedTargetCover (fun q => q ∈ qs) (addressTargets qs) := by
  intro q hq j s hs
  exact (mem_addressTargets qs s).2 ⟨q, hq, j, hs⟩

theorem addressTargets_length (qs : List Bytes) : (addressTargets qs).length ≤ 5 * qs.length := by
  induction qs with
  | nil => simp [addressTargets]
  | cons q qs ih =>
    have h := List.length_filterMap_le (fun j : Fin 5 => nodeCTarget j q) (List.finRange 5)
    simp only [List.length_finRange] at h
    simp only [addressTargets, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

/-- Exact equivalence: a point predicate has a fixed parser cover iff each
individual address's mechanically generated cover is contained in that list. -/
theorem cover_iff_inventory (points : Bytes → Prop) (T : List State) :
    ParsedTargetCover points T ↔ ∀ q, points q → ∀ s ∈ addressTargets [q], s ∈ T := by
  constructor
  · intro h q hq s hs
    obtain ⟨a, ha, j, hj⟩ := (mem_addressTargets [q] s).1 hs
    have eq : a = q := by simpa using ha
    subst a
    exact h q hq j s hj
  · intro h q hq j s hs
    exact h q hq s ((mem_addressTargets [q] s).2 ⟨q, by simp, j, hs⟩)

/-- Zero delivered points need no targets. -/
theorem zero_points_cover : ParsedTargetCover (fun _ => False) [] := by
  intro q h
  exact h.elim

/-- A single fixed point has the advertised five-state cover, independently
of all later oracle answers. -/
theorem one_fixed_point_cover (q : Bytes) :
    ParsedTargetCover (fun a => a = q) (addressTargets [q]) ∧
    (addressTargets [q]).length ≤ 5 := by
  constructor
  · intro a ha
    subst a
    exact addressTargets_cover [q] q (by simp)
  · simpa using addressTargets_length [q]

theorem challenge_parser (s : State) :
    nodeCTarget 4 (AspisRR.Fixed.challengeInput s) = some s := by
  change AspisR1.BinRawByteCollisionTargets.fixed 0 (AspisRR.Fixed.challengeInput s) = some s
  exact AspisR1.BinRawByteCollisionTargets.fixed_frame 0 [] s [1] rfl

/-- One oracle-dependent exposed point is enough to force a uniform cover to
contain EVERY state. This is an interface-level counterexample to inferring a
small fixed cover from a per-run one-point inventory. -/
theorem one_adaptive_point_requires_all (T : List State)
    (h : ∀ H : Bytes → State,
      ParsedTargetCover (fun q => q = AspisRR.Fixed.challengeInput (H [])) T) :
    ∀ s : State, s ∈ T := by
  intro s
  exact h (fun _ => s) _ rfl 4 s (challenge_parser s)

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.mem_addressTargets
#print axioms AspisRR.BlitzB2aW2.mem_addressTargets
#check AspisRR.BlitzB2aW2.addressTargets_cover
#print axioms AspisRR.BlitzB2aW2.addressTargets_cover
#check AspisRR.BlitzB2aW2.addressTargets_length
#print axioms AspisRR.BlitzB2aW2.addressTargets_length
#check AspisRR.BlitzB2aW2.cover_iff_inventory
#print axioms AspisRR.BlitzB2aW2.cover_iff_inventory
#check AspisRR.BlitzB2aW2.zero_points_cover
#print axioms AspisRR.BlitzB2aW2.zero_points_cover
#check AspisRR.BlitzB2aW2.one_fixed_point_cover
#print axioms AspisRR.BlitzB2aW2.one_fixed_point_cover
#check AspisRR.BlitzB2aW2.challenge_parser
#print axioms AspisRR.BlitzB2aW2.challenge_parser
#check AspisRR.BlitzB2aW2.one_adaptive_point_requires_all
#print axioms AspisRR.BlitzB2aW2.one_adaptive_point_requires_all
