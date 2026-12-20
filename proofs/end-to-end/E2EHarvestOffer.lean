import E2EHarvestSegmentCampaign
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.PortH.G3
open AspisE2E.PortH.G1.NoteOwnerCollision AspisE2E.PortH.G1.SharedRecovery

inductive Offer where
  | node (a b : Pair)
  | note (a b : NotePreimage)
  | owner (keys : Pair)

def Offer.valid : Offer → Prop
  | .node a b => Collision a b
  | .note a b => DifferentNote a b ∧ a.commit = b.commit
  | .owner keys => keys.1 ≠ keys.2 ∧ ownerKey keys.1 = ownerKey keys.2

/-- No search or hashing. The trace finder returns exactly one evidence row. -/
def pick : List Evidence → Option Offer
  | (some (a,b), _, _) :: _ => some (.node a b)
  | (none, some (a,b), _) :: _ => some (.note a b)
  | (none, none, some keys) :: _ => some (.owner keys)
  | _ => none

def offered (out : JointResult) : Prop :=
  ∃ w, pick out.evidence = some w ∧ w.valid

def openedZero (out : JointResult) : Prop :=
  ∃ p, out.hits.zero = some p ∧ p.commit = zeroDigest

theorem pick_valid (hits : RecoveryHits) (sound : Sound hits)
    (node : Option (Pair × Pair))
    (good : ∀ a b, node = some (a,b) → Collision a b) :
    found (node, hits.note, hits.owner) ↔
      ∃ w, pick [(node, hits.note, hits.owner)] = some w ∧ w.valid := by
  cases node with
  | some ab =>
    obtain ⟨a,b⟩ := ab
    exact ⟨fun _ => ⟨.node a b, rfl, good a b rfl⟩, fun _ => .inl ⟨_, rfl⟩⟩
  | none =>
    cases hn : hits.note with
    | some ab =>
      obtain ⟨a,b⟩ := ab
      exact ⟨fun _ => ⟨.note a b, rfl, sound.note _ hn⟩,
        fun _ => .inr (.inl ⟨_, rfl⟩)⟩
    | none =>
      cases ho : hits.owner with
      | some keys =>
        exact ⟨fun _ => ⟨.owner keys, rfl, sound.owner _ ho⟩,
          fun _ => .inr (.inr ⟨_, rfl⟩)⟩
      | none => simp [found, pick]

theorem offered_global {out : JointResult} (win : offered out) : GlobalPoseidon2Collision := by
  obtain ⟨w, _, ok⟩ := win
  cases w with
  | node a b =>
    refine .inl ⟨a.1, a.2, b.1, b.2, ?_, ok.2⟩
    by_cases same : a.1 = b.1
    · exact .inr (fun h => ok.1 (Prod.ext same h))
    · exact .inl same
  | note a b => exact .inr (.inl ⟨a,b,ok⟩)
  | owner k => exact .inr (.inr ⟨k.1,k.2,ok⟩)

#print axioms pick_valid
#print axioms offered_global
end AspisE2E.HarvestCache
