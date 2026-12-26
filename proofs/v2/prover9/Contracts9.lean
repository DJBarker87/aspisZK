import Contracts8

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.Prover7 V2.Prover8
open core.iter.traits.iterator
noncomputable section

/-- Both interfaces take their answers from the same function on byte strings. -/
structure Fast (O : Bytes → Block) {S Z E} (l : Library S Z E) : Prop where
  sha_eq : ∀ s, l.sha s = .ok (O (bytes s.val))

structure Host (O : Bytes → Block) (host : Hashv) : Prop where
  hashv_eq : ∀ p, host p = .ok (O (keyBytes p))

structure AllAt (O : Bytes → Block) {S Z E} (l : Library S Z E) (host : Hashv)
    (op : AnyOp) : Prop extends Fast O l, ArrayLess l, Contains l, FreshInsert l,
    Zeroizing l, Box27 l, Reserve l, Truncate l, Clear l, IsErr l, Sort32 l,
    Dedup32 l, Reverse32 l, Reverse8 l, Host O host, IteratorAnySpec op

abbrev PinnedAt (O : Bytes → Block) :=
  AllAt O pinned aspis_prover.host_hashv (@Iterator.any.default)

def referenceAt (O : Bytes → Block) :=
  { reference with sha := fun s => .ok (O (bytes s.val)) }

theorem reference_ok (O : Bytes → Block) :
    AllAt O (referenceAt O) (fun p => .ok (O (keyBytes p))) (@runAny) := by
  have h := Prover7.reference_ok
  exact ⟨⟨fun _ => rfl⟩,⟨h.less_eq⟩,⟨h.contains_eq⟩,⟨h.fresh_eq⟩,⟨h.wrapper_eq⟩,⟨h.box_eq⟩,
    ⟨h.reserve_eq⟩,⟨h.truncate_eq⟩,⟨h.clear_eq⟩,⟨h.isErr_eq⟩,⟨h.sort_eq⟩,⟨h.dedup_eq⟩,
    ⟨h.rev32_eq⟩,⟨h.rev8_eq⟩,⟨fun _ => rfl⟩,⟨fun _ _ _ _ => rfl⟩⟩

theorem pinned_iff : PinnedAt sha256Real ↔ Pinned := by
  constructor
  · intro h
    exact ⟨⟨⟨h.sha_eq⟩,h.toArrayLess,h.toContains,h.toFreshInsert,h.toZeroizing,h.toBox27,
      h.toReserve,h.toTruncate,h.toClear,h.toIsErr,h.toSort32,h.toDedup32,h.toReverse32,
      h.toReverse8⟩,⟨h.hashv_eq⟩,h.toIteratorAnySpec⟩
  · intro h
    exact ⟨⟨h.sha_eq⟩,h.toArrayLess,h.toContains,h.toFreshInsert,h.toZeroizing,h.toBox27,
      h.toReserve,h.toTruncate,h.toClear,h.toIsErr,h.toSort32,h.toDedup32,h.toReverse32,
      h.toReverse8,⟨h.hashv_eq⟩,h.toIteratorAnySpec⟩

theorem host_eq {O} (lib : PinnedAt O) :
    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 = pureDigest32 O := by
  have eq := funext lib.hashv_eq
  change ({ coremarkerCopyInst := f5w24_prover.Host.Insts.CoreMarkerCopy,
            digest := fun _ => aspis_prover.host_hashv,
            digest_into := fun _ p _ => aspis_prover.host_hashv p } :
            aspis_core.digest.Digest32 Unit) = _
  rw [eq]
  rfl

#print axioms reference_ok
#print axioms pinned_iff
#print axioms host_eq
end
end V2.Prover9
