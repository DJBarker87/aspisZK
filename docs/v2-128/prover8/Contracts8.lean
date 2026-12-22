import Contracts7

namespace V2.Prover8
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.Prover7
open core.iter.traits.iterator core.ops.function
noncomputable section

abbrev Hashv := Slice (Slice U8) → Result Block
abbrev AnyOp := {S F A : Type} → Iterator S A → FnMut F A Bool → S → F → Result (Bool × S)

/-- The host call in crates/aspis-r1-cost-probe/src/f5w24_prover.rs:16
invokes crates/aspis-prover/src/lib.rs:95–102. The latter feeds each slice
to sha2::Sha256 in order, with the concatenation semantics of
solana_program::hash::hashv. The host fallback for the fast kernel is in
crates/aspis-r1-cost-probe/src/speed_kernels.rs:1103–1106. -/
structure HostHashvIsSha256 (host : Hashv) : Prop where
  hashv_eq : ∀ parts, host parts = Result.ok (sha256Real (keyBytes parts))

def runAny : AnyOp := fun iter pred s f =>
  loop (fun (st : _ × _) => do
    let (a, t) ← iter.next st.1
    match a with
    | none => Result.ok (ControlFlow.done (false, t))
    | some x =>
      let (b, g) ← pred.call_mut st.2 x
      if b then Result.ok (ControlFlow.done (true, t)) else Result.ok (ControlFlow.cont (t, g))) (s, f)

/-- library/core/src/iter/traits/iterator.rs:2897–2900, called at
crates/aspis-statement/src/pool_v1/fee_conservation.rs:74–75. Consume the
first matching element and stop. Pass the updated closure to the next
iteration only after a false result. Exhaustion returns false. -/
structure IteratorAnySpec (op : AnyOp) : Prop where
  any_eq : ∀ {S F A : Type} (it : Iterator S A) (p : FnMut F A Bool) s f,
    op it p s f = runAny it p s f

structure All {S Z E : Type} (l : Library S Z E) (host : Hashv) (op : AnyOp) : Prop
    extends Contracts l, HostHashvIsSha256 host, IteratorAnySpec op

abbrev Pinned := All pinned aspis_prover.host_hashv (@Iterator.any.default)

theorem reference_ok : All reference (fun p => .ok (sha256Real (keyBytes p))) (@runAny) :=
  ⟨Prover7.reference_ok, ⟨fun _ => rfl⟩, ⟨fun _ _ _ _ => rfl⟩⟩

theorem agrees {S Z E} {l : Library S Z E} {host : Hashv} {op : AnyOp}
    (h : All l host op) (parts : Slice (Slice U8)) (s : Slice U8)
    (flat : bytes s.val = keyBytes parts) : host parts = l.sha s := by
  rw [h.hashv_eq, h.sha_eq, flat]

theorem oracle (h : Pinned) : SingleOracle sha256Real :=
  ⟨h.hashv_eq, h.sha_eq, rfl⟩

theorem host_eq (h : Pinned) :
    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 = pureDigest32 sha256Real := by
  have eq := funext h.hashv_eq
  change ({ coremarkerCopyInst := f5w24_prover.Host.Insts.CoreMarkerCopy,
            digest := fun _ => aspis_prover.host_hashv,
            digest_into := fun _ p _ => aspis_prover.host_hashv p } :
            aspis_core.digest.Digest32 Unit) = _
  rw [eq]
  rfl

#print axioms reference_ok
#print axioms agrees
#print axioms oracle
#print axioms host_eq
end
end V2.Prover8
