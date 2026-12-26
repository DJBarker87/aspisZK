import WalletTransition
import PaymentBridge11

noncomputable section
namespace V2.Coupling.R3.Builder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO
open ProverRefine2 ProverRefine4 Prover8.Term
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem field (x : M) : CanonM31 (word x) ∧ absM31 (word x) = x :=
  ⟨x.val_lt, ZMod.natCast_zmod_val x⟩

theorem digest (d : Payment.Digest) : DigestM31Match (row d) d := by
  intro k
  refine ⟨word (d k),?_,field _⟩
  simp only [row,valArr,List.getElem?_ofFn,dite_eq_left (show k.val < (10#usize).val from k.isLt),Fin.eta]

theorem addressOf (a : Payment.Address) : Wallet.address (addr32 a) = a := by
  funext j
  apply Fin.ext
  simp only [Wallet.address,addr32,valArr,List.getElem_ofFn]
  rfl

theorem frontier (f : ℕ → Payment.Digest) (j : Fin 20) :
    ∃ b, (front f).val[j.val]? = some b ∧ DigestM31Match b (f j.val) := by
  refine ⟨_,?_,digest _⟩
  simp only [front,valArr,List.getElem?_ofFn,dite_eq_left (show j.val < (20#usize).val from j.isLt)]

variable (x : Wire.PublicPayment)
local notation "a" => (Context7.pinned x)
local notation "d" => (x.data)

theorem statementMatch : StatementMatch (pub x) (d).toStatement := by
  refine ⟨?_,rfl,digest _,frontier _,frontier _⟩
  by_cases h : x.data.transfer = true <;> simp only [pub,variant,h,ite_true]
  · exact ⟨trivial,(field _).1,(field _).2,(field _).1,(field _).2,
    digest _,digest _,digest _,digest _⟩
  · exact ⟨trivial,(field _).1,(field _).2,(field _).1,(field _).2,
    (field _).1,(field _).2,digest _,digest _,digest _⟩

theorem fields : Universal.PublicFields a (pub x) := by
  apply Wallet.mappedFields
  refine ⟨statementMatch x,?_,addressOf _,addressOf _,rfl,rfl,?_,rfl⟩
  · simp only [pub,variant]
    split
    · exact ⟨addressOf _,addressOf _,addressOf _⟩
    · exact ⟨addressOf _,addressOf _,addressOf _,addressOf _⟩
  · intro v h
    obtain ⟨out,ho,e,_⟩ := encoding x
    rw [ho] at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact e.trans (Wire.statementBytes x)

#print axioms statementMatch
#print axioms fields
end V2.Coupling.R3.Builder
