import Client15
import Builder
namespace V2.ClientProof
open Aeneas Aeneas.Std AspisV2Client f5w24_prover.client_wallet
open aspis_statement.pool_v1.f5w24_types
open Coupling Coupling.Fifteen.Client Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded
open ZK3.Campaign.Seeded.Online
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

inductive Args where
  | send (p : PrivateTransferPublic24) (input : PairInputNoteWitness24)
      (recipient change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8) (seq : U64)
  | withdraw (p : WithdrawalPublic24) (input : PairInputNoteWitness24)
      (change : OutputNoteWitness24) (live : PairLiveSnapshot24) (lane : U8) (seq : U64)

abbrev Built := core.result.Result (CTrace × CPublic) Unit
noncomputable def call : Args → Result Built
  | .send p x r c t l n => transfer p x r c t l n
  | .withdraw p x c t l n => withdrawal p x c t l n

def decode : Built → Option InputPair
  | .Ok (tr,s) => some ⟨statement s,trace tr⟩
  | .Err _ => none

def clientColumn (t : CTrace) (c : Fin 27) :=
  if hc : c.val < 24 then t.state.val[c.val]'(by rw [t.state.property]; exact hc)
  else t.aux.val[c.val-24]'(by rw [t.aux.property]; change _ < 3; omega)

theorem column_eq (t : CTrace) (s : CPublic) (c : Fin 27) :
    column ⟨statement s,trace t⟩ c = clientColumn t c := rfl

def Origin (a : Args) (t : CTrace) (s : CPublic) :=
  match a with
  | .send p _ _ _ live lane n => publishes (.PrivateTransfer p) live lane n t s
  | .withdraw p _ _ live lane n => publishes (.Withdrawal p) live lane n t s

theorem origin (a : Args) (t : CTrace) (s : CPublic) (ok : call a = .ok (.Ok (t,s))) :
    Origin a t s := by
  cases a with
  | send => exact transfer_statement _ _ _ _ _ _ _ _ _ ok
  | withdraw => exact withdrawal_statement _ _ _ _ _ _ _ _ ok

variable {I : Type} (args : I → Args) (pub : I → Wire.PublicPayment)
    (rows : I → R3.Witness.Rows) (t : I → CTrace) (s : I → CPublic)

-- The exact remaining equations on the original client representations.
theorem build_iff :
    build call args decode pub (fun j => ⟨statement (s j),trace (t j)⟩) rows ↔
    ∀ j, call (args j) = .ok (.Ok (t j,s j)) ∧
      (∃ v, (s j).encode_public_bytes = .ok (.Ok v) ∧
        ProverRefine2.bytes v.val = List.ofFn (Wire.statement (pub j)).bytes.bytes) ∧
      ∀ c, (clientColumn (t j) c).val.length = 1024 ∧
        ∀ r : Fin 1024, ∃ x, (clientColumn (t j) c).val[r.val]? = some x ∧
          x.val < 2147483647 ∧ (x.val : Sound.M) = rows j c r := by
  simp only [build,encode,column_eq]
  apply forall_congr'
  intro j
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨ret,e,h⟩
    cases ret with
    | Err => cases h
    | Ok z =>
      obtain ⟨tr,st⟩ := z
      have p := congrArg (Option.map (fun x => unstatement x.pub)) h
      have q := congrArg (Option.map (fun x => untrace x.trace)) h
      simp only [decode,Option.map_some,statement_roundtrip,trace_roundtrip,Option.some.injEq] at p q
      rwa [← p,← q]
  · intro h
    exact ⟨_,h,rfl⟩

#print axioms column_eq
#print axioms origin
#print axioms build_iff
end V2.ClientProof
