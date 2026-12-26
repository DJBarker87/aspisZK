import Seeds7
import Evaluation7
import Prover5End

namespace V2.Prover7.Withdrawal
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.ProverRefine5.End
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def lo (lib : Contracts pinned) := (tables lib.rev32_eq).choose
def hi (lib : Contracts pinned) := (tables lib.rev32_eq).choose_spec.choose

def helperCall (lib : Contracts pinned) :=
  beforeHelpers alg stmt (trace recovered) (lo lib) (hi lib) () master

def sumCall (lib : Contracts pinned) :=
  continueAt (helperCall lib) (sumInput alg () stmt (lo lib) (hi lib))

def replayCall (lib : Contracts pinned) :=
  continueAt (helperCall lib) (replayInput alg () stmt (lo lib) (hi lib))

def layout (proof : alloc.vec.Vec U8) : Prop :=
  ∃ (base : Array (Array M31 1024#usize) 27#usize)
    (d h1 h2 : Array Quintic 1024#usize) (sem : alloc.vec.Vec U8)
    (ood inactive c0 c1 final cert : Bytes) (root : Block)
    (q : alloc.vec.Vec Decic) (hq : q.val.length = 256) (is : Fin 21 → Line₁),
    AttemptWireOk sha256Real (tree aspis_core.r0.merkle.C1_TAG)
      (tree aspis_core.r0.merkle.C2_TAG) (tree 114#u8) proof base d h1 h2
      sem ood inactive c0 c1 final cert root q hq is

theorem size {proof} (ok : layout proof) : proof.val.length = 65372 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := ok
  exact h.1

/-- Specialisation of the single-attempt theorem to the linked withdrawal.
The hypotheses still include the arithmetic and replay obligations. -/
theorem attempt_layout (lib : Contracts pinned)
    (hterm : TerminalF5W24Spec stmt (terminal statement))
    (hn : nonce ≠ zeroBlk) (hl : leaf ≠ zeroBlk)
    (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (run : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy
      { statement_digest := digest0, mask_nonce := nonce, consumed := false } =
      Result.ok (.Ok mat,pr))
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq sha256Real (salt 126#u8) 8246 0 = some (ms,cnt))
    (d : drawn maskDDomain) (h1 : drawn h1PadDom) (h2 : drawn h2PadDom)
    (a : SumIn) (reached : sumCall lib = .ok (.Ok a))
    (permD : ∀ j : Fin 1024, a.dc.val[j.val]'(by rw [a.dc.property]; exact j.isLt) =
      a.cols.d.val[(Payment.swapDigits j).val]'(by rw [a.cols.d.property]; exact (Payment.swapDigits j).isLt))
    (rows : ∀ r j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) r j = 0)
    (sums : ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0)
    (rep : ReplayAt alg stmt () (replayCall lib)) :
    ∃ res, prove_f5w24_attempt alg stmt (trace recovered) (lo lib) (hi lib) () master = .ok res ∧
      (res = .Err .Rejected ∨ res = .Err .Transcript ∨
       ∃ proof ranks, res = .Ok (proof,ranks) ∧ layout proof) := by
  have tbl := (tables lib.rev32_eq).choose_spec.choose_spec
  have tr := at_helpers lib hn hl mat pr run ms cnt seq d h1 h2 (lo lib) (hi lib)
  have sc : SumAt (terminal statement) (sumCall lib) :=
    ⟨a,reached,conditions statement a permD rows sums⟩
  obtain ⟨res,eq,ans⟩ := prove_f5w24_attempt_refines_wire_of_valid alg () sha256Real
    ⟨pureDigest32_spec _,lib.sha_eq,rfl⟩ lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq
    lib.box_eq lib.reserve_eq lib.truncate_eq lib.clear_eq lib.isErr_eq lib.sort_eq lib.dedup_eq
    lib.rev32_eq lib.rev8_eq stmt valid statement (witness (clean recovered))
    (fun j => ms[(rustToModelOrder.symm j).val]?.getD 0) variant.1 variant.2
    (terminal statement) hterm (trace recovered) input_wf (lo lib) (hi lib)
    tbl.2.2.1 tbl.2.2.2 master digest0 nonce leaf entropy
    (fun v hv _ => by
      obtain ⟨s,n,l,e,_⟩ := derive v hv
      exact ⟨s,n,l,e⟩)
    contextBytes rfl binding (fun v hv => (derive v hv).2.2.2.2)
    (salt 125#u8) (tree aspis_core.r0.merkle.C1_TAG) (tree aspis_core.r0.merkle.C2_TAG)
    (tree 114#u8) rfl rfl rfl rfl hn hl mat pr run ms cnt seq d h1 h2 tr sc rep
  refine ⟨res,eq,?_⟩
  rcases ans with hr | ht | ⟨p,r,b,dc,hc,kc,s,o,i,c0,c1,f,c,root,q,hq,is,ok,wire⟩
  · exact .inl hr
  · exact .inr (.inl ht)
  · exact .inr (.inr ⟨p,r,ok,b,dc,hc,kc,s,o,i,c0,c1,f,c,root,q,hq,is,wire⟩)

#print axioms size
#print axioms attempt_layout
end
end V2.Prover7.Withdrawal
