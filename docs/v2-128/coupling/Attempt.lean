import Pointwise
import Columns

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5 V2.Helper3
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_prover aspis_statement.pool_v1.f5w24_types
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (H : MultiRho3.Hash) (p : ZK3.Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (u : InputPair) (a : Tables)
local notation "O" => (block ∘ H)
local notation "alg" => (pureDigest32 O)
local notation "D" => (stmt H p)
local notation "nonce" => (word H p s i 1)
local notation "key" => (word H p s i 4)
local notation "helpers" => (OpenHash.AspisV2Prover.beforeHelpers (host H) (fast H)
  alg u.pub u.trace a.lo a.hi () (block (MultiRho3.attemptSeed H s i)))

/-- Public input and trace, independently of the oracle and master. -/
structure Payment (x : Wire.PublicPayment) (u : InputPair) : Prop where
  valid : PaymentPublic24Valid u.pub.payment
  encoded : ∀ v, PairForestTerminalStatement24.encode_public_bytes u.pub = .ok (.Ok v) →
    ProverRefine2.bytes (alloc.vec.Vec.deref v).val = List.ofFn (Wire.statement x).bytes.bytes
  fp : x.fingerprints = pinnedFingerprints
  variant : match u.pub.payment with
    | .PrivateTransfer _ => rustVariantOf x.data.toStatement =
        aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer
    | .Withdrawal _ => rustVariantOf x.data.toStatement =
        aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal
  index : x.data.toStatement.appendIndex = u.pub.transition.live_snapshot.next_pair_index.val
  wf : Trace24WF u.trace

/-- Intermediate values and equations used by the conditional attempt theorem. -/
structure Execution (e : Fin orderF ≃ F) (t : IOP.Witness M) where
  terminal : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F
  term : TerminalF5W24Spec u.pub terminal
  mat : StateOnlyMaskMaterial
  pr : PreReservedNonce
  built : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () key (attemptContext D nonce) (word H p s i 2)
      { statement_digest := D, mask_nonce := nonce, consumed := false } = .ok (.Ok mat,pr)
  state : ∀ v, helpers = .ok (.Ok v) → TraceStateRefines v.noised.state
    (IOP.Payment.base (Wire.Joint.realTrace t
      (fun j => Coupling.values H p s i e (rustToModelOrder.symm j)) 0))
  sum : SumAt terminal (continueAt helpers
    (OpenHash.V2.ProverRefine4.sumInput (host H) (fast H) alg () u.pub a.lo a.hi))
  replay : ReplayAt alg u.pub () (continueAt helpers
    (OpenHash.V2.ProverRefine4.replayInput (host H) (fast H) alg () u.pub a.lo a.hi))

structure Parts where
  base : Array (Array M31 1024#usize) 27#usize
  d : Array Quintic 1024#usize
  h1 : Array Quintic 1024#usize
  h2 : Array Quintic 1024#usize
  sem : alloc.vec.Vec U8
  ood : Bytes
  inactive : Bytes
  c0 : Bytes
  c1 : Bytes
  final : Bytes
  cert : Bytes
  root : Block
  q : alloc.vec.Vec Decic
  len : q.val.length = 256
  indices : Fin 21 → Line₁

def Layout (v : alloc.vec.Vec U8) (b : Parts) : Prop :=
  AttemptWireOk O (word H p s i 7) (word H p s i 8) (word H p s i 9) v
    b.base b.d b.h1 b.h2 b.sem b.ood b.inactive b.c0 b.c1 b.final b.cert b.root b.q b.len b.indices

def Classified (r : Retry5.Trial) : Prop :=
  r = .ok (.Err .Rejected) ∨ r = .ok (.Err .Transcript) ∨
    ∃ v ranks b, r = .ok (.Ok (v,ranks)) ∧ Layout H p s i v b

theorem classify (lib : Prover11.Pinned11) (e : Fin orderF ≃ F)
    (x : Wire.PublicPayment) (pay : Payment x u) (t : IOP.Witness M)
    (ok : (MultiRho3.permSeed MultiRho3.traceOrder e (Wire.statement x).bytes
      (H (List.ofFn (Wire.statement x).bytes.bytes)) H s).ok i = true)
    (run : Execution H (Wire.statement x).bytes s i u a e t) :
    Classified H (Wire.statement x).bytes s i (trial H u.pub u.trace s a.lo a.hi i) := by
  let P := (Wire.statement x).bytes
  have fp : P.fingerprints = pinnedFingerprints := pay.fp
  have nz := nonzero H P s i e ok
  obtain ⟨count,noise⟩ := sequence H P s i e fp ok
  have cols := allColumns H P s i e fp ok
  have trees := treeSalts H P s i fp
  obtain ⟨res,eq,ans⟩ :=
    OpenHash.V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid (host H) (fast H)
      alg () O ⟨pureDigest32_spec _, fun _ => rfl⟩
      lib.less_eq lib.contains_eq lib.fresh_eq lib.wrapper_eq lib.box_eq lib.reserve_eq
      lib.truncate_eq lib.clear_eq lib.isErr_eq lib.sort_eq lib.dedup_eq lib.rev32_eq lib.rev8_eq
      u.pub pay.valid x.data.toStatement t (fun j => Coupling.values H (Wire.statement x).bytes s i e (rustToModelOrder.symm j))
      pay.variant pay.index run.terminal run.term u.trace pay.wf a.lo a.hi a.invLo a.invHi
      (block (MultiRho3.attemptSeed H s i)) (stmt H P) (word H P s i 1) (word H P s i 3)
      (word H P s i 2) (fun v h _ => derived H P s i _ (pay.encoded v h))
      (contextBytes H P s i) rfl (word H P s i 4) (fun v h => binding H P s i fp _ (pay.encoded v h))
      (salt H P s i 125#u8) (word H P s i 7) (word H P s i 8) (word H P s i 9)
      rfl trees.1 trees.2.1 trees.2.2 nz.1 nz.2 run.mat run.pr run.built (List.ofFn (Coupling.values H P s i e)) count
      noise (cols _ (List.Mem.head _)) (cols _ (.tail _ (.head _)))
      (cols _ (.tail _ (.tail _ (.head _)))) (by simpa only [List.getElem?_ofFn,Fin.isLt,dite_eq_left,Fin.eta,Option.getD_some] using run.state) run.sum run.replay
  unfold Classified trial
  rw [eq]
  rcases ans with hr | ht | ⟨v,r,b,d,h,k,m,o,z,c,f,y,j,g,q,l,is,ok,layout⟩
  · exact .inl (congrArg _ hr)
  · exact .inr (.inl (congrArg _ ht))
  · exact .inr (.inr ⟨v,r,⟨b,d,h,k,m,o,z,c,f,y,j,g,q,l,is⟩,congrArg _ ok,layout⟩)

#print axioms classify
end V2.Coupling
