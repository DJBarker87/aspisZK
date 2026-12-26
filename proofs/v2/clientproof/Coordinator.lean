import Tickets
import Bridge
noncomputable section
namespace V2.ClientProof.Coordinator
open Aeneas Aeneas.Std AspisV2Client f5w24_prover wallet_driver
open Coupling Coupling.Fourteen.Worker Coupling.Fifteen.Client
open V2.ClientProof.Interval (Job Seed Output readByte tickets cuts pos pos_val)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def error : AspisV2Client.verifier.Error → AspisV2Prover.verifier.Error
  | .Parse => .Parse
  | .Semantic => .Semantic
  | .Transcript => .Transcript
  | .Relation => .Relation
  | .Merkle => .Merkle
  | .Query => .Query
  | .Checkpoint => .Checkpoint
  | .Allocation => .Allocation
  | .Rejected => .Rejected
  | .AttemptsExhausted => .AttemptsExhausted
  | .Entropy => .Entropy

abbrev Response := core.result.Result (Output × Array Usize 4#usize) AspisV2Client.verifier.Error
def convert : Response → Retry5.Trial
  | .Ok z => .ok (.Ok z)
  | .Err e => .ok (.Err (error e))

def slice (b : Buffer) : Slice U8 :=
  Slice.from (List.ofFn fun i => UScalar.ofNatCore (b i).toNat (b i).toBitVec.isLt)
    (by rw [List.length_ofFn]; scalar_tac)

def buffer {p : Phase} (j : Job p) : Buffer := fun i => readByte j.out i.val

theorem restore {p : Phase} (j : Job p) : slice (buffer j) = j.out.deref := by
  have h := pos_val p (units p) le_rfl
  obtain ⟨_,front,_,pre,_,_,n⟩ := cuts p j.ws j.bytes j.seed 0#usize (pos (units p))
    (pos (units p)) (Nat.zero_le _) le_rfl j.out j.last j.full
  specialize n j.size
  rw [j.full,Result.ok.injEq] at pre
  have eq := core.result.Result.Ok.inj (congrArg Prod.fst pre)
  change j.out = front at eq
  subst front
  have len : j.out.val.length = 262144 := by
    change _ = ((pos (units p)).val - 0) * stride p at n
    rw [n,h,Nat.sub_zero]
    cases p <;> decide
  apply (Slice.eq_iff _ _).mpr
  simp only [slice,Slice.from_val,alloc.vec.Vec.deref]
  apply List.ext_getElem
  · rw [List.length_ofFn,len]
  intro k hk h'
  rw [List.getElem_ofFn]
  apply UScalar.val_eq_imp
  simp only [buffer,readByte,UScalar.ofNatCore_val_eq,List.getElem?_eq_getElem h',
    Option.getD_some,ProverRefine2.byte_val]

def tag : Phase → U8
  | .c1 => 1#u8
  | .c2 => 2#u8
  | .folded => 3#u8

def Delivered (commit : Selected) {p : Phase} (j : Job p) :=
  invoke commit (tag p) j.bytes j.seed.to_slice = .ok (.Ok j.out)

def Submit (p : Phase) (j : Job p) (next : Slice U8 → Session) : Session :=
  .submit p (sweepOf (tickets p) j) (fun b => next (slice b))

theorem submit (p : Phase) (j : Job p) (next : Slice U8 → Session) (plan : Plan) :
    run plan (Submit p j next) = run plan (next j.out.deref) := by
  rw [Submit,run,sweep]
  change run plan (next (slice (buffer j))) = _
  rw [restore]

def finish (answer : Result Response) : Session :=
  .stop (match answer.match with
    | .ok r => convert r
    | .vis (.fail e) _ => .fail e
    | .div => .div)

abbrev Next (S : Type) :=
  Result (core.result.Result (S × Output × Seed) AspisV2Client.verifier.Error)

def advance {S : Type} {p : Phase} (op : Next S) (j : Job p)
    (next : S → Slice U8 → Session) : Session :=
  match op.match with
  | .ok (.Ok (state,_,_)) => Submit p j (next state)
  | .ok (.Err e) => .stop (.ok (.Err (error e)))
  | .vis (.fail e) _ => .stop (.fail e)
  | .div => .stop .div

def stages (s : CPublic) (tr : CTrace) (seed : Seed)
    (a : Job .c1) (b : Job .c2) (c : Job .folded) : Session :=
  advance (ProverSessionC1.start_attempt s tr seed) a fun x va =>
    advance (x.finish_c1 va) b fun y vb =>
      advance (y.finish_c2 vb) c fun z vc =>
        finish (z.finish_folded vc)

def Submitted {S : Type} {p : Phase} (op : Next S) (j : Job p) (state : S) :=
  ∃ v : Output, v.deref = j.bytes ∧ op = .ok (.Ok (state,v,j.seed))

theorem completed (s : CPublic) (tr : CTrace) (seed : Seed)
    (lo hi : SharedLoPoints) (hash : Host) (commit : Selected)
    (a : Job .c1) (b : Job .c2) (c : Job .folded)
    (x : ProverSessionC1) (y : ProverSessionC2) (z : ProverSessionFolded)
    (reserved : reserve_seed seed = .ok (.Ok (some commit)))
    (first : Submitted (ProverSessionC1.start_attempt s tr seed) a x)
    (second : Submitted (x.finish_c1 a.out.deref) b y)
    (third : Submitted (y.finish_c2 b.out.deref) c z)
    (da : Delivered commit a) (db : Delivered commit b) (dc : Delivered commit c)
    (r : Response) (endCall : z.finish_folded c.out.deref = .ok r) (plan : Plan) :
    wallet_driver.prove_f5w24_attempt s tr lo hi hash seed = .ok r ∧
      convert r = run plan (stages s tr seed a b c) := by
  obtain ⟨u,ua,ea⟩ := first
  obtain ⟨v,vb,eb⟩ := second
  obtain ⟨w,wc,ec⟩ := third
  constructor
  · simp only [Delivered,tag] at da db dc
    simp only [wallet_driver.prove_f5w24_attempt,reserved,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone,
      lift,uncurry,ua,vb,wc,da,db,dc,ea,eb,ec,endCall]
  · simp only [stages,advance,ea,Result.match.ok,submit,eb,ec,endCall,finish]
    rfl

theorem startError (s : CPublic) (tr : CTrace) (seed : Seed)
    (lo hi : SharedLoPoints) (hash : Host) (commit : Selected)
    (a : Job .c1) (b : Job .c2) (c : Job .folded)
    (reserved : reserve_seed seed = .ok (.Ok (some commit)))
    (e : AspisV2Client.verifier.Error)
    (failed : ProverSessionC1.start_attempt s tr seed = .ok (.Err e)) (plan : Plan) :
    wallet_driver.prove_f5w24_attempt s tr lo hi hash seed = .ok (.Err e) ∧
      convert (.Err e) = run plan (stages s tr seed a b c) := by
  constructor
  · simp only [wallet_driver.prove_f5w24_attempt,reserved,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone,
      failed]
  · simp only [stages,advance,Result.match.ok,failed]
    rfl

#print axioms startError

theorem firstError (s : CPublic) (tr : CTrace) (seed : Seed)
    (lo hi : SharedLoPoints) (hash : Host) (commit : Selected)
    (a : Job .c1) (b : Job .c2) (c : Job .folded)
    (reserved : reserve_seed seed = .ok (.Ok (some commit)))
    (x : ProverSessionC1) (first : Submitted (ProverSessionC1.start_attempt s tr seed) a x)
    (da : Delivered commit a)
    (e : AspisV2Client.verifier.Error)
    (failed : x.finish_c1 a.out.deref = .ok (.Err e)) (plan : Plan) :
    wallet_driver.prove_f5w24_attempt s tr lo hi hash seed = .ok (.Err e) ∧
      convert (.Err e) = run plan (stages s tr seed a b c) := by
  obtain ⟨u,ua,ea⟩ := first
  simp only [Delivered,tag] at da
  constructor
  · simp only [wallet_driver.prove_f5w24_attempt,reserved,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone,
      lift,uncurry,ua,da,ea,failed]
  · simp only [stages,advance,Result.match.ok,submit,ea,failed]
    rfl

#print axioms firstError

theorem secondError (s : CPublic) (tr : CTrace) (seed : Seed)
    (lo hi : SharedLoPoints) (hash : Host) (commit : Selected)
    (a : Job .c1) (b : Job .c2) (c : Job .folded)
    (reserved : reserve_seed seed = .ok (.Ok (some commit)))
    (x : ProverSessionC1) (first : Submitted (ProverSessionC1.start_attempt s tr seed) a x)
    (da : Delivered commit a)
    (y : ProverSessionC2) (second : Submitted (x.finish_c1 a.out.deref) b y)
    (db : Delivered commit b)
    (e : AspisV2Client.verifier.Error)
    (failed : y.finish_c2 b.out.deref = .ok (.Err e)) (plan : Plan) :
    wallet_driver.prove_f5w24_attempt s tr lo hi hash seed = .ok (.Err e) ∧
      convert (.Err e) = run plan (stages s tr seed a b c) := by
  obtain ⟨u,ua,ea⟩ := first
  simp only [Delivered,tag] at da
  obtain ⟨v,vb,eb⟩ := second
  simp only [Delivered,tag] at db
  constructor
  · simp only [wallet_driver.prove_f5w24_attempt,reserved,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,
      aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.Insts.CoreCloneClone.clone,
      lift,uncurry,ua,da,ea,vb,db,eb,failed]
  · simp only [stages,advance,Result.match.ok,submit,ea,eb,failed]
    rfl

#print axioms secondError

#print axioms completed
#print axioms restore
#print axioms submit
end V2.ClientProof.Coordinator
