# VAULT-CONS round 15 — complete new declarations

Status: target not yet established. These are local source and interface results, not per-root conservation.

## AspisVaultNestedResult15.lean

SHA256 `549ab1f3dd9bb111ef2250c5908892e373dcf7052a65e0490b6c4f7b7a4eaf33`. Complete numbered source, including every hypothesis and final axiom directive:

```text
   1 import AspisVaultNestedGate11
   2 import AspisStateRuntime6
   3 
   4 /-! Round 15: audit the successful-only endpoint domain before applying it to
   5 an invocation rejected by the nested gate. No physical outcome is assumed. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons.Hybrid15
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   9 open AspisRefine.State.Log5 AspisRefine.Pool.Combined30
  10 open AspisRefine.Pool.Faithful31
  11 
  12 theorem nested_not_success15
  13     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  14     (data : Slice U8) (height top : Usize)
  15     (stack : processor.runtime_stack_height_v1 = .ok height)
  16     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  17     (nested : height ≠ top) :
  18     processor.process_instruction program accounts data ≠ .ok (.Ok ()) := by
  19   intro computed
  20   have neq : (height != top) = true := by simpa only [bne_iff_ne] using nested
  21   unfold processor.process_instruction processor.require_transaction_level_invocation_v1 at computed
  22   simp only [stack,constant,Aeneas.Std.bind_ok,Aeneas.Std.lift,
  23     neq,↓reduceIte] at computed
  24   trace_steps computed
  25 
  26 /-- The instrumented process cannot have a successful source log, including
  27 when return-data clearing or another external operation aborts. -/
  28 theorem nested_no_success_log15
  29     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  30     (data : Slice U8) (height top : Usize)
  31     (stack : processor.runtime_stack_height_v1 = .ok height)
  32     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  33     (nested : height ≠ top)
  34     (log : List (Entry processor.SolanaPoolCpiRuntimeV1)) :
  35     processTrace5 program accounts data [] ≠ .ok (.Ok (),log) := by
  36   intro computed
  37   have projected := processTrace5_simulation program accounts data []
  38   rw [computed] at projected
  39   have source : .ok (.Ok ()) = processor.process_instruction program accounts data := by
  40     simpa only [AspisRefine.Pool.Logged28.Projects, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] using projected
  41   exact nested_not_success15 program accounts data height top stack constant nested source.symm
  42 
  43 /-- Complete returned nested source domain: any returned result is an error,
  44 and its computed CPI/WRITE log is empty. No successful-return or error-code
  45 assumption is needed; aborts have no returned-result equation. -/
  46 theorem nested_computed15
  47     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  48     (data : Slice U8) (height top : Usize)
  49     (stack : processor.runtime_stack_height_v1 = .ok height)
  50     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  51     (nested : height ≠ top)
  52     (answer : core.result.Result Unit solana_program_error.ProgramError)
  53     (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
  54     (computed : processTrace5 program accounts data [] = .ok (answer,log)) :
  55     log = [] ∧ ∃ err, answer = .Err err := by
  56   refine ⟨AspisRefine.Pool.VaultConfig.Gate11.nested_no_calls11 program accounts data height top
  57     stack constant nested answer log computed, ?_⟩
  58   cases answer with
  59   | Ok unit =>
  60     cases unit
  61     exact False.elim (nested_no_success_log15 program accounts data height top stack constant nested log computed)
  62   | Err err => exact ⟨err,rfl⟩
  63 
  64 /-- The adopted processor endpoint clause is vacuous on precisely this source
  65 domain. It admits ANY supplied raw node; it does not establish its outcome. -/
  66 theorem nested_faithful_vacuous15
  67     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  68     (data : Slice U8) (height top : Usize)
  69     (stack : processor.runtime_stack_height_v1 = .ok height)
  70     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  71     (nested : height ≠ top)
  72     (u : InvocationPostState) (s : SignedInvocationPostState)
  73     (v : InvocationPostState) (w : WriteDataPostState) (node : Execution21) :
  74     AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w node := by
  75   intro _ log computed
  76   exact False.elim (nested_no_success_log15 program accounts data height top stack constant nested log computed)
  77 
  78 /-- A countermodel to inference from this endpoint clause alone, conditional
  79 only on the actual nested observations and two distinct supplied states. It
  80 is NOT claimed to satisfy the missing source/raw-outcome interpretation. -/
  81 theorem nested_endpoint_gap15
  82     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  83     (data : Slice U8) (height top : Usize)
  84     (stack : processor.runtime_stack_height_v1 = .ok height)
  85     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  86     (nested : height ≠ top)
  87     (u : InvocationPostState) (s : SignedInvocationPostState)
  88     (v : InvocationPostState) (w : WriteDataPostState)
  89     (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
  90     (before after : PhysicalAccountState) (different : after ≠ before) :
  91     let node := Execution21.call ix accounts signers before after true (.atom before after)
  92     AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w node ∧
  93       node.post ≠ node.pre := by
  94   exact ⟨nested_faithful_vacuous15 program accounts data height top stack constant nested u s v w _, different⟩
  95 
  96 set_option pp.fullNames true
  97 set_option pp.piBinderNames true
  98 #check @nested_not_success15
  99 #check @nested_no_success_log15
 100 #check @nested_computed15
 101 #check @nested_faithful_vacuous15
 102 #check @nested_endpoint_gap15
 103 #print axioms nested_not_success15
 104 #print axioms nested_no_success_log15
 105 #print axioms nested_computed15
 106 #print axioms nested_faithful_vacuous15
 107 #print axioms nested_endpoint_gap15
 108 end AspisRefine.Pool.VaultCons.Hybrid15
 109 end
```

## RuntimePoolNestedOutcome15.lean

SHA256 `c33588b75a7e5cd061ce2891bd742af35951c04e37aff13873cb5a2bffbcdf7a`. Complete numbered source, including every hypothesis and final axiom directive:

```text
   1 import AspisVaultNestedResult15
   2 import AspisVaultTraceComplete6
   3 
   4 /-! NAMED PENDING, NOT ADOPTED. Round-15 fallback: only the raw success/source
   5 success implication at a nested Pool frame. No raw-child equality, absence of
   6 children, signer absence, or account endpoint is asserted by this row.
   7 
   8 Motivation: Pool pin 25693841f3e, processor.rs:1087-1100,1248-1265. The gate
   9 precedes every handler. RuntimeStackHeight row 66 and SdkConstant row 30 supply
  10 the deployed height equations. The adopted successful-only endpoint rows do
  11 not link a rejected source invocation to the raw call's success flag.
  12 
  13 Application must identify this very invocation, its actual account infos,
  14 instruction bytes, height and deployed source. Forwarding is unrestricted.
  15 Execution21.post already rolls back a false call; no whole-transaction
  16 RuntimeAtomic6 assertion is added here. -/
  17 noncomputable section
  18 namespace AspisX2
  19 open Aeneas Aeneas.Std AspisRefine.Payment
  20 
  21 /-- At this nested Pool boundary, raw success must imply emitted processor
  22 success. This is the exact rejected-call outcome path missing from the
  23 successful endpoint clause, not a general execution/log correspondence row. -/
  24 def _root_.AspisContracts.RuntimePoolNestedOutcome15
  25     (pool : solana_pubkey.Pubkey) (height top : Usize) : Execution21 → Prop
  26   | .call ix accounts _ _ _ success _ =>
  27       ix.program_id = pool →
  28       processor.runtime_stack_height_v1 = .ok height →
  29       solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  30       height ≠ top → success = true →
  31       processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())
  32   | _ => True
  33 end AspisX2
  34 
  35 namespace AspisRefine.Pool.VaultCons.Hybrid15
  36 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  37 open Trace6
  38 
  39 /-- Failed calls satisfy the proposed implication independently of any
  40 endpoint, body or source equation. This is a logical witness, not adoption. -/
  41 theorem nested_outcome_satisfier15
  42     (pool : solana_pubkey.Pubkey) (height top : Usize)
  43     (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
  44     (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
  45     (body : Execution21) :
  46     AspisContracts.RuntimePoolNestedOutcome15 pool height top
  47       (.call ix accounts signers before tentative false body) := by
  48   intro _ _ _ _ impossible
  49   cases impossible
  50 
  51 /-- Every purported raw-successful nested Pool invocation violates this row
  52 under the adopted height observations, even with an unchanged endpoint. -/
  53 theorem nested_outcome_violator15
  54     (pool : solana_pubkey.Pubkey) (height top : Usize)
  55     (stack : processor.runtime_stack_height_v1 = .ok height)
  56     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  57     (nested : height ≠ top)
  58     (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
  59     (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  60     (before tentative : PhysicalAccountState) (body : Execution21) :
  61     ¬ AspisContracts.RuntimePoolNestedOutcome15 pool height top
  62       (.call ix accounts signers before tentative true body) := by
  63   intro row
  64   exact nested_not_success15 pool accounts ix.data.slice height top stack constant nested
  65     (row program stack constant nested rfl)
  66 
  67 /-- Conditional closure of the ONE nested frame: its effective whole-account
  68 endpoint is its entry, and none of its forwarded descendants contributes a
  69 committed-effect occurrence. No assertion that its raw body is empty. -/
  70 theorem nested_effective_identity15
  71     (pool : solana_pubkey.Pubkey) (height top : Usize)
  72     (stack : processor.runtime_stack_height_v1 = .ok height)
  73     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  74     (nested : height ≠ top)
  75     (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
  76     (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  77     (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
  78     (row : AspisContracts.RuntimePoolNestedOutcome15 pool height top
  79       (.call ix accounts signers before tentative success body))
  80     (path : List Nat) (ancestors : List solana_pubkey.Pubkey) :
  81     success = false ∧
  82       (Execution21.call ix accounts signers before tentative success body).post = before ∧
  83       occurrences6 path ancestors (.call ix accounts signers before tentative success body) = [] := by
  84   cases success with
  85   | false => exact ⟨rfl,rfl,rfl⟩
  86   | true => exact False.elim (nested_outcome_violator15 pool height top stack constant nested
  87       ix program accounts signers before tentative body row)
  88 
  89 set_option pp.fullNames true
  90 set_option pp.piBinderNames true
  91 #check @nested_outcome_satisfier15
  92 #check @nested_outcome_violator15
  93 #check @nested_effective_identity15
  94 #print axioms nested_outcome_satisfier15
  95 #print axioms nested_outcome_violator15
  96 #print axioms nested_effective_identity15
  97 end AspisRefine.Pool.VaultCons.Hybrid15
  98 end
```

