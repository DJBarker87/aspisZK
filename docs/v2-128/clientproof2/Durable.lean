import Ledger
import Hooks15

noncomputable section
namespace V2.ClientProof.Store
open Aeneas Aeneas.Std Coupling Coupling.R3 Coupling.Fourteen Coupling.Fifteen.Client
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online
open AspisV2Client.f5w24_prover.wallet_driver
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

-- The disk argument denotes the last committed records under exclusive access.
-- A single append transition includes persistence and recovery on reopen.
structure DurableStorage where
  reopen : Disk → Result Disk
  append : Disk → Bytes → Result Disk
  exactRead : ∀ d, reopen d = .ok d
  atomic : ∀ d r, append d r = .ok (d ++ [r])

inductive Backend where
  | browser
  | cli

def physical : Backend → Disk → Disk
  | .browser, d => d
  | .cli, d => d.map (List.take 64)

def frame (H : MultiRho3.Hash) (k : Key) (d : Disk) : Backend → Bytes
  | .browser => record80 H (d.flatten.length / 80) k
  | .cli => pair k

def reads (k : Key) (d : Disk) : Backend → List Bytes
  | .browser => [payload (d.flatten.length / 80) k]
  | .cli => []

abbrev Reply := core.result.Result (Option Selected) AspisV2Client.verifier.Error
abbrev Seed := Array U8 32#usize
variable (H : MultiRho3.Hash) (io : DurableStorage) (b : Backend) (mode : Option Selected)

-- Stateful interpretation of wallet_driver.reserve_seed with the installed digest.
def handle (installed : Digest) (d : Disk) (seed : Seed) :
    Result (Reply × Disk × List Bytes) := do
  let file ← io.reopen d
  let k := (installed, ProverRefine2.value seed)
  if lookup file k then Result.ok (.Err .Entropy,file,[])
  else
    let after ← io.append file (frame H k file b)
    let reopened ← io.reopen after
    Result.ok (.Ok mode,reopened,reads k file b)

theorem physicalHas (d : Disk) (k : Key) :
    lookup (physical b d) k = true ↔ has d k := by
  rw [member]
  cases b with
  | browser => rfl
  | cli => simp [has,scan,physical,List.map_map,Function.comp_def,List.take_take]

theorem callback (d : Disk) (hd : Valid H d) (k : Key) :
    handle H io b mode k.1 (physical b d) (block k.2) =
    if has d k then .ok (.Err .Entropy,physical b d,[])
    else .ok (.Ok mode,physical b (d ++ [record80 H d.length k]),
      match b with
      | .browser => [payload d.length k]
      | .cli => []) := by
  simp only [handle,io.exactRead,bind_ok,Coupling.roundtrip,physicalHas,io.atomic]
  split
  · rfl
  cases b with
  | browser =>
    simp only [physical,reads,frame,(invariant H d hd).1,Nat.mul_div_cancel _ (by decide : 0 < 80)]
  | cli =>
    have cut : (record80 H d.length k).take 64 = pair k := by
      rw [record80,payload,List.append_assoc,← (sizes H d.length k).1,List.take_left]
    simp only [physical,List.map_append,List.map_singleton,cut,frame,reads]

-- COUPLING15 accounts for the browser's checksum calls.
def browser (d : Disk) (k : Key) : Result (Bool × Disk × List Bytes) := do
  let (reply,file,log) ← handle H io .browser mode k.1 d (block k.2)
  match reply with
  | .Ok _ => Result.ok (true,file,log)
  | .Err _ => Result.ok (false,file,log)

theorem implemented :
    reservation H Prod.mk (fun x => browser H io mode x.1 x.2) id (Valid H) := by
  refine ⟨.empty,?_⟩
  intro d hd k
  have e := callback H io .browser mode d hd k
  simp only [physical] at e
  refine ⟨reserve H d k,?_,rfl,?_⟩
  · simp only [browser,e,Fifteen.Client.reserve]
    split <;> simp only [bind_ok,uncurry]
  · simp only [id,Fifteen.Client.reserve]
    split
    · exact hd
    · exact .push k hd (by assumption)

theorem log (n : Nat) (x : Fin n → Step) (d : Disk) (hd : Valid H d) :
    execute (browser H io mode) n x d = .ok (reserveRun H n x d) := by
  simpa only [id,Std.bind_pure] using
    Fifteen.Client.reserved H (implemented H io mode) n x d hd

-- The translated driver propagates refusal before starting either prover.
open AspisV2Client.f5w24_prover
theorem refusal (p t lo hi hash seed)
    (h : reserve_seed seed = .ok (.Err .Entropy)) :
    wallet_driver.prove_f5w24_attempt p t lo hi hash seed = .ok (.Err .Entropy) := by
  rw [wallet_driver.prove_f5w24_attempt,h,bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

#print axioms callback
#print axioms implemented
#print axioms log
#print axioms refusal
end V2.ClientProof.Store
