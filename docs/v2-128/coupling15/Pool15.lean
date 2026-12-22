import Sites15
noncomputable section
namespace V2.Coupling.Fifteen.Pool
open Aeneas Aeneas.Std AspisV2Pool pair_forest_w24
open Refine Sound.RO Sound.RO.Exchange
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
set_option autoImplicit false

abbrev Slices := Slice (Slice U8)
def hash (parts : Slices) := do
  let h ← AspisV2Pool.solana_sha256_hasher.hashv parts
  AspisV2Pool.solana_hash.Hash.to_bytes h

def agrees (H : MultiRho3.Hash) :=
  ∀ parts, hash parts = .ok (block (H (keyBytes parts)))

abbrev Parsed := core.result.Result Slices solana_program_error.ProgramError
def resume (d : Block) : Parsed → Check15
  | .Err e => .ok (.Err e)
  | .Ok a => check15 d a

def cut (d : Block) (pre : Result Parsed) (res : Check15) :=
  res = Std.bind pre (resume d)

private theorem bindCut {A : Type} {x : Result A} {f : A → Result Parsed}
    {g : A → Check15} {d : Block} (p : ∀ a, cut d (f a) (g a)) :
    cut d (Std.bind x f) (Std.bind x g) := by
  unfold cut at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext p)

private theorem early {d : Block} (e : solana_program_error.ProgramError) :
    cut d (.ok (.Err e)) (.ok (.Err e)) := by
  unfold cut
  rw [bind_ok]
  rfl

local macro "take15 " n:num " as " x:ident : tactic =>
  `(tactic| iterate $n
      refine bindCut ?_
      intro $x:ident)
local macro "error15" : tactic =>
  `(tactic| (refine bindCut ?_; intro e; exact early e))
private theorem fork {p : Prop} [Decidable p] {a b : Result Parsed} {x y : Check15} {d : Block}
    (left : cut d a x) (right : cut d b y) : cut d (if p then a else b) (if p then x else y) := by
  by_cases hp : p <;> simp [hp,left,right]
local macro "guard15" : tactic =>
  `(tactic| (refine fork ?_ ?_; · error15))

theorem carrier (s : Slice U8) (p : Block) (w : Bool) (d : Block) :
    cut d (inspect15 s p w d) (pair_forest.check_delivery_carrier_bytes_v1 s p w d) := by
  unfold inspect15 pair_forest.check_delivery_carrier_bytes_v1
  guard15
  take15 2 as opt
  cases opt
  case none => error15
  guard15
  take15 1 as r
  cases r
  case none => error15
  take15 4 as b
  guard15
  take15 2 as q
  cases q
  case none => error15
  take15 4 as a
  guard15
  guard15
  guard15
  take15 6 as c
  guard15
  take15 1 as i
  guard15
  take15 1 as j
  guard15
  take15 1 as k
  guard15
  take15 2 as parts
  unfold cut
  rw [bind_ok]
  rfl

def markerKey (master : Slice U8) (nf : Array U8 40#usize) :=
  Array.to_slice (Array.make 3#usize [Array.to_slice NULLIFIER_MARKER_24_SEED_DOMAIN,
    master,Array.to_slice nf])

def bindingKey (a b c d : Block) (lane : U8) (cp live : U64) (pay : Array U8 316#usize) :=
  Array.to_slice (Array.make 9#usize [tag15,Array.to_slice a,Array.to_slice b,
    Array.to_slice c,Array.to_slice d,Array.to_slice (Array.make 1#usize [lane]),
    Array.to_slice (core.num.U64.to_le_bytes cp),
    Array.to_slice (core.num.U64.to_le_bytes live),Array.to_slice pay])

variable (H : MultiRho3.Hash)
theorem marker (spec : agrees H) (m : solana_pubkey.Pubkey) (nf : Array U8 40#usize)
    (s : Slice U8) (h : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m = .ok s) :
    pool_v1_pair_forest_marker_seed_24 m nf =
      nullifier.pack_pool_v1_pair_forest_marker_seed_v1 (block (H (keyBytes (markerKey s nf)))) := by
  have eq := spec (markerKey s nf)
  unfold hash at eq
  obtain ⟨v,read,bytes⟩ := V2.Prover8.Term.bind_result eq
  unfold pool_v1_pair_forest_marker_seed_24
  simp only [bind_lift,h,bind_ok]
  unfold markerKey at read
  rw [read,bind_ok,bytes,bind_ok]

theorem bindings (sha : SHA (block ∘ H)) (spec : agrees H)
    (a b c d : Block) (lane : U8) (cp live : U64) (pay : Array U8 316#usize) :
    let expected := block (H (keyBytes (bindingKey a b c d lane cp live pay)))
    AspisV2.r1_pool_adapter_w24.binding_24 a b c d lane cp live pay = .ok expected ∧
    binding_24 a b c d lane cp live (Array.to_slice pay) = .ok expected := by
  intro expected
  constructor
  · unfold AspisV2.r1_pool_adapter_w24.binding_24
    simp only [bind_lift]
    exact sha (bindingKey a b c d lane cp live pay)
  · unfold binding_24
    simp only [bind_lift]
    exact spec (bindingKey a b c d lane cp live pay)
#print axioms carrier
#print axioms marker
#print axioms bindings
end V2.Coupling.Fifteen.Pool
