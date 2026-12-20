import E2EPortHNightPrepareSha

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

variable {digest : Parts → Result DigestBytes}

@[irreducible] private def Bounded {α : Type} (digest : Parts → Result DigestBytes)
    (p : Trace α) (n : Nat) : Prop :=
  (eval digest p).1.length ≤ n

private theorem bounded_lift {α : Type} (r : Result α) (n : Nat) :
    Bounded digest (Trace.lift r) n := by
  unfold Bounded
  exact Nat.zero_le n

private theorem bounded_pure {α : Type} (a : α) (n : Nat) :
    Bounded digest (pure a : Trace α) n := bounded_lift (.ok a) n

private theorem bounded_bind {α β : Type} (p : Trace α) (k : α → Trace β)
    (n m : Nat) (head : Bounded digest p n) (tail : ∀ a, Bounded digest (k a) m) :
    Bounded digest (p >>= k) (n + m) := by
  unfold Bounded at head tail ⊢
  change (eval digest (Trace.bind p k)).1.length ≤ n + m
  unfold Trace.bind
  rw [AspisV8R19.OracleProgramOps.eval_bind]
  dsimp only
  rcases AspisE2E.PoolCostF.result_trichotomy (outcome digest p) with
    ⟨a, h⟩ | ⟨e, h⟩ | h
  · have h' : (eval digest p).2 = .ok a := h
    simp only [h', List.length_append]
    change (eval digest p).1.length + (eval digest (k a)).1.length ≤ n + m
    exact Nat.add_le_add head (tail a)
  · have h' : (eval digest p).2 = .fail e := h
    simpa [h', eval] using Nat.le_trans head (Nat.le_add_right n m)
  · have h' : (eval digest p).2 = .div := h
    simpa [h', eval] using Nat.le_trans head (Nat.le_add_right n m)

private theorem bounded_after_lift {α β : Type} (r : Result α) (k : α → Trace β)
    (n : Nat) (tail : ∀ a, Bounded digest (k a) n) :
    Bounded digest (Trace.lift r >>= k) n := by
  simpa only [Nat.zero_add] using bounded_bind (Trace.lift r) k 0 n (bounded_lift r 0) tail

private theorem bounded_after_query {α β : Type} (p : Trace α) (k : α → Trace β)
    (n : Nat) (head : Bounded digest p 1) (tail : ∀ a, Bounded digest (k a) n) :
    Bounded digest (p >>= k) (n + 1) := by
  simpa only [Nat.add_comm 1 n] using bounded_bind p k 1 n head tail

private theorem bounded_if {α : Type} (c : Prop) [Decidable c] (p q : Trace α)
    (n : Nat) (yes : Bounded digest p n) (no : Bounded digest q n) :
    Bounded digest (if c then p else q) n := by
  by_cases h : c
  · simpa only [ite_eq_left h] using yes
  · simpa only [ite_eq_right h] using no

private theorem marker_seed_count (master : solana_pubkey.Pubkey) (nf : DigestBytes) :
    Bounded digest (markerSeed master nf) 1 := by
  unfold markerSeed
  change Bounded digest ((Trace.lift _ : Trace _) >>= _) 1
  apply bounded_after_lift
  intro bytes
  change Bounded digest (query (markerParts bytes nf) >>= _) 1
  exact bounded_bind _ _ 1 0 (by unfold Bounded; exact Nat.le_refl 1) (fun answer => bounded_lift _ 0)

private theorem delivery_count (sysvarData : Slice U8) (program : DigestBytes)
    (withdrawal : Bool) (expected : DigestBytes) :
    Bounded digest (delivery sysvarData program withdrawal expected) 1 := by
  unfold Bounded
  rw [delivery_log]
  split
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

local macro "bound_steps" law:tacticSeq : tactic => `(tactic|
  repeat' first
    | ($law)
    | (apply bounded_after_lift; intro arg)
    | apply bounded_if
    | apply bounded_pure
    | apply bounded_lift
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
    | split)

private theorem marker_address_count (program master : solana_pubkey.Pubkey) (nf : DigestBytes) :
    Bounded digest (markerAddress program master nf) 1 := by
  unfold markerAddress
  bound_steps
    (apply bounded_after_query
     case' head => apply marker_seed_count
     case' tail => intro seed)

private theorem plan_marker_count (program : solana_pubkey.Pubkey)
    (account : solana_account_info.AccountInfo)
    (marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1) :
    Bounded digest (planMarker program account marker) 1 := by
  unfold planMarker
  bound_steps
    (apply bounded_after_query
     case' head => apply marker_address_count
     case' tail => intro result)

private theorem require_delivery_count (program : solana_pubkey.Pubkey)
    (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    Bounded digest (requireDelivery program sysvar request) 1 := by
  unfold requireDelivery
  cases request.public <;> bound_steps (apply delivery_count)

/-- Preparation issues at most two direct hashv requests in the staged
translation, through delivery then marker planning. The cap holds for
every interpreter response and every returned outcome. -/
theorem prepareTerminal_directReads {R : Type} (digest : Parts → Result DigestBytes)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime : R) :
    (eval digest (prepareTerminal inst program accounts inputs rent runtime)).1.length ≤ 2 := by
  rw [← Bounded]
  unfold prepareTerminal
  bound_steps
    (apply bounded_after_query
     case' head =>
       first | apply require_delivery_count | apply plan_marker_count
     case' tail => intro result)

/-- Reinterpret direct reads over the shared byte-string oracle with
their multiplicities intact. -/
theorem prepareTerminal_oracleReads {R : Type} (H : Oracle)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime : R) :
    (eval H (oracleProgram (prepareTerminal inst program accounts inputs rent runtime))).1.length ≤ 2 := by
  rw [oracleProgram_eval]
  simp only [List.length_map]
  apply prepareTerminal_directReads

#print axioms prepareTerminal_directReads
#print axioms prepareTerminal_oracleReads

end AspisE2E.PortH.Night.Sha
