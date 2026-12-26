import Custody7

noncomputable section
namespace V2.Pin7.Registry
open Aeneas Aeneas.Std AspisV2Pool registry
open AspisV2Pool.aspis_statement.pool_v1.verifier_registry
open V2.Pin7.Writes V2.Pin7.Custody
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def Owned (a : AI) (p : PK) : Prop :=
  a.owner = p ∧ a.executable = false ∧ a.is_writable = false ∧ a.is_signer = false

def Read (a : AI) (bytes : Slice U8) : Prop :=
  ∃ ref back, AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok ref,back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok bytes

def Decoded (v2 : Bool) (rs es : Slice U8) (rb eb : U8) : Prop :=
  if v2 then
    ∃ r e, decode_verifier_registry_v2 rs = .ok (.Ok r) ∧
      decode_verifier_registry_entry_v2 es = .ok (.Ok e) ∧ rb = r.bump ∧ eb = e.bump
  else
    ∃ r e, decode_verifier_registry_v1 rs = .ok (.Ok r) ∧
      decode_verifier_registry_entry_v1 es = .ok (.Ok e) ∧ rb = r.bump ∧ eb = e.bump

def Both (v2 : Bool) (pool : PK) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice AI) (sel : VerifierSelectionV1) : Prop :=
  ∃ r e p s rs es rb eb,
    Slice.index_usize accounts 0#usize = .ok r ∧ Slice.index_usize accounts 1#usize = .ok e ∧
    solana_pubkey.Pubkey.new_from_array policy.registry_program = .ok p ∧
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref pool = .ok s ∧
    Owned r p ∧ Owned e p ∧ Read r rs ∧ Read e es ∧ Decoded v2 rs es rb eb ∧
    AspisV2Pool.solana_pubkey.Pubkey.create_program_address
      (Array.make 3#usize [if v2 then POOL_V1_VERIFIER_REGISTRY_V2_SEED else
        POOL_V1_VERIFIER_REGISTRY_SEED, s, (Array.make 1#usize [rb]).to_slice]).to_slice p =
          .ok (.Ok r.key) ∧
    AspisV2Pool.solana_pubkey.Pubkey.create_program_address
      (Array.make 5#usize [if v2 then POOL_V1_VERIFIER_ENTRY_V2_SEED else
        POOL_V1_VERIFIER_ENTRY_SEED, s, sel.profile_binding.to_slice, sel.release_binding.to_slice,
        (Array.make 1#usize [eb]).to_slice]).to_slice p = .ok (.Ok e.key)

private theorem owned {a p bad} (eq : PoolPubkeyEqRow)
    (h : require_readonly_registry_account a p bad = .ok (.Ok ())) : Owned a p := by
  unfold require_readonly_registry_account at h
  pin7takeCall h ne hn
  cases ne
  case true => simp only [↓reduceIte] at h; pin7takeCall h _pe _hp; cases Result.ok_injective h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  iterate 3
    split at h
    · pin7takeCall h _pe _hp; cases Result.ok_injective h
  refine ⟨(pubkey_ne_false_iff eq _ _).mp hn, ?_, ?_, ?_⟩ <;> simp_all only [Bool.not_eq_true]

private theorem actual {seeds p k} (eq : PoolPubkeyEqRow)
    (h : stored_bump_address_matches seeds p k = .ok true) :
    AspisV2Pool.solana_pubkey.Pubkey.create_program_address seeds p = .ok (.Ok k) := by
  obtain ⟨a,hc,he⟩ := registry_match h
  rw [(pubkey_eq_true_iff eq _ _).mp he] at hc
  exact hc

macro "regReject" h:ident : tactic => `(tactic| (
  pin7takeCall $h pe hp
  cases Result.ok_injective $h:ident))

private theorem guard_inv {α ε : Type} {b : Bool} {call : Result ε}
    {rest : Result (core.result.Result α ε)} {v : α}
    (h : (if b then (do let pe ← call; Result.ok (.Err pe)) else rest) = .ok (.Ok v)) :
    rest = .ok (.Ok v) := by
  cases b
  · exact h
  · simp only [↓reduceIte] at h
    regReject h

macro "regFlag" h:ident : tactic => `(tactic| (
  pin7takeCall $h flag hf
  replace $h:ident := guard_inv $h:ident))

macro "regRecord" h:ident value:ident dec:ident readOk:ident derefOk:ident ownerOk:ident : tactic =>
  `(tactic| (
    pin7takeCall $h owner ho
    rcases owner with u | err
    case Err =>
      rw [try_branch_err,bind_ok] at $h:ident
      exact False.elim (from_residual_err_ne_ok _ err _ $h:ident)
    rw [try_branch_ok,bind_ok] at $h:ident
    cases u
    have $ownerOk:ident := ho
    pin7takeCall $h pair $readOk
    obtain ⟨data,back⟩ := pair
    rcases data with ref | err
    case Err => cases Result.ok_injective $h:ident
    pin7takeCall $h bytes $derefOk
    pin7takeCall $h decoded $dec
    pin7takeCall $h mapped hm
    rcases mapped with val | err
    case Err =>
      rw [try_branch_err,bind_ok] at $h:ident
      exact False.elim (from_residual_err_ne_ok _ err _ $h:ident)
    rw [try_branch_ok,bind_ok] at $h:ident
    unfold core.result.Result.map_err at hm
    rcases decoded with $value | err
    case Err =>
      rw [result_bind_eq_ok_iff] at hm
      obtain ⟨_,_,he⟩ := hm
      cases Result.ok_injective he
    have hval := core.result.Result.Ok.inj (Result.ok_injective hm)
    subst val))

macro "regAddress" h:ident ok:ident : tactic => `(tactic| (
  pin7takeCall $h b $ok
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte] at $h:ident
    regReject $h
  simp only [↓reduceIte] at $h:ident))

theorem v2_addresses {pool policy a sel slot accepted} (eq : PoolPubkeyEqRow)
    (h : authenticate_verifier_selection_v2 pool policy a sel slot = .ok (.Ok accepted)) :
    Both true pool policy a sel := by
  unfold authenticate_verifier_selection_v2 at h
  dsimp only at h
  by_cases count : (a.len != 2#usize) = true
  · rw [ite_eq_left count] at h
    split at h <;> cases Result.ok_injective h
  rw [ite_eq_right count] at h
  pin7takeCall h r hr
  pin7takeCall h e he
  pin7takeCall h p hp
  pin7takeCall h loader hl
  regRecord h rv dr rr sr ownr
  pin7takeCall h seed hs
  simp (config := {maxSteps := 200000}) only [lift,bind_ok] at h
  regAddress h ar
  pin7takeCall h _s _hs
  pin7takeCall h _pd _hpd
  pin7takeCall h mapped hm
  rcases mapped with pd | err
  case Err =>
    rw [try_branch_err,bind_ok] at h
    exact False.elim (from_residual_err_ne_ok _ err _ h)
  rw [try_branch_ok,bind_ok] at h
  pin7takeCall h _k _hk
  iterate 3 regFlag h
  pin7takeCall h _imm _himm
  split at h
  case isFalse => regReject h
  regFlag h
  pin7takeCall h _l _hl
  regFlag h
  pin7takeCall h _d _hd
  regFlag h
  regFlag h
  regRecord h ev de re se owne
  regAddress h ae
  exact ⟨r,e,p,seed,_,_,rv.bump,ev.bump,hr,he,hp,hs,owned eq ownr,owned eq owne,
    ⟨_,_,rr,sr⟩,⟨_,_,re,se⟩,by exact ⟨rv,ev,dr,de,rfl,rfl⟩,actual eq ar,actual eq ae⟩

theorem both_formats {pool policy a sel slot accepted} (eq : PoolPubkeyEqRow)
    (h : authenticate_verifier_selection_v1 pool policy a sel slot = .ok (.Ok accepted)) :
    ∃ v2, Both v2 pool policy a sel := by
  unfold authenticate_verifier_selection_v1 at h
  pin7takeCall h _policy _hp
  pin7takeCall h mapped hm
  rcases mapped with u | err
  case Err =>
    rw [try_branch_err,bind_ok] at h
    exact False.elim (from_residual_err_ne_ok _ err _ h)
  rw [try_branch_ok,bind_ok] at h
  pin7takeCall h _mask _hm
  simp (config := {maxSteps := 200000}) only [lift,bind_ok] at h
  by_cases imm : (policy.flags &&& _mask != 0#u8) = true
  · rw [ite_eq_left imm] at h
    exact ⟨true,v2_addresses eq h⟩
  rw [ite_eq_right imm] at h
  by_cases count : (a.len != 2#usize) = true
  · rw [ite_eq_left count] at h
    split at h <;> cases Result.ok_injective h
  rw [ite_eq_right count] at h
  pin7takeCall h r hr
  pin7takeCall h e he
  pin7takeCall h p hp
  regRecord h rv dr rr sr ownr
  pin7takeCall h seed hs
  regAddress h ar
  pin7takeCall h _flag _hf
  pin7takeCall h _k _hk
  iterate 5 regFlag h
  regRecord h ev de re se owne
  regAddress h ae
  exact ⟨false,r,e,p,seed,_,_,rv.bump,ev.bump,hr,he,hp,hs,owned eq ownr,owned eq owne,
    ⟨_,_,rr,sr⟩,⟨_,_,re,se⟩,by exact ⟨rv,ev,dr,de,rfl,rfl⟩,actual eq ar,actual eq ae⟩

#print axioms v2_addresses
#print axioms both_formats
end V2.Pin7.Registry
