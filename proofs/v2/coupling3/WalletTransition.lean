import WalletFields
import Validate9

noncomputable section
namespace V2.Coupling.Wallet
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.IOP Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 Prover8.Term
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.poseidon24 ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

open Lean in
run_cmd do
  for (m,d,n) in [(`Semantic9,`V2.Prover8.Term.empty_roots_match,`roots),
      (`Validate9,`V2.Prover9.partialEqArray_refl_ne,`reflNe)] do
    let env ← getEnv
    let decl := if env.contains (mkPrivateNameCore m d) then mkPrivateNameCore m d
      else mkPrivateNameCore (`src ++ m) d
    unless env.contains decl do throwError "missing {decl}"
    modifyEnv fun env => Lean.addAlias env (`V2.Coupling.Wallet ++ n) decl

abbrev Row := Array aspis_core.field.M31 10#usize

theorem unique {a b : Row} {d : Payment.Digest}
    (ha : DigestM31Match a d) (hb : DigestM31Match b d) : a = b := by
  rw [Array.eq_iff]
  apply List.ext_getElem
  · rw [a.property,b.property]
  intro k hk hk'
  let j : Fin 10 := ⟨k,by rw [a.property] at hk; exact hk⟩
  obtain ⟨x,ex,cx,vx⟩ := ha j
  obtain ⟨y,ey,cy,vy⟩ := hb j
  rw [List.getElem?_eq_getElem hk] at ex
  rw [List.getElem?_eq_getElem hk'] at ey
  rw [Option.some.inj ex,Option.some.inj ey]
  exact UScalar.eq_of_val_eq ((scalar cx vx).trans (scalar cy vy).symm)

theorem empty (i : Fin 20) :
    ∃ a, PAIR_EMPTY_ROOTS_24.val[i.val]? = some a ∧ DigestM31Match a (Payment.emptyAt i.val) := by
  obtain ⟨a,eq,h⟩ := roots i
  refine ⟨a,eq,?_⟩
  intro k
  obtain ⟨m,em,c,v⟩ := h k
  refine ⟨m,em,c,?_⟩
  apply (algebraMap M F).injective
  rw [Payment.emptyAt,map_natCast]
  exact v

theorem bit (idx : U64) (j : Usize) (hj : j.val < 20) :
    (U64.wrapping_shr idx (UScalar.cast .U32 j) &&& 1#u64) = 0#u64 ↔
      idx.val.testBit j.val = false := by
  have h : (UScalar.cast .U32 j).val = j.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 j (by change j.val < 4294967296; omega)
  have eq (t : U64) : t = 0#u64 ↔ t.val = 0 :=
    ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  rw [eq,u64_and1_val,Prover8.Term.u64_shr_val _ _ (by rw [h]; omega),
    h,Nat.testBit,Nat.shiftRight_eq_div_pow]
  cases ht : (idx.val / 2 ^ j.val) % 2 with
  | zero => simp [ht]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp [ht]

theorem fetch {m : Usize} (a : Array Row m) (i : Usize) {r : Row}
    (h : a.val[i.val]? = some r) : Array.index_usize a i = Result.ok r := by
  simp [Array.index_usize,h]

variable (x : Wire.PublicPayment) (pub : PairForestTerminalStatement24)
local notation "S" => pub.transition.live_snapshot
local notation "T" => pub.transition.candidate_afterstate
local notation "idx" => pub.transition.live_snapshot.next_pair_index
local notation "before" => pub.transition.live_snapshot.frontier
local notation "afterRows" => pub.transition.candidate_afterstate.next_frontier

theorem levels (fields : StatementMatch pub x.data.toStatement)
    (carry : Usize) (hc : carry.val = Payment.carry x.data.toStatement)
    (n : ℕ) (j : Usize) (size : j.val + n = 20) :
    validate_transition_24_loop before afterRows idx carry j = Result.ok (.Ok ()) := by
  induction n generalizing j with
  | zero =>
    unfold validate_transition_24_loop
    rw [loop]
    simp [validate_transition_24_loop.body, show ¬j < 20#usize by change ¬j.val < 20; omega]
  | succ n ih =>
    have lt : j.val < 20 := by omega
    have step : validate_transition_24_loop.body before afterRows idx carry j =
        Result.ok (.cont (j.wrapping_add 1#usize)) := by
      unfold validate_transition_24_loop.body
      rw [ite_eq_left (show j < 20#usize from lt)]
      by_cases same : j = carry
      · subst j; simp [Aeneas.Std.lift]
      rw [ite_eq_left (bne_iff_ne.mpr same)]
      have ne : j.val ≠ Payment.carry x.data.toStatement :=
        fun h => same (UScalar.eq_of_val_eq (h.trans hc.symm))
      have rule := x.valid.2.1.2.2.2.2.2 j.val lt ne
      let k : Fin 20 := ⟨j.val,lt⟩
      obtain ⟨a,ea,ha⟩ := fields.after k
      obtain ⟨b,eb,hb⟩ := fields.frontier k
      obtain ⟨z,ez,hz⟩ := empty k
      have r := reflNe aspis_core.field.M31.Insts.CoreCmpPartialEqM31
        (fun t => by
          change (do let c ← Result.ok (decide (t = t)); Result.ok (!c)) = Result.ok false
          simp) a
      have get := fetch afterRows j ea
      change DigestM31Match a (x.data.after j.val) at ha
      rw [rule] at ha
      by_cases low : j < carry
      · rw [ite_eq_left (Or.inl (show j.val < Payment.carry x.data.toStatement by rw [← hc]; exact low))] at ha
        have f := fetch PAIR_EMPTY_ROOTS_24 j ez
        rw [← unique ha hz] at f
        simp only [low,ite_true,f,get,bind_ok,r,Bool.false_eq_true,ite_false,Aeneas.Std.lift]
      have high : ¬j.val < Payment.carry x.data.toStatement := by rw [← hc]; exact low
      have val := bit idx j lt
      rw [fields.append_index] at val
      by_cases zero : x.data.appendIndex.testBit j.val = false
      · rw [ite_eq_left (Or.inr zero)] at ha
        have f := fetch PAIR_EMPTY_ROOTS_24 j ez
        rw [← unique ha hz] at f
        simp only [low,ite_false,Aeneas.Std.lift,bind_ok,val.mpr zero,ite_true,f,get,r,Bool.false_eq_true]
      · rw [ite_eq_right (not_or.mpr ⟨high,zero⟩)] at ha
        have f := fetch before j eb
        rw [← unique ha hb] at f
        simp only [low,ite_false,Aeneas.Std.lift,bind_ok,mt val.mp zero,f,get,r,Bool.false_eq_true]
    unfold validate_transition_24_loop
    rw [loop,step,bind_ok]
    apply ih
    rw [Usize.wrapping_add_val_eq]
    have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
    change (j.val + 1) % UScalar.size .Usize + n = 20
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem inj {a b : Block} (h : address a = address b) : a = b := by
  rw [Array.eq_iff]
  apply List.ext_getElem
  · rw [a.property,b.property]
  intro i hi _
  apply UScalar.eq_of_val_eq
  exact congrArg Fin.val (congrFun h ⟨i,by rw [a.property] at hi; exact hi⟩)

structure Input : Prop where
  fields : StatementMatch pub x.data.toStatement
  mapped : addresses x pub.payment
  pool : address (S).pool = x.data.livePool
  domain : address (S).deployment_domain = x.data.liveDomain
  sequence : (S).sequence.val = x.data.sequenceNumber
  next : (T).next_pair_index.val = x.data.next
  encoding : ∀ v, pub.encode_public_bytes = .ok (.Ok v) →
    ProverRefine2.bytes (alloc.vec.Vec.deref v).val = Exchange.Strict.Run.publicBytes x.data x.envelope
  fingerprints : x.fingerprints = pinnedFingerprints

theorem transition (h : Input x pub) : TransitionOK pub := by
  obtain ⟨pool,domain,seq,lt,inc,_⟩ := x.valid.2.1
  have hp := h.pool.trans pool
  have hd := h.domain.trans domain
  have ha := h.mapped
  refine ⟨(S).pool,(S).deployment_domain,?_,?_,?_⟩
  · cases eq : pub.payment <;> rw [eq] at ha <;>
      exact congrArg Result.ok (inj (ha.1.trans hp.symm))
  · cases eq : pub.payment <;> rw [eq] at ha <;>
      exact congrArg Result.ok (inj (ha.2.1.trans hd.symm))
  have heq : (S).sequence = idx :=
    UScalar.eq_of_val_eq ((h.sequence.trans seq).trans h.fields.append_index.symm)
  have sm : (idx).val < 1048576 := h.fields.append_index.trans_lt lt
  have ni : (T).next_pair_index.val = (idx).val + 1 := by
    rw [h.next,inc,h.fields.append_index]
  have add : U64.checked_add idx 1#u64 = some (T).next_pair_index := by
    have s := U64.checked_add_bv_spec idx 1#u64
    cases hv : U64.checked_add idx 1#u64 with
    | none =>
      rw [hv] at s
      have cap : 1048576 ≤ U64.max := by rw [U64.max_eq]; decide
      change U64.max < (idx).val + 1 at s
      omega
    | some v =>
      rw [hv] at s
      exact congrArg some (UScalar.eq_of_val_eq (s.2.1.trans ni.symm))
  have cap : PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
    unfold PAIR_CAPACITY_24 TREE_DEPTH_24
    rfl
  have opt (v : U64) : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (some v) (some v) = Result.ok false := by
    change (do let b ← core.cmp.PartialEqU64.eq v v; Result.ok (!b)) = Result.ok false
    simp [core.cmp.impls.PartialEqU64.eq,liftFun2]
  have refl : ∀ v : U8, core.cmp.PartialEqU8.ne v v = Result.ok false := fun v => by
    simp [core.cmp.impls.PartialEqU8.ne]
  obtain ⟨c,ec,hc⟩ := bounded_append_carry_refines idx _ h.fields.append_index
  unfold validate_transition_24
  simp only [reflNe _ refl,bind_ok,Bool.false_eq_true,ite_false,heq,bne_self_eq_false,
    cap,show ¬(idx ≥ 1048576#u64) from Nat.not_le.mpr sm,Aeneas.Std.lift,add,opt,ec]
  exact levels x pub h.fields c hc 20 0#usize rfl

theorem mappedFields {x pub} (h : Input x pub) : Universal.PublicFields x pub :=
  publicFields ⟨h.fields,h.mapped,transition x pub h,h.encoding,h.fingerprints⟩

#print axioms levels
#print axioms transition
#print axioms mappedFields
end V2.Coupling.Wallet
