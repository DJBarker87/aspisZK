import AspisRR208Forest

/-! Round 210, item 1: the dictionary from the staged keys to the coordinates of `kernel_XN`,
and the decoders.

The carrier `XN n tree` of round 197 holds, for `n` honest calls, the seeds `x.1`, the salts
`x.2.1`, the hidden labels `x.2.2.1` and the samples of the `n` trees `x.2.2.2`. Round 183's
`abstractDanger` asks, of one query `input`, for a supplied label, a seed guess or a guard
guess, where a guess is an equality between the bytes of a coordinate and the last 32 bytes of
`seedDecode i input` (respectively `guardDecode g input`).

This module fixes the two decoders (`seedDecodeN`, `guardDecodeN`) and proves, for every
carrier point `x`, that the private keys of the honest calls are danger inputs of `x`:

* `dict_derivation`: the derivation address `deriveN (tapeOf (tauX x)) a p` of call `a`
  (a key of the staged table `tabOf`) is a seed guess for the seed `a`;
* `dict_salt`: the leaf address `LA s` of the `e`-th salt of call `a` (`e < 262144`) is a
  guard guess for the guard of that salt;
* `dict_hidden`: the key `hidAddr n vals j` of the staged table, for the salt vector of `x`,
  is a danger input (a salt guess, with the position `p = j % 262142 + 2` of the leaf);
* `dict_node`: for every entry `k < 262143` of the child list of call `a` and every right
  child value `r`, the node address `nodeAddress (child k) r` is a guard guess for the guard of
  the entry `k`.

`kernel_XN_dict` is round 208's `kernel_XN_fixed_roots` at these decoders.
Nothing here constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round210
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-! ### The decoders -/

/-- The seed decoder: the first 101 bytes of the query; the last 32 of them are the seed bytes of
a derivation address (37 bytes of tag, 32 of salt, 32 of seed). -/
def seedDecodeN (n : Nat) : Fin n → Bytes → Bytes := fun _ input => input.take 101

/-- The guard decoder: for a salt guard (entry below 262144 of the call's guard list) the whole
query, whose last 32 bytes are the salt of a leaf address; for a child guard the 32 bytes after
the first byte, the left child value of a node address. -/
def guardDecodeN (n : Nat) : Fin (Gc n) → Bytes → Bytes :=
  fun g input => if g.val % PG < KL then input else (input.drop 1).take 32

/-- The coordinates of a carrier point as the seed-and-salt coordinates of round 195. -/
def tauX {n : Nat} {T : Round176.HashTree} (x : XN n T) : Fin n → Coord :=
  fun j => (x.1 j, fun i => x.2.1 (j, i))

/-- `x` is a danger input query-wise: round 183's `abstractDanger` at the decoders above. -/
def DangerN {n : Nat} (T : Round176.HashTree) (x : XN n T) (input : Bytes) : Prop :=
  Round183.abstractDanger (B := Bc n) (S := n) (G := Gc n)
    (fun j (x : XN n T) => x.2.2.1 j) (fun i (x : XN n T) => x.1 i)
    (fun g x => gdN T x g) (seedDecodeN n) (guardDecodeN n) x input

theorem tapeOf_tauX {n : Nat} {T : Round176.HashTree} (x : XN n T) (a : Fin n) :
    tapeOf (tauX x) a.val = x.1 a := by
  show extTape (fun j => (tauX x j).1) a.val = x.1 a
  rw [extTape_at]
  rfl

/-! ### Derivation addresses -/

theorem derive_take (t : Nat → State) (a i : Nat) :
    (deriveN t a i).take 101 =
      (Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)) ++ bytes (t a) := by
  have e : deriveN t a i = ((Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)) ++
      bytes (t a)) ++ (bytes Round168.Fixed.poolBinding ++
        List.replicate (138 - (Round84.privateTag 6).length - 96) 0) := by
    simp only [deriveN, List.append_assoc]
  rw [e]
  apply List.take_left'
  simp [Round84.privateTag, bytes_length]

theorem derive_suffix (t : Nat → State) (a i : Nat) :
    AspisRR.Round123.seedSuffix ((deriveN t a i).take 101) = bytes (t a) := by
  rw [derive_take]
  have hl : ((Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)) ++ bytes (t a)).length - 32 =
      (Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)).length := by
    simp [Round84.privateTag, bytes_length]
  unfold AspisRR.Round123.seedSuffix
  rw [hl]
  exact List.drop_left

/-- A derivation address of call `a` is a seed guess for the seed of call `a`. -/
theorem dict_derivation {n : Nat} {T : Round176.HashTree} (x : XN n T) (a : Fin n) (p : Nat) :
    DangerN T x (deriveN (tapeOf (tauX x)) a.val p) := by
  refine Or.inr (Or.inl ⟨a, ?_⟩)
  show bytes (x.1 a) = AspisRR.Round123.seedSuffix ((deriveN (tapeOf (tauX x)) a.val p).take 101)
  rw [derive_suffix, tapeOf_tauX]

/-! ### Salt addresses -/

theorem perfect_leaves_range (m i : Nat) :
    (perfect m i).leaves = List.range' (i * 2 ^ m) (2 ^ m) := by
  induction m generalizing i with
  | zero => simp [perfect, Round176.HashTree.leaves]
  | succ m ih =>
    simp only [perfect, Round176.HashTree.leaves, ih]
    rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring,
      ← List.range'_append (s := i * (2 ^ m + 2 ^ m)) (m := 2 ^ m) (n := 2 ^ m)]
    congr 2 <;> ring

theorem nth_saltListN {n : Nat} (s : SaltN n) (a : Fin n) (e : Nat) (he : e < KL) :
    nth (saltListN s a) e = s (a, ⟨e, he⟩) := by
  have hk : e < (perfect 18 0).leaves.length := by
    rw [leaves_length_perfect]; simpa [KL] using he
  have hv : (perfect 18 0).leaves[e]'hk = e := by
    simp only [perfect_leaves_range, List.getElem_range']
    simp
  simp [nth, saltListN, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk, hv, Nat.mod_eq_of_lt he]

/-- The guard number of entry `e` of the guard list of call `a`. -/
def guardOf (n : Nat) (a : Fin n) (e : Nat) (he : e < PG) : Fin (Gc n) :=
  ⟨a.val * PG + e, by
    have := a.isLt
    show a.val * PG + e < n * 524287
    simp only [PG] at he ⊢
    nlinarith⟩

theorem guardCall_guardOf (n : Nat) (a : Fin n) (e : Nat) (he : e < PG) :
    guardCall (guardOf n a e he) = a := by
  apply Fin.ext
  show (a.val * PG + e) / PG = a.val
  rw [Nat.mul_comm, Nat.mul_add_div (by norm_num [PG]), Nat.div_eq_of_lt he]
  simp

theorem guardOf_mod (n : Nat) (a : Fin n) (e : Nat) (he : e < PG) :
    (guardOf n a e he).val % PG = e := by
  show (a.val * PG + e) % PG = e
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]

theorem gdN_guardOf {n : Nat} (T : Round176.HashTree) (x : XN n T) (a : Fin n) (e : Nat)
    (he : e < PG) : gdN T x (guardOf n a e he) = nth (guardsCall T x a) e := by
  simp only [gdN, guardCall_guardOf, guardOf_mod]

/-- The leaf address of the `e`-th salt of call `a` is a guard guess. -/
theorem dict_salt {n : Nat} {T : Round176.HashTree} (x : XN n T) (a : Fin n) (e : Nat)
    (he : e < KL) : DangerN T x (LA (nth (saltListN x.2.1 a) e)) := by
  have hp : e < PG := by simp only [KL, PG] at he ⊢; omega
  refine Or.inr (Or.inr ⟨guardOf n a e hp, ?_⟩)
  have hdec : guardDecodeN n (guardOf n a e hp) (LA (nth (saltListN x.2.1 a) e)) =
      LA (nth (saltListN x.2.1 a) e) := by
    unfold guardDecodeN
    rw [if_pos (by rw [guardOf_mod]; exact he)]
  show bytes (gdN T x (guardOf n a e hp)) = AspisRR.Round123.seedSuffix
    (guardDecodeN n (guardOf n a e hp) (LA (nth (saltListN x.2.1 a) e)))
  rw [hdec, LA_suffix, gdN_guardOf]
  have : nth (guardsCall T x a) e = nth (saltListN x.2.1 a) e := by
    unfold guardsCall
    exact nth_append_left _ _ _ (by rw [saltListN_length]; exact he)
  rw [this]

/-- The key `hidAddr` of the staged table, for the salt vector of `x`, is a danger input. -/
theorem dict_hidden {n : Nat} {T : Round176.HashTree} (x : XN n T) (j : Fin (Bc n)) :
    DangerN T x (hidAddr n (tauEquiv n (tauX x)).2 j) := by
  have hp : (j.val % 262142 + 2) < KL := by show _ < 262144; omega
  have e1 : (tauEquiv n (tauX x)).2 (hcN n j) =
      x.2.1 (⟨j.val / 262142, by have := j.isLt; show _ < n; have : j.val < n * 262142 := this; omega⟩,
        ⟨j.val % 262142 + 2, hp⟩) := by
    simp only [tauEquiv, Equiv.coe_fn_mk, hcN, Equiv.symm_apply_apply, tauX]
  have e2 := dict_salt x ⟨j.val / 262142, by have := j.isLt; show _ < n; have : j.val < n * 262142 := this; omega⟩
    (j.val % 262142 + 2) hp
  rw [nth_saltListN _ _ _ hp] at e2
  unfold hidAddr
  rw [e1]
  exact e2

/-! ### Node addresses -/

/-- The node address whose left child value is entry `k` of the child list of call `a` is a
guard guess for the guard of that entry, whatever the right child value. -/
theorem dict_node {n : Nat} {T : Round176.HashTree} (x : XN n T) (a : Fin n) (k : Nat)
    (hk : k < 262143) (r : State) :
    DangerN T x (Fixed.nodeAddress
      (nth (childListG (leafValN a x.2.2.1) T (x.2.2.2 a)) k) r) := by
  have hp : KL + k < PG := by simp only [KL, PG]; omega
  refine Or.inr (Or.inr ⟨guardOf n a (KL + k) hp, ?_⟩)
  have hdec : guardDecodeN n (guardOf n a (KL + k) hp)
      (Fixed.nodeAddress (nth (childListG (leafValN a x.2.2.1) T (x.2.2.2 a)) k) r) =
      bytes (nth (childListG (leafValN a x.2.2.1) T (x.2.2.2 a)) k) := by
    unfold guardDecodeN
    rw [if_neg (by rw [guardOf_mod]; omega)]
    simp only [Fixed.nodeAddress, List.cons_append, List.drop_succ_cons, List.drop_zero]
    exact List.take_left' (bytes_length _)
  show bytes (gdN T x (guardOf n a (KL + k) hp)) = AspisRR.Round123.seedSuffix
    (guardDecodeN n (guardOf n a (KL + k) hp) _)
  rw [hdec, gdN_guardOf]
  have : nth (guardsCall T x a) (KL + k) = nth (childListG (leafValN a x.2.2.1) T (x.2.2.2 a)) k := by
    unfold guardsCall
    rw [nth_append_right _ _ _ (by rw [saltListN_length]; omega)]
    rw [saltListN_length]
    simp
  rw [this]
  unfold AspisRR.Round123.seedSuffix
  rw [bytes_length]
  simp

/-! ### Round 208's estimate at these decoders -/

theorem kernel_XN_dict {O : Type} {n : Nat} {l r : Round176.HashTree}
    (hi : internal (.node l r) = 262143)
    (good : XN n (.node l r) → Prop)
    (goodRoot : ∀ (a : Fin n → State) (s : SaltN n) (lab : Fin (Bc n) → State)
      (y : Fin n → RChildren l r) (ρ ρ' : Fin n → State),
      good (a, s, lab, rPackN y ρ) ↔ good (a, s, lab, rPackN y ρ'))
    (W Q : Nat) (p : Program Bytes State O) (base : Table Bytes State) (ρ0 : Fin n → State) :
    mean (fun a : Fin n → State =>
      mean (fun s : SaltN n =>
        mean (fun lab : Fin (Bc n) → State =>
          mean (fun y : Fin n → RChildren l r =>
            lazyMean (Round182.budgetReference Q W [] p) base (fun z =>
              if good (a, s, lab, rPackN y ρ0) ∧ ∃ input answer, (input, answer) ∈ z.1 ∧
                DangerN (.node l r) (a, s, lab, rPackN y ρ0) input
              then (1 : ℚ) else 0))))) ≤ threeTermN n W Q :=
  kernel_XN_fixed_roots hi good goodRoot W Q (seedDecodeN n) (guardDecodeN n) p base ρ0

#print axioms dict_derivation
#print axioms dict_salt
#print axioms dict_hidden
#print axioms dict_node
#print axioms kernel_XN_dict
end AspisRR.Round210
end
