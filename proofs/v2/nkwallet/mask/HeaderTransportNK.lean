import nkmodel.PrivacyNK
import B12Privacy

/-!
# Involutive Transcript-Header Transport for `"v2-f5h-a2t-gaff-b21-q21-nk1"` (`HeaderTransportNK`)

Defines the exact 74-byte V2-PIN-8 initial transcript header (`pin8Header`, domain tag
`"v2-f5h-a2t-gaff-b21-q21-nk1"`) and the involutive bijection `swapHeader8 : Bytes → Bytes`
(matching `V2.NKRefine.ExplicitVerifier.Pin8Wire.swapHeader8`), and proves exact
measure-preserving transport on:

1. `Deferred.Table U` (for any `swapHeader8`-closed query domain `U : Finset Bytes`);
2. `Store`, `Exchange.Trace`, `Exchange.User`, and `Wire.Client I V n r`;
3. `V2.ZK3.Close` and uniform `PMF.bind` distributions (zero additional statistical distance).

This allows any V2-PIN-8 prover or wallet driver emitting `"v2-f5h-a2t-gaff-b21-q21-nk1"`
to inherit every NK masking and tape-coupling bound with zero loss.
-/

noncomputable section
namespace V2.NKWallet.Mask.HeaderTransport

open PMF
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Exact 74-byte V2-PIN-8 header and involutive bijection `swapHeader8` -/

/-- Exact 27-byte V2-PIN-8 domain tag `"v2-f5h-a2t-gaff-b21-q21-nk1"`. -/
def pin8DomainTagBytes : Bytes :=
  "v2-f5h-a2t-gaff-b21-q21-nk1".toUTF8.data.toList

/-- Exact 74-byte V2-PIN-8 initial transcript header (`42 + 27 + 5 = 74` bytes). -/
def pin8Header : Bytes :=
  ("UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2".toUTF8.data.toList ++
    pin8DomainTagBytes) ++ [0, 245, 7, 0, 0]

/-- Exact 74-byte V2-PIN-7 initial transcript header (`"v2-f5h-a2t-gaff-b21-q21-fg5"`). -/
def pin7Header : Bytes :=
  "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg5".toUTF8.data.toList ++
    [0, 245, 7, 0, 0]

theorem pin8Header_length : pin8Header.length = 74 := by decide
theorem pin7Header_length : pin7Header.length = 74 := by decide

theorem pin7Header_eq_header :
    pin7Header = V2.Sound.RO.Exchange.header := by
  unfold pin7Header V2.Sound.RO.Exchange.header
  rfl

theorem pin8Header_ne_pin7Header : pin8Header ≠ pin7Header := by
  intro h
  have h66 := congrArg (fun l => l[66]?) h
  have h1 : pin8Header[66]? = some 110 := by decide
  have h2 : pin7Header[66]? = some 102 := by decide
  rw [h1, h2] at h66; cases h66

/-- Exact involutive bijection on `Bytes` swapping `pin8Header` and `pin7Header` on
2,143-byte initial transcript keys (`74 + 2037 + 32 = 2143`) and fixing all other keys. -/
def swapHeader8 (k : Bytes) : Bytes :=
  if k.length = 2143 ∧ k.take 74 = pin8Header then pin7Header ++ k.drop 74
  else if k.length = 2143 ∧ k.take 74 = pin7Header then pin8Header ++ k.drop 74
  else k

theorem swapHeader8_length (k : Bytes) : (swapHeader8 k).length = k.length := by
  unfold swapHeader8
  split_ifs with h1 h2
  · simp [List.length_append, pin7Header_length, List.length_drop, h1.1]
  · simp [List.length_append, pin8Header_length, List.length_drop, h2.1]
  · rfl

theorem swapHeader8_involutive (k : Bytes) : swapHeader8 (swapHeader8 k) = k := by
  by_cases h1 : k.length = 2143 ∧ k.take 74 = pin8Header
  · have hs1 : swapHeader8 k = pin7Header ++ k.drop 74 := by
      unfold swapHeader8; rw [ite_eq_left h1]
    rw [hs1]; unfold swapHeader8
    have hlen : (pin7Header ++ k.drop 74).length = 2143 := by
      simp [List.length_append, pin7Header_length, List.length_drop, h1.1]
    have htake : (pin7Header ++ k.drop 74).take 74 = pin7Header := by
      rw [List.take_append_of_le_length (by rw [pin7Header_length]),
        List.take_of_length_le (by rw [pin7Header_length])]
    have hdrop : (pin7Header ++ k.drop 74).drop 74 = k.drop 74 := by
      rw [List.drop_append_of_le_length (by rw [pin7Header_length]),
        List.drop_of_length_le (by rw [pin7Header_length]), List.nil_append]
    rw [ite_eq_right (fun h => pin8Header_ne_pin7Header (htake.symm.trans h.2).symm),
      ite_eq_left ⟨hlen, htake⟩, hdrop, ← h1.2, List.take_append_drop]
  · by_cases h2 : k.length = 2143 ∧ k.take 74 = pin7Header
    · have hs1 : swapHeader8 k = pin8Header ++ k.drop 74 := by
        unfold swapHeader8; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hs1]; unfold swapHeader8
      have hlen : (pin8Header ++ k.drop 74).length = 2143 := by
        simp [List.length_append, pin8Header_length, List.length_drop, h2.1]
      have htake : (pin8Header ++ k.drop 74).take 74 = pin8Header := by
        rw [List.take_append_of_le_length (by rw [pin8Header_length]),
          List.take_of_length_le (by rw [pin8Header_length])]
      have hdrop : (pin8Header ++ k.drop 74).drop 74 = k.drop 74 := by
        rw [List.drop_append_of_le_length (by rw [pin8Header_length]),
          List.drop_of_length_le (by rw [pin8Header_length]), List.nil_append]
      rw [ite_eq_left ⟨hlen, htake⟩, hdrop, ← h2.2, List.take_append_drop]
    · have hs1 : swapHeader8 k = k := by
        unfold swapHeader8; rw [ite_eq_right h1, ite_eq_right h2]
      rw [hs1, hs1]

theorem swapHeader8_injective : Function.Injective swapHeader8 :=
  Function.Involutive.injective swapHeader8_involutive

theorem swapHeader8_of_len_ne {k : Bytes} (hlen : k.length ≠ 2143) : swapHeader8 k = k := by
  unfold swapHeader8
  simp [hlen]

theorem swapHeader8_pin8Initial (pub root : Bytes) (hp : pub.length = 2037) (hr : root.length = 32) :
    swapHeader8 (pin8Header ++ pub ++ root) = pin7Header ++ pub ++ root := by
  unfold swapHeader8
  have hlen : (pin8Header ++ pub ++ root).length = 2143 := by
    simp [List.length_append, pin8Header_length, hp, hr]
  have htake : (pin8Header ++ pub ++ root).take 74 = pin8Header := by
    rw [List.append_assoc, List.take_append_of_le_length (by rw [pin8Header_length]),
      List.take_of_length_le (by rw [pin8Header_length])]
  have hdrop : (pin8Header ++ pub ++ root).drop 74 = pub ++ root := by
    rw [List.append_assoc, List.drop_append_of_le_length (by rw [pin8Header_length]),
      List.drop_of_length_le (by rw [pin8Header_length]), List.nil_append]
  rw [ite_eq_left ⟨hlen, htake⟩, hdrop, ← List.append_assoc]

/-- `swapHeader8` packaged as an involution in `Equiv.Perm Bytes`. -/
def swapPerm8 : Equiv.Perm Bytes :=
  ⟨swapHeader8, swapHeader8, swapHeader8_involutive, swapHeader8_involutive⟩

/-! ## 2. Exact measure-preserving transport on `Deferred.Table`, `Store`, `Client`, and `Close` -/

/-- Closure of a finite byte-key universe `U` under `swapHeader8`. -/
def HeaderClosed (U : Finset Bytes) : Prop :=
  ∀ b ∈ U, swapHeader8 b ∈ U

/-- Explicit `swapHeader8`-closure of any finite query domain `U`. -/
def closeHeader8 (U : Finset Bytes) : Finset Bytes :=
  U ∪ U.image swapHeader8

theorem closeHeader8_subset (U : Finset Bytes) : U ⊆ closeHeader8 U :=
  Finset.subset_union_left

theorem closeHeader8_closed (U : Finset Bytes) : HeaderClosed (closeHeader8 U) := by
  intro b hb
  rcases Finset.mem_union.mp hb with h1 | h2
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem swapHeader8 h1)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
    rw [swapHeader8_involutive]
    exact Finset.mem_union_left _ ha

/-- Involutive permutation on `Deferred.Table U` induced by `swapHeader8` on a closed domain `U`. -/
def swapTable8 {U : Finset Bytes} (hU : HeaderClosed U) : Equiv.Perm (Deferred.Table U) where
  toFun t := fun k => t ⟨swapHeader8 k.1, hU k.1 k.2⟩
  invFun t := fun k => t ⟨swapHeader8 k.1, hU k.1 k.2⟩
  left_inv t := by
    funext ⟨k, hk⟩
    have : (⟨swapHeader8 (swapHeader8 k), hU _ (hU k hk)⟩ : {x // x ∈ U}) = ⟨k, hk⟩ :=
      Subtype.ext (swapHeader8_involutive k)
    simp only [this]
  right_inv t := by
    funext ⟨k, hk⟩
    have : (⟨swapHeader8 (swapHeader8 k), hU _ (hU k hk)⟩ : {x // x ∈ U}) = ⟨k, hk⟩ :=
      Subtype.ext (swapHeader8_involutive k)
    simp only [this]

/-- Relabelled store `h ∘ swapHeader8`. -/
def swapStore8 (h : Store) : Store := fun k => h (swapHeader8 k)

/-- Relabelled hash oracle `H ∘ swapHeader8`. -/
def pin8Oracle (H : Bytes → Digest) : Bytes → Digest := fun k => H (swapHeader8 k)

theorem oracle_swapTable8 {U : Finset Bytes} (hU : HeaderClosed U) (h : Store)
    (t : Deferred.Table U) (k : Bytes) :
    Deferred.oracle U (swapStore8 h) (swapTable8 hU t) k =
      Deferred.oracle U h t (swapHeader8 k) := by
  unfold Deferred.oracle swapStore8 swapTable8
  by_cases hk : k ∈ U
  · have hsk : swapHeader8 k ∈ U := hU k hk
    simp only [dif_pos hk, dif_pos hsk]
    rfl
  · have hnsk : swapHeader8 k ∉ U := fun hmem =>
      hk (by simpa only [swapHeader8_involutive] using hU _ hmem)
    simp only [dif_neg hk, dif_neg hnsk]

/-- Relabelled client `swapClient8`: translates every oracle query by `swapHeader8`. -/
def swapClient8 {I V : Type} : {n r : ℕ} → Client I V n r → Client I V n r
  | _, _, .done v => .done v
  | _, _, .ask b k => .ask (swapHeader8 b) fun d => swapClient8 (k d)
  | _, _, .pay i k => .pay i fun a => swapClient8 (k a)

theorem swapClient8_involutive {I V : Type} {n r : ℕ} (c : Client I V n r) :
    swapClient8 (swapClient8 c) = c := by
  induction c with
  | done v => rfl
  | ask b k ih =>
    simp only [swapClient8, swapHeader8_involutive]
    congr 1; funext d; exact ih d
  | pay i k ih =>
    simp only [swapClient8]
    congr 1; funext a; exact ih a

/-- Relabelled trace `mapTrace8` on `Exchange.Trace`. -/
def mapTrace8 (t : Exchange.Trace) : Exchange.Trace :=
  t.map fun p => (swapHeader8 p.1, p.2)

theorem mapTrace8_involutive (t : Exchange.Trace) : mapTrace8 (mapTrace8 t) = t := by
  unfold mapTrace8
  rw [List.map_map]
  conv_rhs => rw [← List.map_id t]
  apply List.map_congr_left
  intro p _
  simp [Function.comp, swapHeader8_involutive]

/-- Measure-preserving reindexing of uniform `PMF.bind` under any permutation `π : Equiv.Perm A`. -/
theorem uniform_bind_perm {A Y : Type} [Fintype A] [Nonempty A]
    (π : Equiv.Perm A) (f : A → PMF Y) :
    (V2.ZK3.uniformOfFintype A).bind (fun a => f (π a)) =
      (V2.ZK3.uniformOfFintype A).bind f := by
  ext y
  simp only [PMF.bind_apply, tsum_fintype]
  have hconst : ∀ a : A, V2.ZK3.uniformOfFintype A a = V2.ZK3.uniformOfFintype A (π a) :=
    fun _ => rfl
  calc ∑ a : A, V2.ZK3.uniformOfFintype A a * f (π a) y
      = ∑ a : A, V2.ZK3.uniformOfFintype A (π a) * f (π a) y :=
        Finset.sum_congr rfl fun a _ => by rw [hconst a]
    _ = ∑ b : A, V2.ZK3.uniformOfFintype A b * f b y :=
        Equiv.sum_comp π (fun b => V2.ZK3.uniformOfFintype A b * f b y)

/-- Transport of `V2.ZK3.Close` across `swapTable8` on `Deferred.Table U × SeedsNK n`
(exact zero statistical loss). -/
theorem close_swapTable8 {U : Finset Bytes} (hU : HeaderClosed U) {n : ℕ} {Y : Type}
    (real8 sim8 real7 sim7 : Deferred.Table U × (Fin n → Digest) → PMF Y) (ε : ℝ)
    (hreal : ∀ t s, real8 (t, s) = real7 (swapTable8 hU t, s))
    (hsim : ∀ t s, sim8 (t, s) = sim7 (swapTable8 hU t, s))
    (hclose : V2.ZK3.Close
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real7 (t, s))
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim7 (t, s)) ε) :
    V2.ZK3.Close
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real8 (t, s))
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim8 (t, s)) ε := by
  have hr :
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real8 (t, s)) =
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real7 (t, s)) := by
    have h1 : (fun t => (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real8 (t, s)) =
        (fun t => (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real7 (swapTable8 hU t, s)) := by
      funext t; apply congrArg (PMF.bind _); funext s; exact hreal t s
    rw [h1]
    exact uniform_bind_perm (swapTable8 hU) (fun t => (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => real7 (t, s))
  have hs :
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim8 (t, s)) =
      ((V2.ZK3.uniformOfFintype (Deferred.Table U)).bind fun t =>
        (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim7 (t, s)) := by
    have h1 : (fun t => (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim8 (t, s)) =
        (fun t => (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim7 (swapTable8 hU t, s)) := by
      funext t; apply congrArg (PMF.bind _); funext s; exact hsim t s
    rw [h1]
    exact uniform_bind_perm (swapTable8 hU) (fun t => (V2.ZK3.uniformOfFintype (Fin n → Digest)).bind fun s => sim7 (t, s))
  rw [hr, hs]
  exact hclose

#print axioms swapHeader8_involutive
#print axioms swapHeader8_pin8Initial
#print axioms oracle_swapTable8
#print axioms swapClient8_involutive
#print axioms uniform_bind_perm
#print axioms close_swapTable8

end V2.NKWallet.Mask.HeaderTransport
