import Notice
import keysproof.KeyTreePrf

noncomputable section
namespace V2.Notice
open V2.KeysProof (AdvLe Cls)
open V2.ZK (uniformOfFintype)

abbrev Block (n : ℕ) := Fin n → Fin 256
abbrev Batch (n bytes : ℕ) := Fin n → Block bytes

/-- The fixed public schedule includes the recipient and invoice handle of each packet.
H includes the public invoice data. The two assignments use identical headers. -/
abbrev Header (H : Type) (n : ℕ) := H × Batch n 1120

variable {H : Type} {n t : ℕ}
def fresh {k : ℕ} (h : Header H n) : PMF (Header H n × Batch n k) :=
  (uniformOfFintype (Batch n k)).map (fun x => (h,x))

def packets (encrypt : Header H n → Batch n 44 → Batch n 40 → Batch n 56)
    (msg : Batch n 40) (x : Header H n × Batch n 44) : PMF (Header H n × Batch n 56) :=
  PMF.pure (x.1, encrypt x.1 x.2 msg)

def keys (expand44 : Header H n → Batch n 32 → Batch n 44)
    (x : Header H n × Batch n 32) : PMF (Header H n × Batch n 44) :=
  PMF.pure (x.1, expand44 x.1 x.2)

def eps (a : ℕ) := (a : ℝ) / 2^256

attribute [local irreducible] fresh packets keys eps

/-- Packet-only observation. The reductions use the coins of the real encapsulations
for the public headers in every game. No comparison between different recipients
or opening oracle is included in this experiment. -/
theorem fixedWithLoss (loss : ℕ)
    (enc : PMF (Header H n × Batch n 32))
    (expand44 : Header H n → Batch n 32 → Batch n 44)
    (encrypt : Header H n → Batch n 44 → Batch n 40 → Batch n 56)
    (a b : Batch n 40) (W : Cls)
    (tests : Set (Header H n × Batch n 56 → PMF Bool))
    (indCCA : AdvLe (W t _) enc ((enc.map Prod.fst).bind (fresh (k:=32))) (eps loss))
    (hkdf : ∀ h : Header H n, AdvLe (W t _) ((fresh h).bind (keys expand44))
      (fresh (k:=44) h) (eps (derive n t)))
    (cipher : ∀ (h : Header H n) (msg : Batch n 40),
      AdvLe tests ((fresh h).bind (packets encrypt msg)) (fresh (k:=56) h) (eps (aead n 0 t)))
    (encryptPaid : ∀ msg, ∀ k ∈ tests, (fun x => (packets encrypt msg x).bind k) ∈ W t _)
    (expandPaid : ∀ msg, ∀ k ∈ tests,
      (fun x => (keys expand44 x).bind (fun y => (packets encrypt msg y).bind k)) ∈ W t _) :
    AdvLe tests ((enc.bind (keys expand44)).bind (packets encrypt a))
      ((enc.bind (keys expand44)).bind (packets encrypt b))
      (2 * (eps loss + eps (derive n t) + eps (aead n 0 t))) := by
  let μ := enc.map Prod.fst
  let T : Set (Header H n × Batch n 44 → PMF Bool) :=
    {f | ∃ msg, ∃ k ∈ tests, f = fun y => (packets encrypt msg y).bind k}
  have paid : ∀ f ∈ T, (fun x => (keys expand44 x).bind f) ∈ W t _ := by
    rintro f ⟨msg, k, hk, rfl⟩
    exact expandPaid msg k hk
  have kd := AdvLe.bind (keys expand44) paid indCCA
  rw [PMF.bind_bind] at kd
  have rand := kd.trans (AdvLe.bind_support μ _ _ (by unfold eps; positivity : 0 ≤ eps (derive n t))
    (by
      rintro h _ f ⟨msg, k, hk, rfl⟩
      exact hkdf h _ (encryptPaid msg k hk)))
  have one (msg : Batch n 40) := AdvLe.bind (packets encrypt msg) (T:=tests) (T':=T)
    (fun k hk => ⟨msg, k, hk, rfl⟩) rand
  have side (msg : Batch n 40) := by
    have step := one msg
    rw [PMF.bind_bind μ] at step
    exact step.trans (AdvLe.bind_support μ _ _ (by unfold eps; positivity : 0 ≤ eps (aead n 0 t))
      (fun h _ => cipher h msg))
  intro k hk
  rw [two_mul]
  have rev := side b k hk
  rw [abs_sub_comm] at rev
  exact (abs_sub_le _ _ _).trans (add_le_add (side a k hk) rev)

theorem fixedAssignment
    (enc : PMF (Header H n × Batch n 32))
    (expand44 : Header H n → Batch n 32 → Batch n 44)
    (encrypt : Header H n → Batch n 44 → Batch n 40 → Batch n 56)
    (a b : Batch n 40) (W : Cls)
    (tests : Set (Header H n × Batch n 56 → PMF Bool))
    (indCCA : AdvLe (W t _) enc ((enc.map Prod.fst).bind (fresh (k:=32))) (eps (kem n 0 t)))
    (hkdf : ∀ h : Header H n, AdvLe (W t _) ((fresh h).bind (keys expand44))
      (fresh (k:=44) h) (eps (derive n t)))
    (cipher : ∀ (h : Header H n) (msg : Batch n 40),
      AdvLe tests ((fresh h).bind (packets encrypt msg)) (fresh (k:=56) h) (eps (aead n 0 t)))
    (encryptPaid : ∀ msg, ∀ k ∈ tests, (fun x => (packets encrypt msg x).bind k) ∈ W t _)
    (expandPaid : ∀ k ∈ W t (Header H n × Batch n 44),
      (fun x => (keys expand44 x).bind k) ∈ W t _) :
    AdvLe tests ((enc.bind (keys expand44)).bind (packets encrypt a))
      ((enc.bind (keys expand44)).bind (packets encrypt b))
      (2 * (eps (kem n 0 t) + eps (derive n t) + eps (aead n 0 t))) := by
  exact fixedWithLoss (kem n 0 t) enc expand44 encrypt a b W tests indCCA hkdf cipher
    encryptPaid (fun msg k hk => expandPaid _ (encryptPaid msg k hk))

/-- Only the two continuations actually run by the packet comparison need to fit.
    The numerator can come from either component calculation or the adopted KEM game. -/
theorem perEncryptionOfLoss {q loss bits : ℕ}
    (num : packetAt t loss * 2^bits < q * 2^256)
    (enc : PMF (Header H 1 × Batch 1 32))
    (expand44 : Header H 1 → Batch 1 32 → Batch 1 44)
    (encrypt : Header H 1 → Batch 1 44 → Batch 1 40 → Batch 1 56)
    (a b : Batch 1 40) (W : Cls)
    (tests : Set (Header H 1 × Batch 1 56 → PMF Bool))
    (indCCA : AdvLe (W t _) enc ((enc.map Prod.fst).bind (fresh (k:=32))) (eps loss))
    (hkdf : ∀ h : Header H 1, AdvLe (W t _) ((fresh h).bind (keys expand44))
      (fresh (k:=44) h) (eps (derive 1 t)))
    (cipher : ∀ (h : Header H 1) (msg : Batch 1 40),
      AdvLe tests ((fresh h).bind (packets encrypt msg)) (fresh (k:=56) h) (eps (aead 1 0 t)))
    (encryptPaid : ∀ msg, ∀ k ∈ tests, (fun x => (packets encrypt msg x).bind k) ∈ W t _)
    (expandPaid : ∀ msg, ∀ k ∈ tests,
      (fun x => (keys expand44 x).bind (fun y => (packets encrypt msg y).bind k)) ∈ W t _) :
    ∀ k ∈ tests, |V2.ZK.yes (((enc.bind (keys expand44)).bind (packets encrypt a)).bind k) -
      V2.ZK.yes (((enc.bind (keys expand44)).bind (packets encrypt b)).bind k)| * 2^bits <
        (q : ℝ) := by
  intro k hk
  have h := fixedWithLoss loss enc expand44 encrypt a b W tests indCCA hkdf cipher
    encryptPaid expandPaid k hk
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity))
  have cast : (packetAt t loss : ℝ) * 2^bits < (q : ℝ) * 2^256 := by exact_mod_cast num
  unfold eps
  rw [← add_div, ← add_div, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  unfold packetAt at cast
  push_cast at cast
  exact cast

/-- One fixed invoice. At q = 2^96 we use the sharper endpoint calculation. -/
theorem perEncryption (q : ℕ) (pos : 0 < q) (cap : q ≤ work)
    (enc : PMF (Header H 1 × Batch 1 32))
    (expand44 : Header H 1 → Batch 1 32 → Batch 1 44)
    (encrypt : Header H 1 → Batch 1 44 → Batch 1 40 → Batch 1 56)
    (a b : Batch 1 40) (W : Cls)
    (tests : Set (Header H 1 × Batch 1 56 → PMF Bool))
    (indCCA : AdvLe (W (q + 2^48) _) enc ((enc.map Prod.fst).bind (fresh (k:=32))) (eps (kem 1 0 (q + 2^48))))
    (hkdf : ∀ h : Header H 1, AdvLe (W (q + 2^48) _) ((fresh h).bind (keys expand44))
      (fresh (k:=44) h) (eps (derive 1 (q + 2^48))))
    (cipher : ∀ (h : Header H 1) (msg : Batch 1 40),
      AdvLe tests ((fresh h).bind (packets encrypt msg)) (fresh (k:=56) h) (eps (aead 1 0 (q + 2^48))))
    (encryptPaid : ∀ msg, ∀ k ∈ tests, (fun x => (packets encrypt msg x).bind k) ∈ W (q + 2^48) _)
    (expandPaid : ∀ msg, ∀ k ∈ tests,
      (fun x => (keys expand44 x).bind (fun y => (packets encrypt msg y).bind k)) ∈ W (q + 2^48) _) :
    ∀ k ∈ tests, |V2.ZK.yes (((enc.bind (keys expand44)).bind (packets encrypt a)).bind k) -
      V2.ZK.yes (((enc.bind (keys expand44)).bind (packets encrypt b)).bind k)| * 2^(if q = work then 159 else 130) <
        (q : ℝ) := by
  apply perEncryptionOfLoss (q:=q) (t:=q + 2^48) (loss:=kem 1 0 (q + 2^48))
    _ enc expand44 encrypt a b W tests indCCA hkdf cipher encryptPaid expandPaid
  split
  · subst q
    exact packetBounds.2.2.1
  · exact packetRange q pos cap

#print axioms perEncryptionOfLoss
#print axioms fixedWithLoss
#print axioms perEncryption
#print axioms fixedAssignment
end V2.Notice
