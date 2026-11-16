import AspisRRHonestIdeal

/-! A named costed nullifier-preimage game. No hardness estimate or reduction
from the whole RR ideal experiment is asserted by this definition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.CostedPreimage
open AspisR1 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.HonestIdeal

abbrev Key := Fin 8 → M31Exact

/-- Independent uniform canonical limbs for both fields (K1--K3). This is
an ideal sampler law; OS rejection-sampler conformance is a source obligation. -/
def hwKeyMean (f : Key → Key → ℚ) : ℚ := mean (fun sk : Key => mean (f sk))

/-- Owner is adversary-known (K4). Salt is ALSO supplied, strengthening the
game to cover decrypted K6 note openings without credit for salt secrecy.
publicBytes may include commitments/value/asset and encrypted K6 payload;
it is produced from owner and salt, never from the clear nullifier key (K5).
The public nullifier is necessarily secret-derived. -/
structure PublicInput where
  owner : Key
  nullifier : Key
  salt : Key
  publicBytes : Bytes

/-- Output and explicit total work ledger. Accounting for extractor arithmetic,
log reads, byte work, verification and simulated proofs remains a reduction
obligation. A number in this field is not itself a proved implementation cost. -/
structure Attempt where
  preimage : Option (Key × Key)
  work : Nat

def success (target : Key) (budget : Nat) (r : Attempt) : Prop :=
  r.work ≤ budget ∧ ∃ pair, r.preimage = some pair ∧
    R0P.nullifierHash pair.1 pair.2 = target

/-- Named εWH term for one algorithm, honest target and explicit total-work
cutoff. encCoins includes independent HPKE randomness; Tape is private attack
randomness. Both are independent of sk,salt. All digest reads of the attacker
and its internal simulator are interpreted on ONE shared lazy table. There
is no assertion of ~496-bit secrecy; salt and owner are both given. -/
def nullifierPreimageTerm {EncCoins Tape : Type}
    [Fintype EncCoins] [Nonempty EncCoins] [Fintype Tape] [Nonempty Tape]
    (publicBytes : Key → Key → EncCoins → Bytes)
    (attack : Tape → PublicInput → Program Bytes State Attempt) (budget : Nat) : ℚ :=
  hwKeyMean (fun sk salt => mean (fun enc : EncCoins => mean (fun t : Tape =>
    lazyMean (attack t ⟨R0P.ownerKey sk,R0P.nullifierHash sk salt,salt,
      publicBytes (R0P.ownerKey sk) salt enc⟩) (fun _ => none)
      (fun run => indicator (success (R0P.nullifierHash sk salt) budget) run.2))))

/-- Any extracted witness sharing the honest nullifier supplies a preimage;
no equality to the sampled sk is needed or claimed. The ledger cutoff is
separate and must be proved by the costed implementation. -/
theorem extracted_preimage (x : Public) (w : Witness) (n : Key)
    (key : NullifierKey x w)
    (target : ∀ p, SemanticPublicWire.parsePublic x.pubBytes = some p → p.nullifier = n)
    (work budget : Nat) (cost : work ≤ budget) :
    success n budget ⟨some (w.sk,w.salt),work⟩ := by
  obtain ⟨p,hp,hn⟩ := key
  exact ⟨cost,(w.sk,w.salt),rfl,hn.symm.trans (target p hp)⟩

#check @extracted_preimage
#print axioms extracted_preimage
end AspisRR.CostedPreimage
end
