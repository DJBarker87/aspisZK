import Priv.P13.Scan
import Priv.P12.Certificates
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

local instance : NeZero (2*N-1) := ⟨by decide⟩
def disclosed (o : Outcome) := Finset.univ.image (keyAt (released o))
def seen (o : Outcome) := (disclosed o).card ≤ 1632 ∧
  ∃ i s l, o = .published i s l ∧ (l (.inl ((i,2),0))).isSome = true

theorem emptyAt (h : Store) (o : Outcome) (k : Bytes) (free : h k = none)
    (no : k ∉ disclosed o) : publish h o k = none := by
  have skip : ¬∃ z j, released o j = some (k,z) := by
    rintro ⟨z,j,hj⟩
    exact no (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp [keyAt,hj]⟩)
  rw [publish,if_neg (by simp [free]),dif_neg skip]

abbrev Addresses := (Fin 3 × Fin 21 × Fin 22) ⊕ Fin 245
def addressAt (l : Log) (i : Fin 8) : Addresses → Event
  | .inl (t,j,d) => .inl ((i,t),Fin.ofNat _ ((N + location t (indices l i j)) / 2^d.val - 1))
  | .inr j => .inr (i,j)

theorem smallLog (l : Log) (i : Fin 8) (s : Sound.Sample)
    (scan : chooseSet (challenges (replies l i)).1.2 = some s) :
    (disclosed (.published i s (release l i s))).card ≤ 1632 := by
  let f := keyAt (release l i s)
  have sub : Finset.univ.image f ⊆ insert [] (Finset.univ.image (f ∘ addressAt l i)) := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    by_cases ok : disclose i s j
    · apply Finset.mem_insert_of_mem
      have hit : ∃ k, addressAt l i k = j := by
        rcases j with ⟨⟨i',t⟩,v⟩|⟨i',j⟩
        · obtain ⟨rfl,u,hu,d,hd⟩ := ok
          obtain ⟨k,rfl⟩ := (covers l _ s scan u).mp hu
          refine ⟨.inl (t,k,d),?_⟩
          simp only [addressAt,hd,Nat.add_sub_cancel,Fin.ofNat_val_eq_self]
        · change i' = i at ok
          subst i'
          exact ⟨.inr j,rfl⟩
      obtain ⟨k,hk⟩ := hit
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,congrArg f hk⟩
    · apply Finset.mem_insert.mpr
      left
      simp [f,keyAt,release,ok]
  have size : (Finset.univ : Finset Addresses).card = 1631 := by
    unfold Addresses
    rw [Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
    simp
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans size.le)))

variable (e : Fin orderF ≃ F) (a : Online.Input)
local notation "g" => StrictRank.check e Trial.Domain.node
attribute [local irreducible] StrictRank.check
set_option maxRecDepth 4096 in
theorem firstSeen (u : Rest) (z : Trial.Pool) (ok : g z = .inr (some z)) (b y) :
    seen (renderPayment e a u [] z b y) := by
  have hs : chooseSet z.1.2 ≠ none := ((StrictRank.publishes _ _ _ _).mp ok).1.2.1
  let x := tape u z
  let v := decode e (replies (nodes x) 0) a z b y
  let l := publicLog x v e a
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hs
  have scan : chooseSet (challenges (replies l 0)).1.2 = some s :=
    (assembledScan e x v a 0).trans (by
      have eq : challenges (replies (nodes x) 0) = z := challenged u z 0
      rw [eq,hs])
  change seen (conclude l 0)
  rw [conclude,scan]
  refine ⟨smallLog l 0 s scan,0,s,release l 0 s,rfl,?_⟩
  let p := indices l 0 0
  have d : disclose 0 s (.inl ((0,2),0)) := by
    refine ⟨rfl,p,(covers l 0 s scan p).mpr ⟨0,rfl⟩,21,?_⟩
    have lt := locate 2 p
    change (N + location 2 p) / 2097152 = 1
    unfold N at *
    omega
  rw [release,if_pos d]; rfl
#print axioms emptyAt
#print axioms smallLog
#print axioms firstSeen
end V2.ZK.Campaign.Seeded.Online.Wire
