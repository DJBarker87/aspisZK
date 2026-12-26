import Priv.P12.Decoder
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Deferred
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {I V : Type} {n r : ℕ}
abbrev Codes := Fin 3 ⊕ (Fin 8 × (Fin 65372 → Fin 256))

def result : Codes → Result
  | .inl j => if j = 0 then .exhausted else if j = 1 then .failedSeed else .failedScan
  | .inr (i,x) => .proof i (List.ofFn fun j => (x j).val.toUInt8)

theorem code (o : Result) (h : Fits o) : ∃ k, result k = o := by
  cases o with
  | failedScan => exact ⟨.inl 2,rfl⟩
  | exhausted => exact ⟨.inl 0,rfl⟩
  | failedSeed => exact ⟨.inl 1,rfl⟩
  | proof i b =>
    change b.length = 65372 at h
    refine ⟨.inr (i,fun j => (b[j.val]'(by rw [h]; exact j.isLt)).toFin),?_⟩
    rw [result]
    apply congrArg
    apply List.ext_get
    · rw [List.length_ofFn,h]
    · intro j hj hk
      simp only [List.get_eq_getElem,List.getElem_ofFn]; exact UInt8.ofNat_toNat

def gather {A : Type} [Fintype A] (f : A → Finset Bytes) := Finset.univ.biUnion f

theorem belongs {A : Type} [Fintype A] (f : A → Finset Bytes) (j : A) (x : Bytes) :
    x ∈ f j → x ∈ gather f := fun h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩

attribute [local irreducible] gather
def footprint : {n r : ℕ} → Client I V n r → Finset Bytes
  | _,_,.done _ => ∅
  | _,_,.ask b k => insert b (gather fun z => footprint (k z))
  | _,_,.pay _ k => gather fun j => footprint (k (result j))

variable (e : Fin orderF ≃ Sound.F) (family : I → PublicPayment)

/-- The public interpreter samples only the requested digest. No finite
oracle domain or private family occurs in its arguments. -/
def interact : {n r : ℕ} → Client I V n r → Store → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask b k,h => (uniformOfFintype Digest).bind fun z =>
      let y := (h b).getD z
      interact (k y) (Function.update h b (some y))
  | _,_,.pay i k,h => (simulate e (renderPayment e (statement (family i)))).bind fun o =>
      interact (k (serialise o)) (publish h o)

theorem bindSame {A : Type} (μ : PMF A) (f g : A → PMF V)
    (ok : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  ext v
  rw [bind_apply,bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : μ x = 0
  · simp [hx]
  · rw [ok x hx]

theorem consistent (R : Finset Bytes) (t : Client I V n r) (h : Store)
    (ok : footprint t ⊆ R) :
    simulator R e (statement ∘ family) (renderPayment e) (client t) h = interact e family t h := by
  induction t generalizing h with
  | done => rfl
  | ask b k ih =>
    rw [footprint,Finset.insert_subset_iff] at ok
    rw [client,simulator,interact]
    apply bindSame
    intro z _
    simp only [save,Deferred.response,if_pos ok.1]
    apply ih
    intro j hj
    exact ok.2 (belongs (fun z => footprint (k z)) ((h b).getD z) j hj)
  | pay i k ih =>
    rw [client,simulator,interact]
    apply bindSame
    intro z hz
    apply ih
    intro j hj
    obtain ⟨a,ha⟩ := code _ (simulatorSize e (family i) z hz)
    rw [footprint] at ok
    apply ok
    apply belongs (fun a => footprint (k (result a))) a j
    rw [ha]; exact hj

#print axioms code
#print axioms footprint
#print axioms interact
#print axioms consistent
end V2.ZK.Campaign.Seeded.Online.Wire
