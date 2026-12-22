import UniversalStop

noncomputable section
namespace V2.Coupling.Publication
open Sound Sound.RO Sound.RO.Exchange Sound.RO.Exchange.Strict.Run
open ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
local instance : NeZero (2*N-1) := ⟨by decide⟩

variable (H : MultiRho3.Hash) (p : ZK3.Hybrid.Lazy.Forest.Derivation.Public)
  (s : Digest) (i : Fin 8) (l : Log) (q : Sound.Sample)
  (hq : chooseSet (challenges (replies l i)).1.2 = some q)
local notation "L" => (release l i q)

include hq in
theorem ancestor (t : Fin 3) (j : Fin 21) (n : ℕ) (hn : n ≤ 21) :
    let k := (N + location t (Wire.indices l i j)) / 2^n
    Wire.heap L i t k = Wire.heap l i t k := by
  intro k
  let u := Wire.indices l i j
  have hu := (Wire.covers l i q hq u).mpr ⟨j,rfl⟩
  have sm := Wire.locate t u
  have pow : 2^n ≤ N := Nat.pow_le_pow_right (by decide) hn
  have pos : 0 < k := Nat.div_pos (pow.trans (Nat.le_add_right _ _)) (by positivity)
  have hi : k ≤ N + location t u := Nat.div_le_self _ _
  have hit : disclose i q (.inl ((i,t),Fin.ofNat (2*N-1) (k-1))) := by
    refine ⟨rfl,u,hu,⟨n,by omega⟩,?_⟩
    change k = (k-1)%(2*N-1)+1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Wire.heap,Wire.keyAt,release,ite_eq_left hit]
  rfl

include hq in
theorem top :
    root L i 0 = root l i 0 := by
  let u := Wire.indices l i 0
  have hu := (Wire.covers l i q hq u).mpr ⟨0,rfl⟩
  have hit : disclose i q (.inl ((i,0),⟨0,by decide⟩)) := by
    refine ⟨rfl,u,hu,⟨21,by decide⟩,?_⟩
    have sm := Wire.locate 0 u
    change (2097152 + location 0 u)/2097152 = 1
    change location 0 u < 2097152 at sm
    omega
  rw [root,answer,release,ite_eq_left hit]
  rfl

include hq in
theorem branch (t : Fin 3) (n : ℕ) (hn : n < 21) (j : ℕ)
    (hj : j ∈ (active (fun k => location t (Wire.indices l i k)) n).image sibling) :
    Wire.layer L i t n j = Wire.layer l i t n j := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
  have sib (a : ℕ) : sibling a / 2 = a / 2 := by unfold sibling; split <;> omega
  have divides : 2^(n+1) ∣ N := pow_dvd_pow 2 hn
  have key := ancestor i l q hq t k (n+1) hn
  dsimp only at key
  rw [Nat.add_div_of_dvd_right divides] at key
  simp only [Wire.layer,sib,Nat.div_div_eq_div_mul,← pow_succ,key]

theorem keep (slot offset : ℕ) (data : Bytes) (h : Absorbed i l slot offset data) :
    Absorbed i L slot offset data := by
  simpa only [Absorbed,Wire.keyAt,release,disclose,ite_true] using h

include hq in
theorem retain (b : Parts) (h : Pieces H p s i b l) : Pieces H p s i b L := by
  have ix : Wire.indices L i = Wire.indices l i := by
    funext j
    rw [Wire.indices,Wire.retained]
    rfl
  have data (j : Fin 21) (t : Fin 3) : Wire.dataAt L i j t = Wire.dataAt l i j t := by
    have key := ancestor i l q hq t j 0 (by decide)
    simp only [pow_zero,Nat.div_one] at key
    rw [Wire.dataAt,ix,key]
    rfl
  obtain ⟨u,eq,a⟩ := h.initial
  obtain ⟨v,ev,d⟩ := h.ends
  obtain ⟨f,g,r,x,y⟩ := h.foldsAt
  refine ⟨h.order.trans ix.symm,⟨u,by rw [top i l q hq]; exact eq,
      fun j hj => keep i l q _ _ _ (a j hj)⟩,
    ⟨keep i l q _ _ _ f,keep i l q _ _ _ g,keep i l q _ _ _ r,keep i l q _ _ _ x,keep i l q _ _ _ y⟩,
    ⟨v,ev,fun j hj => keep i l q _ _ _ (d j hj)⟩,?_,?_⟩
  · intro j
    simp only [data]
    exact h.payload j
  · intro t u n hn j hj
    have hit := (Finset.mem_sdiff.mp hj).1
    dsimp only [u] at hit
    rw [h.order] at hit
    exact (h.nodes t n hn j hj).trans (branch i l q hq t n hn j hit).symm

def Before (r : Retry5.Trial) :=
  ∀ v ranks, r = .ok (.Ok (v,ranks)) → ∃ b, Layout H p s i v b ∧ Pieces H p s i b l

theorem after (r : Retry5.Trial) (h : Before H p s i l r) :
    Universal.Published H p s i l r := by
  intro v ranks ok q hq
  obtain ⟨b,hb,pieces⟩ := h v ranks ok
  exact ⟨b,hb,retain H p s i l q hq b pieces⟩

#print axioms branch
#print axioms retain
#print axioms after
end V2.Coupling.Publication
