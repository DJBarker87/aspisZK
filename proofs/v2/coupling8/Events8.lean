import Schedule8
noncomputable section
namespace V2.Coupling.R3.Schedule8
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint Forest Forest.Derivation.Extended
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 110000
local instance : NeZero (2*N-1) := ⟨by decide⟩
attribute [local irreducible] realArith time stops operation parentAt Online.answer
  Online.body Online.needed MultiRho3.logOf
local notation "e₀" => Cost2.v2EquivF_comp
variable (a : Online.Input) (t : IOP.Witness M) (act : ActiveFn) (w : Coins)
  (u l : Log) (i : Fin 8)
local notation "C" => (Cert.req a t act)
variable (ok : ValidPayment a t act)

theorem parentDigest (m : Fin 245) (h : before u l (readAt i m)) :
    (if h : m.val = 0 then root u i 0 else
      replies u i ⟨parentAt (stops e₀ (replies u i)) m.val,(backwards _ _ h).trans m.isLt⟩) =
      (if h : m.val = 0 then root l i 0 else
      replies l i ⟨parentAt (stops e₀ (replies l i)) m.val,(backwards _ _ h).trans m.isLt⟩) := by
    have ag := past u l i m h
    have par := parentAt_agreeTo e₀ _ _ _ ag
    by_cases z : m.val = 0
    · rw [dite_eq_left z,dite_eq_left z]
      apply old u l _ h (treeAt i 0 0)
      rw [treeTime,readTime,z]; simp
    · rw [dite_eq_right z,dite_eq_right z,ag _ (backwards _ _ z)]
      exact congrArg _ (Fin.ext par)

def packet (first : Bytes) (d : Digest) (words : ℕ → ℕ → Bytes) (o : Op) : Option Bytes :=
  match o with
  | .start => some (first ++ octets d)
  | .reseedAt => some (reseed ++ octets d)
  | .readAt tail => some (octets d ++ tail)
  | .absorb r => (Exchange.shape r).map fun (tag,n) =>
      octets d ++ [0,(160+r).toUInt8] ++ tag ++ le32 n ++ words r n
  | .skip => none

theorem packetEq (first : Bytes) (d : Digest) (f g : ℕ → ℕ → Bytes) (o : Op)
    (m parent : ℕ) (loc : locates m parent o)
    (eq : ∀ r, (m = locateRow r ∧ r ≤ 55) → ∀ b n, Exchange.shape r = some (b,n) → f r n = g r n) :
    packet first d f o = packet first d g o := by
  cases o with
  | absorb r =>
    rw [packet,packet]
    cases sh : Exchange.shape r with
    | none => rfl
    | some tn => simp only [Option.map_some,eq r loc tn.1 tn.2 sh]
  | _ => rfl

def parentKey (m : Fin 245) :=
  if h : m.val = 0 then root u i 0 else
    replies u i ⟨parentAt (stops e₀ (replies u i)) m.val,(backwards _ _ h).trans m.isLt⟩

theorem packetAt (c : Request) (m : Fin 245) : Online.transcript e₀ c w u i m =
    packet (initialKey c.publicInput) (parentKey u i m) (Online.body c w u i)
      (operation (stops e₀ (replies u i)) m.val) := by
  unfold packet Online.transcript parentKey
  dsimp only
  generalize operation (stops e₀ (replies u i)) m.val = o
  cases o <;> rfl

include ok in
theorem publicRead (m : Fin 245) (h : before u l (readAt i m))
    (onPath : needed e₀ w l i m.val) :
    Online.transcript e₀ C w u i m = Online.transcript e₀ C w l i m := by
  have ag := past u l i m h
  have op := operation_agreeTo e₀ _ _ _ ag
  have same : parentKey u i m = parentKey l i m := parentDigest u l i m h
  rw [packetAt,packetAt,same,op]
  exact packetEq _ _ _ _ _ _ _ (Forest.Derivation.Extended.Schedule.valid _ m)
    (bodyEq a t act w u l i ok m h onPath)

theorem inactive (b : Event) (off : ¬Joint.active e₀ w l b) :
    Online.next e₀ C w l b = none := by
  rcases b with ⟨⟨j,k⟩,v⟩|⟨j,m⟩
  · rw [Online.next,ite_eq_right]
    exact fun r => off ⟨r,by intro h; cases h⟩
  rw [Online.next]
  split
  next need =>
    have skip : operation (stops e₀ (replies l j)) m.val = .skip := by
      by_contra h
      exact off ⟨need,fun _ => h⟩
    unfold Online.transcript
    dsimp only
    rw [skip]
  · rfl

include ok in
theorem causal (b : Event) (h : before u l b) :
    Online.next e₀ C w u b = Online.next e₀ C w l b := by
  by_cases onPath : Joint.active e₀ w l b
  · have prev := Joint.stable e₀ w u l b h onPath
    rcases b with ⟨⟨j,k⟩,v⟩|⟨j,m⟩
    · change needed e₀ w l j (if k = 2 then 200 else 0) ∧ _ at onPath
      change needed e₀ w u j (if k = 2 then 200 else 0) ∧ _ at prev
      simp only [Online.next,prev.1,onPath.1,ite_true,trees a t act w u l j k v h]
    · change needed e₀ w l j m.val ∧ _ at onPath
      change needed e₀ w u j m.val ∧ _ at prev
      simp only [Online.next,prev.1,onPath.1,ite_true,publicRead a t act w u l j ok m h onPath.1]
  · have prev := mt (Joint.stable e₀ w l u b (fun k hk => (h k hk).symm)) onPath
    rw [inactive a t act w u b prev,inactive a t act w l b onPath]

variable (H : MultiRho3.Hash)
local notation "L" => (MultiRho3.logOf e₀ H C w)
def equations (z : Log) := ∀ b, z b = (Online.next e₀ C w z b).map (fun key => (key,H key))

include ok in
theorem complete : equations a t act w H L := by
  intro b
  obtain ⟨u,h,eq⟩ := Publication7.chronological e₀ C w H b
  exact eq.trans (by rw [causal a t act w u L ok b h])

include ok in
theorem unique (law : equations a t act w H l) : l = L := by
  have eq (n : ℕ) (b : Event) (hb : time b < n) : l b = L b := by
    induction n generalizing b with
    | zero => omega
    | succ n ih =>
      have h : before l L b := fun k hk => ih k (by omega)
      rw [law b,complete a t act w ok H b,causal a t act w l L ok b h]
  exact funext fun b => eq _ b (Nat.lt_succ_self _)

#print axioms packetEq
#print axioms packetAt
#print axioms publicRead
#print axioms causal
#print axioms complete
#print axioms unique
end V2.Coupling.R3.Schedule8
