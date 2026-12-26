import Normal12
noncomputable section
namespace V2.Coupling.Twelve
open Sound Sound.IOP Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint
open R3.Witness
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

abbrev nMax := 2^20
abbrev rMax := 2^96 + 1369*nMax + 2^28*nMax

variable {K I V : Type} [Fintype K] (keys : PMF K)
    (e : Fin orderF ≃ F) (π : Equiv.Perm Observer.Expansion)
    (D : Geometry M F G) (family : K → I → PublicPayment)
    (v : ∀ x j, ValidTrace (Payment.Pin3.relation (statement (family x j)).statement D))

def rows (x : K) (j : I) : Rows := fun c r => (v x j).1 c (Payment.number.symm r)

omit [Fintype K] in
theorem decoded (x : K) (j : I) : logical (rows D family v x j) = (v x j).1 := by
  funext c r
  simp only [logical,rows,Equiv.symm_apply_apply]

def payment (x : K) (j : I) : Online.Witness (statement (family x j)) :=
  let a := rows D family v x j
  let b := logical (clean a)
  let t := Attempted.coeffWitness b
  let u := statement (family x j)
  ⟨D,⟨b,(validity D a u.statement).mpr (by rw [decoded]; exact (v x j).2)⟩,
    fun _ _ _ _ => ⟨0,0,0,((0,0),(0,0)),0,0,0⟩,
    realArith e u t (Helper3.rustActOf u.statement t)⟩

variable {r : ℕ} (client : K → Client I V nMax r)
local notation "W" => payment e D family v
def real12 :=
  keys.bind fun x =>
    let table := universeFor π e (family x) (W x) (client x)
    let tape : PMF (MultiRho3.Randomness table nMax) :=
      (ZK3.uniformOfFintype (Deferred.Table table)).bind fun u =>
        (ZK3.uniformOfFintype (Fin nMax → Digest)).bind fun s => PMF.pure (u,s)
    (runWith π e (family x) (W x) (client x) tape).map fun z => (x,z)

def ideal :=
  keys.bind fun x =>
    (interact12 e (family x) (client x) start).map fun z => (x,z)

-- The observer retains x, so tests may depend on the key and the entire record.
theorem campaign (budget : r ≤ rMax) :
    Close (real12 keys e π D family v client) (ideal keys e family client) (620901/10^45) := by
  apply PrivateDraws.constant
  intro x
  have h := privacyWith π e (family x) (W x) (client x) _ rfl
    (2^96) nMax nMax budget (fun j => realArith_isRealMasked e (statement (family x j)) _ (normalised (rows D family v x j)) (Helper3.rustActOf (statement (family x j)).statement _))
  intro test
  simp only [PMF.bind_map]
  exact (h (fun z => test (x,z))).trans owner_campaignBound_enclosure.2.le

theorem record (budget : r ≤ rMax) :
    let log := fun x => recordAll (client x) []
    Close (real12 keys e π D family v log) (ideal keys e family log) (620901/10^45) :=
  campaign keys e π D family v _ budget

#print axioms decoded
#print axioms payment
#print axioms StrictRank.publishes12
#print axioms Attempted.projected8Privacy
#print axioms Joint.swapCoins_inj
#print axioms Joint.swapCoins_coupled
#print axioms Joint.goodIdeal_compl_bound
#print axioms MultiRho3.privacyWith
#print axioms campaign
#print axioms record
end V2.Coupling.Twelve
