import nkwallet.join.Return14NK

noncomputable section
namespace V2.Coupling.NK.Fourteen
open R3 Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online
open AspisV2Prover f5w24_prover
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

-- On the successful I/O path the file grows by one record per fresh pair.
-- The in-memory lookup uses only the first 64 bytes.
def pair (k : Key) := octets k.1 ++ octets k.2
def payload (i : ℕ) (k : Key) := pair k ++ ProverRefine2.le64 i
def record80 (H : MultiRho3.Hash) (i : ℕ) (k : Key) :=
  payload i k ++ (octets (H (payload i k))).take 8

theorem sizes (H : MultiRho3.Hash) (i : ℕ) (k : Key) :
    (pair k).length = 64 ∧ (payload i k).length = 72 ∧ (record80 H i k).length = 80 := by
  simp only [record80,payload,pair,List.length_append,List.length_take,octets,List.length_ofFn,
    show (ProverRefine2.le64 i).length = 8 from rfl]
  decide

theorem distinct : Function.Injective pair := by
  intro a b h
  have inj : Function.Injective octets := by
    intro x y eq
    have e : block x = block y := by rw [block,block,eq]
    rw [← roundtrip x,e,roundtrip]
  have n (x : Digest) : (octets x).length = 32 := by simp [octets]
  have fst := congrArg (List.take 32) h
  have snd := congrArg (List.drop 32) h
  unfold pair at fst snd
  rw [← n a.1,List.take_left,n,← n b.1,List.take_left] at fst
  rw [← n a.1,List.drop_left,n,← n b.1,List.drop_left] at snd
  exact Prod.ext (inj fst) (inj snd)

def scan (disk : List Bytes) := (disk.map (List.take 64)).reverse
def has (disk : List Bytes) (k : Key) := pair k ∈ scan disk

theorem append (H : MultiRho3.Hash) (disk : List Bytes) (k : Key) :
    scan (disk ++ [record80 H disk.length k]) = pair k :: scan disk := by
  have head : (record80 H disk.length k).take 64 = pair k := by
    rw [record80,payload,List.append_assoc,← (sizes H disk.length k).1,List.take_left]
  simp [scan,head]

structure Receipt where
  out : Retry5.NK.Output
  disk : List Bytes
  checksums : List Bytes

-- Only nonce checksum queries appear here. The retry seed is already in Step.
def reserveRun (H : MultiRho3.Hash) : (n : ℕ) → (Fin n → Step) → List Bytes → Receipt
  | 0,_,d => ⟨exhausted,d,[]⟩
  | n+1,x,d =>
    let a := x 0
    if has d a.key then ⟨refused,d,[]⟩ else
    let next := d ++ [record80 H d.length a.key]
    let later := match Retry5.NK.classify (item a) with
      | .inl _ => reserveRun H n (Fin.tail x) next
      | .inr o => ⟨o.getD exhausted,next,[]⟩
    {later with checksums := payload d.length a.key :: later.checksums}

theorem ledger (H : MultiRho3.Hash) (n : ℕ) (x : Fin n → Step) (d : List Bytes) (z : Ledger)
    (init : scan d = z.map pair) :
    let r := reserveRun H n x d
    r.out = (walk n x z).out ∧ scan r.disk = (walk n x z).store.map pair ∧
    r.disk.length = d.length + r.checksums.length ∧ r.checksums.length ≤ n := by
  induction n generalizing d z with
  | zero => exact ⟨rfl,init,rfl,le_rfl⟩
  | succ n ih =>
    have dup : has d (x 0).key ↔ (x 0).key ∈ z := by
      rw [has,init,List.mem_map]
      exact ⟨fun ⟨_,m,e⟩ => distinct e ▸ m,fun m => ⟨_,m,rfl⟩⟩
    simp only [reserveRun,walk,R3.reserve,dup]
    by_cases mem : (x 0).key ∈ z
    · simp [mem,init]
    simp only [mem,ite_false]
    let next := d ++ [record80 H d.length (x 0).key]
    have fresh : scan next = ((x 0).key :: z).map pair := by rw [append,init,List.map_cons]
    cases h : Retry5.NK.classify (item (x 0)) with
    | inr v => simp [append,init]
    | inl j =>
      obtain ⟨out,store,len,cost⟩ := ih (Fin.tail x) next ((x 0).key :: z) fresh
      refine ⟨out,store,?_,Nat.succ_le_succ cost⟩
      change (reserveRun H n (Fin.tail x) next).disk.length =
        d.length + (_ :: (reserveRun H n (Fin.tail x) next).checksums).length
      rw [len,List.length_cons]
      simp [next,add_assoc,add_comm]

variable (H : MultiRho3.Hash) (s d : Digest) (u : InputPair) (lo hi : SharedLoPoints)
  (body : Fin 8 → List Bytes)
local notation "X" => (schedule H s d u lo hi body)

theorem reserved (file : List Bytes) (z : Ledger) (init : scan file = z.map pair)
    (unique : (inserted (reached 8 X) z).Nodup)
    (a : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (b : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    let r := reserveRun H 8 X file
    r.out = driver H u.pub u.trace s ∧ scan r.disk = (inserted (reached 8 X) z).map pair ∧
      r.disk.length = file.length + r.checksums.length ∧ r.checksums.length ≤ 8 := by
  obtain ⟨out,store,cost⟩ := ledger H 8 X file z init
  obtain ⟨seq,ins,_⟩ := driver_eq H s d u lo hi body z unique a b
  exact ⟨out.trans seq,store.trans (congrArg (List.map pair) ins),cost⟩

#print axioms sizes
#print axioms distinct
#print axioms append
#print axioms ledger
#print axioms reserved
end V2.Coupling.NK.Fourteen
