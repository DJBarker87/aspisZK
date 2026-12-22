import Publish7
noncomputable section
namespace V2.Coupling.R3.Publication7
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

open Sound Sound.RO.Exchange.Strict.Run Forest Forest.Derivation.Extended
open Forest.Derivation.Extended.Schedule
open Wire.Joint
local instance : NeZero (2*N-1) := ⟨by decide⟩
attribute [local irreducible] Online.next time

attribute [local irreducible] replies root stops Online.body Wire.indices location
variable (e : Fin orderF ≃ F) (c : Request) (w : Coins) (H : MultiRho3.Hash)
  (l : Log) (history : ∀ j, ∃ u : Log, (∀ a, time a < time j → u a = l a) ∧
    l j = (Online.next e c w u j).map (fun b => (b,H b)))
  (i : Fin 8) (hl : live e w l i) (hv : verdict e l i = .inr (some (challenges (replies l i))))

include history hl hv in
theorem leaf (t : Fin 3) (j : Fin 21) :
    let k : Leaf := ⟨_,Wire.locate t (Wire.indices l i j)⟩
    ∃ u : Log, Wire.dataAt l i j t =
      List.ofFn (leafBytes c.arithmetic (w.expansion i) (replies u i) (i,t) k) ++
      octets (w.salt (i,t) k) := by
  intro k
  have lt : N-1+k.val < 2*N-1 := by have := k.isLt; unfold N at *; omega
  have addr : Fin.ofNat (2*N-1) (N + location t (Wire.indices l i j) - 1) = vertex (.inl k) := by
    apply Fin.ext
    rw [Wire.index]
    change (N+k.val-1)%(2*N-1) = _
    rw [show N+k.val-1 = N-1+k.val by unfold N; omega,Nat.mod_eq_of_lt lt]
  obtain ⟨u,_,eq⟩ := keyTree e c w H l history i hl hv t (vertex (.inl k))
  refine ⟨u,?_⟩
  unfold treeAt at eq
  rw [Wire.dataAt,Wire.heap,addr,Wire.keyAt,eq,treeKey,Equiv.symm_apply_apply]
  rfl

include history hl hv in
theorem frameLength (j r off : ℕ) (op : ∀ s, operation s (j%245) = .absorb r) :
    (Wire.frame l i j off).length = segment r off := by
  have on : ∀ s, operation s (Fin.ofNat 245 j).val = .absorb r := op
  obtain ⟨u,_,eq⟩ := keyFrame e c w H l history i hl hv (Fin.ofNat 245 j) r on
  unfold readAt at eq
  simp only [Wire.frame,Wire.keyAt,eq,Online.transcript,on,Wire.segment]
  cases shape r with
  | none => simp
  | some q =>
    simp only [Option.map_some,Option.getD_some,List.length_drop,List.length_append,octets,
      List.length_ofFn,List.length_cons,List.length_nil,Joint.lengths]
    have h32 : (le32 q.2).length = 4 := rfl
    rw [h32]; omega

-- Use the same small frame-offset calculations as Priv3/Priv/P12/FrameSize.
include history hl hv in
theorem frameLengths :
    (Online.Wire.semantic l i).length = 7992 ∧ (Wire.folding l i).length = 4912 ∧
    (Wire.certificate l i).length = 480 := by
  refine ⟨?_,?_,?_⟩
  · refine (combined _ _ (fun j => segment j 34) ?_).trans (by decide)
    intro j hj
    apply frameLength e c w H l history i hl hv
    intro u
    have lt := List.mem_range.mp hj
    interval_cases j <;> rfl
  · let row := fun j : ℕ => if j = 133 then 30 else if j = 193 then 31
      else if j = 196 then 32 else if j = 200 then 33 else 34
    refine (combined _ _ (fun j => segment (row j) 38) ?_).trans (by decide)
    intro j hj
    apply frameLength e c w H l history i hl hv
    intro u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl
  · refine (combined _ _ (fun j => segment (50+j) 38) ?_).trans (by decide)
    intro j hj
    apply frameLength e c w H l history i hl hv
    intro u
    have lt := List.mem_range.mp hj
    interval_cases j <;> rfl

def front (l : Log) (i : Fin 8) :=
  Wire.headerBytes ++ octets (root l i 0) ++ Online.Wire.semantic l i ++ Wire.folding l i ++
    (List.ofFn (Wire.opening l i)).flatten ++ Wire.pad l i 0 347 ++ Wire.pad l i 1 347 ++ Wire.pad l i 2 307
def inverse (l : Log) (i : Fin 8) := (List.ofFn (Wire.hintsAt l i)).flatten

include history hl hv in
theorem replayInputs (q : Sound.Sample) (hq : chooseSet (challenges (replies l i)).1.2 = some q) :
    (front l i).length = 64472 ∧ (Wire.certificate l i).length = 480 ∧
    (inverse l i).length = 420 ∧
    Wire.encode (release l i q) i = front l i ++ Wire.certificate l i ++ inverse l i ∧
    (Wire.encode (release l i q) i).length = 65372 := by
  have data (j : Fin 21) (t : Fin 3) : (Wire.dataAt l i j t).length = Forest.width (i,t)+32 := by
    obtain ⟨u,eq⟩ := leaf e c w H l history i hl hv t j
    rw [eq,List.length_append,List.length_ofFn,octets,List.length_ofFn]
  obtain ⟨a,b,d⟩ := frameLengths e c w H l history i hl hv
  obtain ⟨m,n,p⟩ := Wire.capacities l i
  have total := Wire.size l i a b d (fun j => data j 0) (fun j => data j 1) (fun j => data j 2) m n p
  have hint : (inverse l i).length = 420 := by
    have row (j) : (Wire.hintsAt l i j).length = 20 := by
      unfold Wire.hintsAt
      apply lengthOf _ 4
      intro; rfl
    exact lengthOf _ _ row
  rw [publication i l q hq]
  refine ⟨?_,d,hint,rfl,total⟩
  change (front l i ++ Wire.certificate l i ++ inverse l i).length = 65372 at total
  rw [List.length_append,List.length_append,d,hint] at total
  omega

#print axioms leaf
#print axioms frameLength
#print axioms frameLengths
#print axioms replayInputs
end V2.Coupling.R3.Publication7
