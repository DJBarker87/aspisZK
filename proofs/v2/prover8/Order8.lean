import WireBase8

namespace V2.Prover8.Witness
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3.Campaign.Seeded.Online
open scoped V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def absent (u : Locations) (n : ℕ) :=
  let a := List.ofFn fun j => u j / 2^n
  ((a.map sibling).filter (fun i => !(a.contains i))).dedup

def needed (u : Locations) (n : ℕ) :=
  List.insertionSort (· ≤ ·) (absent u n)

theorem sorted (u : Locations) (n : ℕ) :
    ((active u n).image sibling \ active u n).sort (· ≤ ·) = needed u n := by
  have hs : (needed u n).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  apply List.Perm.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm) (Finset.pairwise_sort _ _) hs
  apply List.Perm.trans _ (List.perm_insertionSort (· ≤ ·) (absent u n)).symm
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (show (absent u n).Nodup from List.nodup_dedup _)]
  intro i
  have ha (j : ℕ) : j ∈ active u n ↔ j ∈ List.ofFn (fun k => u k / 2^n) := by
    simp only [active,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  simp only [Finset.mem_sort,Finset.mem_sdiff,Finset.mem_image,ha,absent,List.mem_dedup,
    List.mem_filter,List.mem_map]
  simp

def level (l : Log) (t : Fin 3) (u : Locations) (n : ℕ) : Bytes :=
  (needed u n).flatMap fun j =>
    let b := Wire.heap l 0 t (N / 2^(n+1) + j/2)
    List.ofFn fun i : Fin 32 => b[2+32*(j%2)+i.val]?.getD 0

theorem missing (l : Log) (t : Fin 3) (u : Locations)
    (hu : (fun j => location t (Wire.indices l 0 j)) = u) :
    Wire.missing l 0 t = (List.range 21).flatMap (level l t u) := by
  unfold Wire.missing
  rw [hu]
  simp only [siblings,sorted,Wire.layer,octets_eq]
  rfl

def opening (l : Log) (is : Fin 21 → Line₁) (j : Fin 21) :=
  let data := fun t => (Wire.heap l 0 t (N + location t (is j))).drop 2
  (data 0).take 512 ++ (data 1).take 160 ++ (data 0).drop 512 ++ (data 1).drop 160 ++ data 2

theorem openings (l : Log) (is : Fin 21 → Line₁) (eq : Wire.indices l 0 = is) :
    Wire.opening l 0 = opening l is := by
  funext j
  unfold Wire.opening Wire.dataAt
  rw [eq]
  rfl

theorem geometries (l : Log) (is : Fin 21 → Line₁) (eq : Wire.indices l 0 = is) :
    Wire.hintsAt l 0 = fun j => quick (is j) := by
  funext j
  change hintBytes (Wire.indices l 0 j) = _
  rw [eq,hints]

#print axioms sorted
#print axioms missing
#print axioms openings
#print axioms geometries
end
end V2.Prover8.Witness
