import Model12
noncomputable section
namespace V2.Coupling.Twelve
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000

variable (e : Fin orderF ≃ F) (c : Request) (w : Coins) (l : Log)
  (H : MultiRho3.Hash) (i : Fin 8)
  (law : ∀ b, l b = (Online.next e c w l b).map (fun k => (k,H k)))
  (hl : live e w l i) (hv : verdict e l i = .inr (some (challenges (replies l i))))
attribute [local irreducible] Online.body replies root stops Wire.encode

private theorem strip (d : Digest) (a : UInt8) (n : ℕ) (rest : Bytes) :
    (octets d ++ [0,a] ++ [] ++ le32 n ++ rest).drop 38 = rest := by
  have h : (octets d ++ [0,a] ++ [] ++ le32 n).length = 38 := by
    simp only [List.length_append,octets,List.length_ofFn,List.length_cons,List.length_nil,
      show (le32 n).length = 4 from rfl]
  exact h ▸ List.drop_left

include law hl hv in
theorem readBody (q : Sound.Sample) (j r n : ℕ)
    (op : ∀ s, operation s (j%245) = .absorb r) (fmt : shape r = some ([],n)) :
    Wire.frame (release l i q) i j 38 = Online.body c w l i r n := by
  have enabled := Joint.needed_of_won e w l i hl hv (Fin.ofNat 245 j).val
  have on : ∀ s, operation s (Fin.ofNat 245 j).val = .absorb r := op
  have eq := law (.inr (i,Fin.ofNat 245 j))
  rw [Online.next,ite_eq_left enabled] at eq
  simp only [Wire.frame,Wire.keyAt,release,disclose,ite_true,eq,Online.transcript,on,fmt,
    Option.map_some,Option.getD_some]
  exact strip _ _ _ _

def chunk (b : Bytes) (off len : ℕ) := (b.drop off).take len
private theorem slice (x y z : Bytes) (a n : ℕ) (left : x.length = a) (size : y.length = n) :
    chunk (x ++ y ++ z) a n = y := by
  rw [chunk,List.append_assoc,← left,List.drop_left,← size,List.take_left]

include law hl hv in
theorem measuredFrame (q : Sound.Sample) (j r off : ℕ)
    (op : ∀ s, operation s (j%245) = .absorb r) :
    (Wire.frame (release l i q) i j off).length = Wire.segment r off := by
  have enabled := Joint.needed_of_won e w l i hl hv (Fin.ofNat 245 j).val
  have on : ∀ s, operation s (Fin.ofNat 245 j).val = .absorb r := op
  have eq := law (.inr (i,Fin.ofNat 245 j))
  rw [Online.next,ite_eq_left enabled] at eq
  simp only [Wire.frame,Wire.keyAt,release,disclose,ite_true,eq,Online.transcript,on,Wire.segment]
  cases shape r with
  | none => simp
  | some v =>
    simp only [Option.map_some,Option.getD_some,List.length_drop,List.length_append,octets,
      List.length_ofFn,List.length_cons,List.length_nil,Joint.lengths]
    rw [show (le32 v.2).length = 4 from rfl]
    omega

include law hl hv in
theorem entryDigest (q : Sound.Sample) :
    (Wire.keyAt (release l i q) (.inr (i,193))).take 32 = octets (replies l i 192) := by
  have eq := law (.inr (i,193))
  have enabled := Joint.needed_of_won e w l i hl hv (193 : Fin 245).val
  rw [Online.next,ite_eq_left enabled] at eq
  have op : ∀ s, operation s (193 : Fin 245).val = .absorb 31 := fun _ => rfl
  simp only [Wire.keyAt,release,disclose,ite_true,eq,Online.transcript,op,
    show shape 31 = some ([],40) from rfl,Option.map_some,Option.getD_some,List.append_assoc]
  have take (d : Digest) (tail : Bytes) : (octets d ++ tail).take 32 = octets d := by
    have len : (octets d).length = 32 := by rw [octets,List.length_ofFn]
    exact len ▸ List.take_left
  rw [take]
  rfl

include law hl hv in
theorem publishedBodies (q : Sound.Sample) :
    let proof := Wire.encode (release l i q) i
    chunk proof 8040 1800 = Online.body c w l i 30 1800 ∧
    chunk proof 9840 40 = Online.body c w l i 31 40 ∧
    chunk proof 9880 240 = Online.body c w l i 32 240 ∧
    chunk proof 10120 272 = Online.body c w l i 33 272 ∧
    chunk proof 10392 2560 = Online.body c w l i 34 2560 := by
  intro proof
  have sem : (Online.Wire.semantic (release l i q) i).length = 7992 := by
    refine (combined _ _ (fun j => segment j 34) ?_).trans (by decide)
    intro j hj
    apply measuredFrame e c w l H i law hl hv
    intro u
    have lt := List.mem_range.mp hj
    interval_cases j <;> rfl
  let u := release l i q
  let a := Wire.headerBytes ++ octets (root u i 0) ++ Online.Wire.semantic u i
  have start : a.length = 8040 := by
    have r : (octets (root u i 0)).length = 32 := by rw [octets,List.length_ofFn]
    simp only [a,List.length_append,r,show Wire.headerBytes.length = 16 from rfl]
    rw [show (Online.Wire.semantic u i).length = 7992 from sem]
  have f := readBody e c w l H i law hl hv q
  have fold : Wire.folding u i = Online.body c w l i 30 1800 ++ Online.body c w l i 31 40 ++
      Online.body c w l i 32 240 ++ Online.body c w l i 33 272 ++ Online.body c w l i 34 2560 := by
    simp only [u,Wire.folding,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      f 133 30 1800 (fun _ => rfl) rfl,f 193 31 40 (fun _ => rfl) rfl,
      f 196 32 240 (fun _ => rfl) rfl,f 200 33 272 (fun _ => rfl) rfl,
      f 204 34 2560 (fun _ => rfl) rfl,List.append_assoc]
  obtain ⟨z,hz⟩ : ∃ z : Bytes, proof = a ++ Wire.folding u i ++ z := by
    unfold proof Wire.encode
    simp only [List.append_assoc]
    refine ⟨(List.ofFn (Wire.opening u i)).flatten ++ Wire.pad u i 0 347 ++
      Wire.pad u i 1 347 ++ Wire.pad u i 2 307 ++ Wire.certificate u i ++
      (List.ofFn (Wire.hintsAt u i)).flatten,?_⟩
    simp only [a,u,List.append_assoc]
  rw [hz,fold]
  have cut (x y z : Bytes) (a n : ℕ) (left : x.length = a) (size : y.length = n) :
      chunk (x ++ (y ++ z)) a n = y := by rw [← List.append_assoc]; exact slice x y z a n left size
  simp only [List.append_assoc]
  have b := Joint.lengths c w l i
  refine ⟨?_,?_⟩
  · apply cut <;> simp only [List.length_append,start,b] <;> rfl
  rw [← List.append_assoc a]
  refine ⟨?_,?_⟩
  · apply cut <;> simp only [List.length_append,start,b] <;> rfl
  rw [← List.append_assoc (a ++ _)]
  refine ⟨?_,?_⟩
  · apply cut <;> simp only [List.length_append,start,b] <;> rfl
  rw [← List.append_assoc ((a ++ _) ++ _)]
  refine ⟨?_,?_⟩
  · apply cut <;> simp only [List.length_append,start,b] <;> rfl
  rw [← List.append_assoc (((a ++ _) ++ _) ++ _)]
  apply cut <;> simp only [List.length_append,start,b] <;> rfl
#print axioms measuredFrame
#print axioms entryDigest
#print axioms readBody
#print axioms publishedBodies
end V2.Coupling.Twelve
