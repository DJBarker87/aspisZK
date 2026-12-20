import DoubleRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def drive (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize) :
    Result (Keys × Usize × PrefixedNode × Bank × Usize × Usize) := do
  if d then
    let (j,u,v,a,b,l,r) ← parent_pair_level_loop sha s ix n k buf (Slice.len nodes.1)
      src.1 dst.1 nodes.1 src.2 dst.2 nodes.2 i w
    Result.ok (j,u,v,(a,b),l,r)
  else
    let (j,u,v,a,l,r) ← parent_level_loop sha s ix n k buf (Slice.len nodes.1)
      src.1 dst.1 nodes.1 i w
    Result.ok (j,u,v,(a,dst.2),l,r)

theorem drive_end (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (w : Usize) :
    drive d s n k src dst nodes ix buf n w = Result.ok (ix,k,buf,dst,n,w) := by
  cases d
  · simp only [drive,Bool.false_eq_true,↓reduceIte,parent_level_loop]
    rw [loop]
    simp only [parent_level_loop.body,lt_self_iff_false,↓reduceIte,bind_ok]
    rfl
  · simp only [drive,↓reduceIte,parent_pair_level_loop]
    rw [loop]
    simp only [parent_pair_level_loop.body,lt_self_iff_false,↓reduceIte,bind_ok]
    rfl

theorem drive_join (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (x y : Cell)
    (ha : Holds d src i x) (hb : Holds d src (inc i) y) :
    drive d s n k src dst nodes ix buf i w =
      drive d s n k src (storeNode d dst w (H (branch x.a y.a)) (H (branch x.b y.b)))
        nodes (put ix w (parent (get21 ix i))) buf (inc (inc i)) (inc w) := by
  cases d
  · have e := paired H hash s n k src.1 dst.1 nodes.1 ix buf i w hw hn hi hj same _ _ ha.1 hb.1
    simp only [drive,Bool.false_eq_true,↓reduceIte,parent_level_loop]
    rw [loop]
    simp only [e,bind_ok,step_two i n hi hj,storeNode,Bool.false_eq_true,↓reduceIte]
  · have e := double_join H hash s n k src dst nodes ix buf i w hw hn hi hj same x y ha hb
    simp only [drive,↓reduceIte,parent_pair_level_loop]
    rw [loop]
    simp only [e,bind_ok,step_two i n hi hj]

theorem drive_short (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (short : nextAt k > Slice.len nodes.1) :
    ∃ out, drive d s n k src dst nodes ix buf i w = Result.ok (ix,k,buf,out,i,w) := by
  cases d
  · obtain ⟨a,e⟩ := truncated s n k src.1 dst.1 nodes.1 ix buf i w hw hn hi alone short
    refine ⟨(a,dst.2),?_⟩
    simp only [drive,Bool.false_eq_true,↓reduceIte,parent_level_loop]
    rw [loop]
    simp only [e,bind_ok]
    rfl
  · obtain ⟨a,b,e⟩ := double_short s n k src dst nodes ix buf i w hw hn hi alone short
    refine ⟨(a,b),?_⟩
    simp only [drive,↓reduceIte,parent_pair_level_loop]
    rw [loop]
    simp only [e,bind_ok]
    rfl

theorem drive_lone (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val+32 ≤ nodes.1.val.length) (hk' : k.val+32 ≤ nodes.2.val.length)
    (x : Cell) (a b : Digest) (ha : Holds d src i x)
    (hb : bytes ((nodes.1.val.drop k.val).take 32) = octets a)
    (hc : bytes ((nodes.2.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    ∃ buf', tag buf' ∧ drive d s n k src dst nodes ix buf i w =
      drive d s n (nextAt k) src (storeNode d dst w (H (sideKey (get21 ix i) x.a a))
        (H (sideKey (get21 ix i) x.b b))) nodes (put ix w (parent (get21 ix i))) buf' (inc i) (inc w) := by
  cases d
  · obtain ⟨v,t,e⟩ := lone H hash s n k src.1 dst.1 nodes.1 ix buf i w hw hn hi alone hk _ _ ha.1 hb ht
    refine ⟨v,t,?_⟩
    simp only [drive,Bool.false_eq_true,↓reduceIte,parent_level_loop]
    rw [loop]
    simp only [e,bind_ok,storeNode,Bool.false_eq_true,↓reduceIte]
  · obtain ⟨v,t,e⟩ := double_lone H hash s n k src dst nodes ix buf i w hw hn hi alone hk hk' x a b ha hb hc ht
    refine ⟨v,t,?_⟩
    simp only [drive,↓reduceIte,parent_pair_level_loop]
    rw [loop]
    simp only [e,bind_ok]

#print axioms drive_end
#print axioms drive_join
#print axioms drive_short
#print axioms drive_lone
end
end V2.Refine
