import WireAssemblyPart1
import Salt10

namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Prover9 V2.ProverRefine2 V2.ProverRefine4 V2.ProverRefine3
open aspis_core.field aspis_core.field.quintic
open V2.ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def window (bs : Bytes) := ((bs.drop 12952).drop 672).take 32

theorem window_at (pre first rest : Bytes) (len : pre.length = 12952)
    (enough : 704 ≤ first.length) :
    window (pre ++ (first ++ rest)) = (first.drop 672).take 32 := by
  have le : 672 ≤ first.length := by omega
  rw [window,← len,List.drop_left,List.drop_append_of_le_length le,
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem extract (a b x c : Bytes) (ha : a.length = 512)
    (hb : b.length = 160) (hx : x.length = 32) :
    ((a ++ b ++ x ++ c).drop 672).take 32 = x := by
  have len : (a ++ b).length = 672 := by rw [List.length_append,ha,hb]
  rw [List.append_assoc (a ++ b),← len,List.drop_left,← hx,List.take_left]

theorem opening_salt (O : Bytes → Block)
    (base : Array (Array M31 1024#usize) 27#usize)
    (h1 h2 d : Array Quintic 1024#usize) (q : Fin 256 → G)
    (s t u : Block) (i : ℕ) (hi : i < N) :
    let x := openingBytes O base h1 h2 d q s t u i hi
    (x.drop 672).take 32 = octets (value (saltBlock O s i)) := by
  dsimp only [openingBytes]
  rw [List.append_assoc _ _ (octets _),List.append_assoc _ _ (_ ++ _)]
  apply extract
  · rw [c1LeafBytes,List.length_ofFn]
  · rw [c2LeafBytes,List.length_ofFn]
  · rw [octets_value,V2.ProverRefine2.bytes,List.length_map]
    exact Array.property _

theorem first_window (pre : Bytes) (f : Fin 21 → Bytes) (rest : Bytes)
    (hp : pre.length = 12952) (x : Bytes)
    (read : ((f 0).drop 672).take 32 = x) (hx : x.length = 32) :
    window (pre ++ (List.ofFn f).flatten ++ rest) = x := by
  have len := congrArg List.length read
  rw [List.length_take,List.length_drop,hx] at len
  rw [List.append_assoc,List.ofFn_succ,List.flatten_cons,List.append_assoc (f 0),
    window_at _ _ _ hp (by omega),read]

theorem prefix_length (sem : List U8) (o i a b f : Bytes) (root : Block)
    (hs : sem.length = 8024) (ho : o.length = 1800) (hi : i.length = 40)
    (ha : a.length = 240) (hb : b.length = 240) (hf : f.length = 2560) :
    (Wire.headerBytes ++ bytes sem ++
      (o ++ i ++ a ++ octets (value root) ++ b ++ f)).length = 12952 := by
  have header : Wire.headerBytes.length = 16 := by decide
  have hr : (octets (value root)).length = 32 := by
    rw [octets_value,V2.ProverRefine2.bytes,List.length_map,root.property]; rfl
  simp only [List.length_append,header,V2.ProverRefine2.bytes,List.length_map,hs,ho,hi,ha,hr,hb,hf]

#print axioms window_at
#print axioms opening_salt
#print axioms first_window
#print axioms prefix_length
end
end V2.Prover10
