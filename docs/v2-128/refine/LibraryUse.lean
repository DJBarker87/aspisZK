import LibraryLaws
import SingleVerdict
import PairVerdict
import Simul
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_core.field.quintic
open scoped Classical
noncomputable section

theorem single_verdict_library (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest)
    (r : Block) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared false ix src n nodes xs) :
    ∃ ks result j u, verify_parents_prefixed_f5 sha s r ix src.1 n nodes.1 =
      Result.ok (result,j,u) ∧ Report H false nodes xs r r ks result :=
  single_verdict H hash root_law s r ix src n nodes xs ready

#print axioms single_verdict_library

theorem pair_verdict_library (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest)
    (r q : Block) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared true ix src n nodes xs) :
    ∃ ks result j u v, verify_parents_pair_prefixed_f5 sha s r q ix src.1 src.2 n nodes.1 nodes.2 =
      Result.ok (result,j,u,v) ∧ Report H true nodes xs r q ks result :=
  pair_verdict H hash root_law s r q ix src n nodes xs ready

#print axioms pair_verdict_library

theorem simultaneous_library (H : Bytes → Block) (h : SHA H)
    (s : SolanaDigest) (state : Block) (data : Slice U8) :
    let d := H (row27 state data)
    let r := sample_ood_f_simul sha state data s
    (Miss H d 0#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ u a, First H d 0#u8 0 a u ∧ ((Miss H d 1#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ v b, First H d 1#u8 0 b v ∧ ((Miss H d 2#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ w c, First H d 2#u8 0 c w ∧
      r = Result.ok (if Different u v w then some (triple u v w,H (stateKey d a b c)) else none))) :=
  simultaneous H h option_laws s state data

#print axioms simultaneous_library

end
end V2.Refine
