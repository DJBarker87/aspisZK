import CoinRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def width27 (s : Stops) := 6 + (s.outside 0).val + (s.outside 1).val + (s.outside 2).val
def width34 (s : Stops) := 1 + 2*(s.scan.val+1)

variable {H : Bytes → Block} {x : Bytes} {st t : State} {ks : List Bytes} {data : Slice U8}

theorem query_count (H : Bytes → Block) (i : ℕ) (d : Block) :
    (queryCalls H i d).length = 2*i := by
  induction i generalizing d with
  | zero => rfl
  | succ i ih => simp only [queryCalls,List.length_cons,ih]; omega

theorem one_scan (h : SHA H) (len : data.val.length < 2^32)
    (fr : ∀ claims, frameBytes x claims 34 = some (frame 34#u8 data))
    {q} (run : Returns H (Observed.TranscriptF5_queries st 34#u8 data) (.Ok q,t) ks) :
    ∃ scan, ∀ outside, let stops : Stops := ⟨outside,scan⟩
      OneRow H x stops st.state t.state ks 34 (width34 stops) := by
  obtain ⟨_,_,i,ev,_⟩ := query_schedule H h st data len
  obtain ⟨eq,rfl⟩ := run.same ev
  rw [Prod.mk.injEq] at eq
  rw [eq.2]
  refine ⟨i,fun out => ⟨by simp [query_count,width34,Nat.add_comm],?_⟩⟩
  intro claims all pre post order j pos
  exact logged_step H _ _ _ _ (fr claims) ⟨out,i⟩ _ _ _ order j pos

theorem one_outside (h : SHA H) (s : SolanaDigest) (a : Block)
    (fr : ∀ claims, frameBytes x claims 27 = some ([0,187] ++ bytes data.val))
    {ps seed ls} (run : Returns H (Observed.sample_ood_f_simul a data s) (some (ps,seed)) ks)
    (next : Returns H (Observed.TranscriptF5_new s seed .S2) st ls) :
    ∃ outside, ∀ scan, let stops : Stops := ⟨outside,scan⟩
      OneRow H x stops a st.state (ks ++ ls) 27 (width27 stops) := by
  obtain ⟨_,_,_,u,v,w,f,g,k,_,_,rfl,rfl⟩ := outside_run h s _ _ run
  obtain ⟨rfl,rfl⟩ := next.same (reseed_run _ h _ _)
  let out : Fin 3 → Fin 16 := ![⟨u.val,f.2.1⟩,⟨v.val,g.2.1⟩,⟨w.val,k.2.1⟩]
  refine ⟨out,?_⟩
  intro i stops
  have last : LastDraw stops u v w := ⟨rfl,rfl,rfl⟩
  constructor
  · simp only [List.length_append,List.length_cons,List.length_nil,retries,attempts,
      List.length_map,List.length_range,width27,last.1,last.2.1,last.2.2]
    omega
  intro claims all pre post order j pos
  exact step27 H a data x claims (fr claims) stops u v w last all.reverse pre.reverse
    post.reverse (by simp [order]) j (pos.trans List.length_reverse.symm)

#print axioms query_count
#print axioms one_scan
#print axioms one_outside
end
end V2.Refine
