import RowSegments
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

variable {H : Bytes → Block} {x : Bytes} {st t : State} {ks : List Bytes} {data : Slice U8}

theorem one_short (h : SHA H) (stops : Stops) (r : U8) (hr : r.val = 31 ∨ r.val = 35)
    (len : data.val.length < 2^32) (fr : ∀ claims, frameBytes x claims r.val = some (frame r data))
    {q} (run : Returns H (Observed.TranscriptF5_scalar_f st r data false) (q,t) ks) :
    OneRow H x stops st.state t.state ks r.val 3 := by
  obtain ⟨_,ev,_⟩ := scalar_log H h st r data len
  obtain ⟨eq,rfl⟩ := run.same ev
  cases eq
  exact ⟨rfl,fun claims all pre post order j pos =>
    short_position H x claims stops all pre post j _ hr st _ (fr claims) pos order⟩

theorem one_pair_row (h : SHA H) (stops : Stops) (r : U8) (hr : r.val = 32 ∨ r.val = 33)
    (len : data.val.length < 2^32) (fr : ∀ claims, frameBytes x claims r.val = some (frame r data))
    {q} (run : Returns H (Observed.TranscriptF5_scalar_g st r data false) (q,t) ks) :
    OneRow H x stops st.state t.state ks r.val 4 := by
  obtain ⟨_,ev⟩ := pair_run H h st r data len
  obtain ⟨eq,rfl⟩ := run.same ev
  cases eq
  refine ⟨rfl,?_⟩
  intro claims all pre post order j pos
  apply special_step H st r data _ _ stops (fr claims) (.inr hr) _ pre.reverse post.reverse _ j
    (by rw [pos,List.length_reverse])
  simp [order,show r.val ≠ 30 by omega]

theorem affine_size (d : Block) : (affineCalls d).length = 58 := by
  have aux (l : List ℕ) : (l.flatMap fun i => [affineKey d (i+1) 0,affineKey d (i+1) 1]).length =
      2*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,
        List.length_nil]; omega
  simp only [affineCalls,aux,List.length_range]

theorem one_affine (h : SHA H) (stops : Stops) (len : data.val.length < 2^32)
    (fr : ∀ claims, frameBytes x claims 30 = some (frame 30#u8 data))
    {q} (run : Returns H (Observed.TranscriptF5_sample_affine_g st 30#u8 data) (q,t) ks) :
    OneRow H x stops st.state t.state ks 30 60 := by
  obtain ⟨_,ev,_⟩ := affine_run H h st data len
  obtain ⟨eq,rfl⟩ := run.same ev
  cases eq
  refine ⟨by simp [affine_size],?_⟩
  intro claims all pre post order j pos
  apply special_step H st 30#u8 data _ _ stops (fr claims) (.inl rfl) _ pre.reverse post.reverse _ j
    (by exact pos.trans List.length_reverse.symm)
  simp [order]

#print axioms one_short
#print axioms one_pair_row
#print axioms affine_size
#print axioms one_affine
end
end V2.Refine
