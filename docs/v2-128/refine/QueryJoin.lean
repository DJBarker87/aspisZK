import QueryPosition
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run

def Sampled (H : Bytes → Block) (ks : List Bytes) (b : Slice U8) (q : Keys)
    (lines : Fin 21 → Line₁) :=
  (∀ j, (at21 q j).val = (line (lines j)).val) ∧
  (seen q 21#usize).Nodup ∧
  ∃ (st : State) (data : Slice U8) (last : Fin 8) (pre post : List Bytes),
    let k := absorbKey st 34#u8 data
    let d := H k
    let n := last.val+1
    ks = pre ++ (k :: queryCalls H n d) ++ post ∧
    (∀ claims (stops : Stops), stops.scan = last → ∀ script : Script ks.reverse.length,
      (script .queries 0).pos.val = pre.length →
        step (history H ks) script (bytes b.val) claims stops (value st.state) 34 =
          some (value (afterBlocks H n d))) ∧
    ∀ probe : Fin 8 → Option Digest,
      (∀ j : Fin 8, j.val < n → probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) →
      ∃ set : Finset Line₁, Partial.scan 64 (Partial.unpack probe) ∅ = some set ∧
        set.map lineIndex = (seen q 21#usize).toFinset ∧ set.card = 21

theorem sampled (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (g g' : BatchValues) (p : PreparedF5W24) (ks tail : List Bytes)
    (valid : wireChecks (bytes b.val))
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g)
      (.Ok p,g') ks) :
    ∃ lines, Sampled H (ks ++ tail) b p.queries lines := by
  obtain ⟨st,data,next,pre,read,call,order⟩ := prep_query H h pub slices b s g g' p ks run
  obtain ⟨len,fr⟩ := final_frame b data valid read
  obtain ⟨u,v,last,⟨er,log⟩,good,_,scan⟩ := query_schedule H h st data (by omega)
  rw [Observed.back_TranscriptF5_queries,call,Result.ok.injEq,Prod.mk.injEq] at er
  have full : v = 21#usize := by
    by_contra ne
    simp [queryResult,ne] at er
  subst v
  have same : u = p.queries := by simpa [queryResult] using er.1.symm
  subst u
  obtain ⟨lines,atLines⟩ := array_lines _ good
  let post := callsOf (Observed.TranscriptF5_scalar_f next 35#u8 (Array.to_slice (Std.Array.empty U8)) false) H ++ tail
  have eq : ks ++ tail = pre ++ (absorbKey st 34#u8 data ::
      queryCalls H (last.val+1) (H (absorbKey st 34#u8 data))) ++ post := by
    rw [order,log,List.append_assoc _ _ tail]
  refine ⟨lines,atLines,good.2.1,st,data,last,pre,post,eq,?_,?_⟩
  · intro claims stops e script pos
    rw [← e]
    exact logged_step H _ claims st data (fr claims) stops _ _ post (by rw [e]; exact eq) script pos
  · intro probe record
    obtain ⟨set,r,m⟩ := line_scan H _ _ _ scan probe record
    exact ⟨set,r,m,by rw [← Finset.card_map (f := lineIndex),m,count_seen good]; rfl⟩

#print axioms sampled
end
end V2.Refine
