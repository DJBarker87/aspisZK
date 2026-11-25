import SourceRange
import SourceRowWord
import SourceRowPacking
import SourceTau

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis

theorem row_step (word64 : PlatformWord64) (j out k : Usize)
    (hk : k.val < 5) (hout : out.val = rowPrefix j.val k.val) :
    ∃ next out', next.val = k.val+1 ∧
      transport.Variant.row_loop.body j { start := k, «end» := 5#usize } out =
        ok (.cont ({ start := next, «end» := 5#usize },out')) ∧
      out'.val = rowPrefix j.val next.val := by
  obtain ⟨next,hn,he⟩ := range_next_small word64 k 5#usize (by scalar_tac) (by scalar_tac)
  let t := transport.TAU.val[k.val]!
  have hi := index_bang transport.TAU k (by simpa [Array.length_eq] using hk)
  have ht : t.val = PVSim.Guard.tau ⟨k.val,hk⟩ := tau_table word64 ⟨k.val,hk⟩
  have htb : t.val < 5 := by have h := tau_bound ⟨k.val,hk⟩; omega
  have htget : (transport.TAU.val[k.val]?.getD default) = t := by
    simp only [t,List.getElem!_eq_getElem?_getD]
  refine ⟨next,_,hn,by
    simp [transport.Variant.row_loop.body,he,hi]
    simp only [lift,bind_ok]
    rfl,?_⟩
  rw [word_or_val,hout,htget,row_piece_value word64 j k t hk htb,hn,rowPrefix]
  simp only [rowDigit,Nat.mod_eq_of_lt hk,ht]

/-- A generic step/invariant/loop instance for the actual five-digit source loop. -/
theorem row_loop (word64 : PlatformWord64) (j out start : Usize)
    (hs : start.val ≤ 5) (hv : out.val = rowPrefix j.val start.val) :
    ∃ r, transport.Variant.row_loop { start := start, «end» := 5#usize } j out = ok r ∧
      r.val = rowPerm j.val := by
  let I : core.ops.range.Range Usize × Usize → Prop := fun s =>
    s.1.«end» = 5#usize ∧ s.1.start.val ≤ 5 ∧ s.2.val = rowPrefix j.val s.1.start.val
  let P : Usize → Prop := fun r => r.val = rowPerm j.val
  have step : ∀ s, I s → ∃ cf, transport.Variant.row_loop.body j s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => I t ∧ 5-t.1.start.val < 5-s.1.start.val
      | .done r => P r := by
    rintro ⟨⟨k,stop⟩,a⟩ ⟨hend,hk,ha⟩
    dsimp only at hend hk ha
    subst stop
    by_cases hlt : k.val < 5
    · obtain ⟨next,out',hn,he,hout⟩ := row_step word64 j a k hlt ha
      refine ⟨.cont ({ start := next, «end» := 5#usize },out'),he,?_,?_⟩
      · exact ⟨rfl,by dsimp only; omega,hout⟩
      · dsimp only
        omega
    · have hge : ¬ k < 5#usize := by scalar_tac
      have hd := range_next_done k 5#usize hge
      refine ⟨.done a,?_,?_⟩
      · rw [transport.Variant.row_loop.body,hd,bind_ok]
        rfl
      · have hke : k.val = 5 := by omega
        simpa only [P,hke,rowPrefix_final] using ha
  apply loop_total
    (fun s : core.ops.range.Range Usize × Usize => transport.Variant.row_loop.body j s.1 s.2)
    I (fun s => 5-s.1.start.val) P (by
      intro s hs
      obtain ⟨cf,hc,hp⟩ := step s hs
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hp
      | done a => exact hp) ({ start := start, «end» := 5#usize },out)
  exact ⟨rfl,hs,hv⟩

theorem source_row (word64 : PlatformWord64) (j : Usize) :
    ∃ r, transport.Variant.row transport.Variant.S2 j = ok r ∧ r.val = rowPerm j.val := by
  have h0 : (0#usize).val = 0 := by scalar_tac
  obtain ⟨r,he,hv⟩ := row_loop word64 j 0#usize 0#usize (by scalar_tac) (by
    rw [h0]
    rfl)
  refine ⟨r,?_,hv⟩
  simpa [transport.Variant.row,transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
    transport.Variant.read_discriminant] using he

theorem source_row_inverse (word64 : PlatformWord64) (j : Usize) (hj : j.val < 1024) :
    ∃ r, transport.Variant.row transport.Variant.S2 j = ok r ∧
      r.val < 1024 ∧ PVSim.Guard.inverseRow r.val = j.val := by
  obtain ⟨r,he,hv⟩ := source_row word64 j
  exact ⟨r,he,by rw [hv]; exact rowPerm_bound _,by rw [hv]; exact inverse_rowPerm _ hj⟩

#print axioms row_step
#print axioms row_loop
#print axioms source_row
#print axioms source_row_inverse
#print axioms transport.Variant.row
end PVSim.SourceGuard
