import DrawWindow
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2 AspisV2.aspis_r1_cost_probe
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types

theorem report_width {H d nodes xs r q ks result}
    (report : Report H d nodes xs r q ks result) : ∀ x ∈ ks, NoSlot x := by
  have size : ∀ x ∈ ks, x.length = 66 := by
    rcases report with ⟨h,_⟩ | ⟨_,_,h,_⟩ <;> exact traversal_width h
  exact fun x hx => no_long (by rw [size x hx]; decide)

theorem opening_window {H nodes folded xs ys r q z ks ts}
    (pair : Report H true nodes xs r q ks (.Ok ())) (single : Report H false folded ys z z ts (.Ok ()))
    (b : Slice U8) (len : 32440 ≤ b.val.length) (perm : Rows) :
    ∀ x ∈ merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm) ks ts,
      NoSlot x := by
  have free {x : Bytes} (h : leaf x) : NoSlot x := by
    apply no_long
    unfold leaf at h
    omega
  have good := opening_valid (bytes b.val) (by simpa [bytes] using len)
  intro x hx
  simp only [merkleCalls,List.mem_append,interleaved,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_ofFn] at hx
  rcases hx with ((⟨i,_,rfl|rfl⟩|m)|⟨i,rfl⟩)|m
  · exact free (good (perm i)).1
  · exact free (good (perm i)).2.1
  · exact report_width pair _ m
  · exact free (good (perm i)).2.2
  · exact report_width single _ m

def ProbeWindow (e : Fin orderF ≃ F) (H : Bytes → Block) (ks prior : List Bytes) :=
  ∀ (pos : Fin ks.reverse.length) (i : Test) (k : Fin (streamCount i)) (j : Fin (width i)) (d : Digest),
    probe e (history H ks) pos i k j = some d ↔ FirstDraw e H prior pos.val ⟨i,k,j⟩ d

theorem probe_window {H ks prior rest} (eq : ks = prior ++ rest)
    (long : ∀ x ∈ rest, NoSlot x) : ProbeWindow e H ks prior := by
  intro pos i k j d
  rw [probe_prefix]
  exact (congrArg (fun u => FirstDraw e H u pos.val ⟨i,k,j⟩ d) eq).to_iff.trans (draw_window long)

#print axioms report_width
#print axioms opening_window
#print axioms probe_window
end
end V2.Refine
