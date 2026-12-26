import d1route.Chain

noncomputable section
namespace V2Model.D1Inst.Chain
open V2.Redirect2 V2.Campaign FG D1Route
open Redirect3 (Note Game targets view)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {V : Type} {n r k : ℕ} (g : Game d1 (Fin 2) V 1 n r k)

/-- Under Option B3 (V2-PIN-5), `GoodKey` collapses to `True` with zero sentinel premises. -/
theorem goodMenu (value : Keys 1 → Fin 2 → Fin (2^30)) :
    GoodKey g value keys := trivial

/-- An authenticated snapshot after the withdrawal. The two entries in
this construction are prior spends. Neither is an accepted offer index. -/
def snapshot : Redirect3.Pin.Pool g where
  deposits _ _ := [deposit]
  positions _ _ := positions
  slots _ _ := [.inl transfer,.inl withdrawal]
  prior _ _ e he := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Sum.inl.injEq] at he
    rcases he with rfl|rfl
    · exact validA
    · exact validB
  accepted _ _ _ h := by simp at h
  markers _ _ := ledgerAndRegistry.2.2.1

theorem snapshotLedger (W : Wallet g) (z : Redirect3.Sample 1 n r) :
    ledger g W (snapshot g) z = history := rfl

/-- The client prepends each request. Settlement order remains chronological. -/
theorem recorded : Registered keys history ([1,0].map request ++ [remaining]) := by
  have perm : [1,0].map request ++ [remaining] = [returned,original,remaining] := rfl
  rw [perm]
  have same (b : Note 1) : b ∈ [returned,original,remaining] ↔ b ∈ registry := by
    simp only [registry,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  refine ⟨fun b hb => present b ((same b).mp hb),?_⟩
  intro c hc j own
  obtain ⟨b,hb,h⟩ := complete c hc j own
  exact ⟨b,(same b).mpr hb,h⟩

theorem snapshotRegistered (W : Wallet g) (sw : Live.Tape n r)
    (ordered : (view g (recovery g W) (keys,sw)).2 = [1,0])
    (spent : g.spend keys = request)
    (inventory : g.inventory keys (view g (recovery g W) (keys,sw)) = [remaining]) :
    Registered keys (ledger g W (snapshot g) (keys,sw))
      (targets g keys (view g (recovery g W) (keys,sw))) := by
  rw [snapshotLedger,targets,ordered,spent,inventory]
  exact recorded

#print axioms goodMenu
#print axioms snapshot
#print axioms snapshotLedger
#print axioms recorded
#print axioms snapshotRegistered
end V2Model.D1Inst.Chain
