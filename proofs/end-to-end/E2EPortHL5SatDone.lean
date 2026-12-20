import E2EPortHL5SatNine
/-! Match the nine paid singleton segments to the L5 slot order under indexed AccountInfo observations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable

namespace Batch

/-- The entry observations used by SlotOK. This does not assert a
successful dispatch, CPI record, creation log, or physical post-state. -/
def View (sys : solana_pubkey.Pubkey) (ac : Infos) (f : Fixture) (slot : Usize × Usize) : Prop :=
  ∃ a, Slice.index_usize ac slot.1 = .ok a ∧ a.key = f.key ∧ a.owner = sys ∧
    solana_account_info.AccountInfo.data_is_empty a = .ok true

def copies (fs : List Fixture) := fs.map (fun f => some f.fresh)

variable {b : Batch} {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)}

theorem Checks.extend_done (hc : b.Checks decode)
    {ac : Infos} {pay : Usize} {pa : solana_account_info.AccountInfo}
    (hp : Slice.index_usize ac pay = .ok pa) (hpay : pa.key = b.payer)
    {fs : List Fixture} {xs : List (Usize × Usize)}
    (hv : List.Forall₂ (View b.sys ac) fs xs)
    (hsub : ∀ f ∈ fs, f ∈ b.jobs)
    (hs : fs.map Fixture.space = xs.map (fun slot => UScalar.cast UScalarTy.U64 slot.2))
    {slots L cps} (h : Done b.sys ac b.pool pay slots L cps) :
    Done b.sys ac b.pool pay (xs.reverse ++ slots) (L ++ b.calls fs) (cps ++ copies fs) := by
  induction hv generalizing slots L cps with
  | nil => simpa only [calls, copies, List.map_nil, List.append_nil, List.reverse_nil, List.nil_append] using h
  | @cons f x fs xs hx _ ih =>
    obtain ⟨i, n⟩ := x
    obtain ⟨a, ha, hak, ho, he⟩ := hx
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hs
    let c := f.recOA (b.infos f) (b.seeds f)
    have hslot : SlotOK b.sys ac b.pool pay i n [c] (some f.fresh) := by
      refine .inr ⟨a, pa, rfl, ha, hp, ?_, ho, he⟩
      rw [hak, hpay]
      have hrec := hc.source (hsub f (List.mem_cons_self ..))
      have hsz : f.space = UScalar.cast UScalarTy.U64 n := hs.1
      rw [← hsz]
      exact .inl ⟨c, rfl, hrec⟩
    have next : Done b.sys ac b.pool pay ((i, n) :: slots) (L ++ [c]) (cps ++ [some f.fresh]) :=
      ⟨L, [c], cps, some f.fresh, rfl, rfl, h, hslot⟩
    have htail := ih (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) hs.2 next
    rw [List.reverse_cons, List.append_assoc]
    rw [List.append_assoc, List.append_assoc] at htail
    exact htail

end Batch

namespace Nine
open Batch

theorem done (n : Nine) {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)}
    (hc : n.batch.Checks decode) {ac : Infos} {pay : Usize} {pa : solana_account_info.AccountInfo}
    (hp : Slice.index_usize ac pay = .ok pa) (hpay : pa.key = n.payer)
    (hv : List.Forall₂ (View n.sys ac) n.jobs slots9.reverse) :
    Done n.sys ac n.pool pay slots9 (n.batch.calls n.jobs) (copies n.jobs) := by
  have hs : n.jobs.map Fixture.space = slots9.reverse.map (fun slot => UScalar.cast UScalarTy.U64 slot.2) := by
    have h₁ : UScalar.cast UScalarTy.U64 384#usize = 384#u64 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    have h₂ : UScalar.cast UScalarTy.U64 768#usize = 768#u64 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    refine n.shape.2.trans ?_
    simp only [slots9, List.reverse_cons, List.reverse_nil, List.map_append,
      List.map_cons, List.map_nil, h₁, h₂]
    rfl
  have h := hc.extend_done hp hpay hv (fun _ hm => hm) hs
    (show Done n.batch.sys ac n.batch.pool pay [] [] [] from ⟨rfl, rfl⟩)
  rw [List.reverse_reverse, List.append_nil, List.nil_append, List.nil_append] at h
  exact h

#print axioms done
end Nine
end AspisE2E.PortH.L5.Sat
