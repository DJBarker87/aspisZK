import MergeSuccess
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run

open AspisV2.aspis_r1_cost_probe.f5w24_verify

theorem merged_openings (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 64472 ≤ b.val.length) (p : PreparedF5W24) (r : Block)
    (lines : Fin 21 → Line₁) (queries : ∀ j, (at21 p.queries j).val = (line (lines j)).val)
    (run : merged_merkle_f5 sha b p r s = Result.ok (.Ok ())) :
    ∃ perm : Rows, ∃ slots folded xs ys ks ts,
      Report H true slots xs (rootAt p 0) (rootAt p 1) ks (.Ok ()) ∧
      Report H false folded ys r r ts (.Ok ()) ∧
      ∀ pre post : Trace,
      let u := fun j => (line (lines (perm j))).val
      let v := fun j => (lines (perm j)).1.val
      let a := leafA true b ∘ perm
      let c := leafB b ∘ perm
      let f := leafA false b ∘ perm
      let t := post ++ recorded H (merkleCalls a c f ks ts) ++ pre
      ∃ l m n, Merge t u a (value (rootAt p 0)) l ∧ Merge t u c (value (rootAt p 1)) m ∧
        Merge t v f (value r) n ∧ area (bytes b.val) 32440 347 (siblings u l) ∧
        area (bytes b.val) 43544 347 (siblings u m) ∧ area (bytes b.val) 54648 307 (siblings v n) := by
  obtain ⟨x,y,perm,ex,ey,eq,full,fold⟩ :=
    both_buffers H h s b (by omega) (rootAt p 0) (rootAt p 1) r p.queries
  obtain ⟨ok,ok'⟩ := merge_success s b p r x y ex ey run
  let i := lines ∘ perm
  obtain ⟨slots,xs,ks,pair,ox,bx,p0,p1,a,c⟩ :=
    bound_pair H h s b len _ _ x perm (fun j => (line (i j)).val)
      (fun j => (eq j).1.trans (queries _)) (fun j => (line (i j)).isLt) (full ok)
  obtain ⟨folded,ys,ts,single,oy,by',p2,f⟩ :=
    bound_single H h s b len r y perm (fun j => (i j).1.val)
      (fun j => by rw [(eq j).2,queries,folded_index]; rfl)
      (fun j => by have lt := (i j).1.isLt; change (i j).1.val < 524288 at lt; omega) (fold ok')
  refine ⟨perm,slots,folded,xs,ys,ks,ts,pair,single,fun pre post => ?_⟩
  exact three_trees pair single ox bx oy by' (bytes b.val) (by simpa [bytes] using len)
    perm i p0 p1 p2 pre post a c f

#print axioms merged_openings
end
end V2.Refine
