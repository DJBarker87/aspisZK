import RowScript
import LastRecord
import Stages

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

variable {H : Bytes → Block} {α β : Type}

theorem pass_value {r : StageResult α} {k : StageBranch α → Plan (StageResult β)} {ks v}
    (ev : Returns H ((monadLift (core.result.Result.Insts.CoreOpsTry.branch r) : Plan _) >>= k)
      (.Ok v) ks)
    (err : ∀ e, k (.Break (.Err e)) = monadLift
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        β (core.convert.FromSame verifier.Error) (core.result.Result.Err e : StageResult Never))) :
    ∃ x, r = .Ok x ∧ Returns H (k (.Continue x)) (.Ok v) ks := by
  cases r with
  | Ok a => exact ⟨a,rfl,(returns_ok _ k _ _).mp ev⟩
  | Err e =>
    have no : Returns H (k (.Break (.Err e))) (.Ok v) ks := (returns_ok _ k _ _).mp ev
    rw [err] at no
    have bad := no.1
    simp [erase_local,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at bad

def semanticTail (b : Slice U8) (pos : Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
    b {start := pos}

def StateRows (H : Bytes → Block) (b : Slice U8) (s : SolanaDigest)
    (alpha : Samples10) (vals : alloc.vec.Vec Quintic) (last : Block) (ks : List Bytes) :=
  ∃ init pos sum wide tail data,
    let rows := Observed.read_rows b s (H init) (Array.repeat 17#usize Quintic.ZERO)
      (Array.repeat 10#usize Quintic.ZERO)
    ks = init :: callsOf rows H ∧
    rows.erase = Result.ok (.Ok (pos,last,sum),wide,alpha) ∧
    semanticTail b pos = Result.ok tail ∧
    f5w24_format.parse_record_f5 27#u8 tail = Result.ok (.Ok data) ∧
    f5w24_verify.decode_f_slice data (Usize.wrapping_mul 4#usize f5w24_format.COLS) =
      Result.ok (.Ok vals)

theorem returns_hash (h : SHA H) {s : SolanaDigest} {p : Parts} {f : Block → Plan α}
    {a ks} (run : Returns H (askDigest s p >>= f) a ks) :
    ∃ post, ks = keyBytes p :: post ∧ Returns H (f (H (keyBytes p))) a post := by
  obtain ⟨v,post,ev,rest,eq⟩ := (returns_bind h).mp run
  rw [erase_ask,digest_call h,Result.ok.injEq] at ev
  subst v
  have keys : callsOf (askDigest s p) H = [keyBytes p] :=
    identify_calls _ _ _ (.ok (H (keyBytes p))) 0 (fun _ _ => rfl)
  exact ⟨post,by rw [eq,keys]; rfl,rest⟩

#print axioms pass_value
#print axioms returns_hash
end
end V2.Refine
