import I3CopyLinkTable
import I3PatternTableStep
import RegistryForestSchedule10
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- Pure per-kind parameters of the two emitted tuple constructors of a scheduled link:
producer / consumer `(start, count, tweak)` of `tuple_cells`, and the weight code
`(kind, level)` of the terminal's `link_weight`.  Transcribed from the emitted legacy loop
`build_pool_v1_pair_copy_registry_v1_loop.body` and from `forest_copy_link` (path kinds). -/
structure Params25 where
  ps : Usize
  pc : Usize
  pt : Bool
  cs : Usize
  cc : Usize
  ct : Bool
  wk : Nat
  wl : Nat

def params25 (r : PoolV1PairCopyRowLinkV1) : Params25 :=
  match r.kind with
  | .SpongeCarry f _ => ⟨0#usize,16#usize,false,0#usize,16#usize,false,if f.val = 27 ∨ f.val = 28 then 1 else 0,0⟩
  | .OwnerOutput => ⟨0#usize,8#usize,false,0#usize,8#usize,false,0,0⟩
  | .NullifierKey => ⟨0#usize,8#usize,false,0#usize,8#usize,false,0,0⟩
  | .InputSaltHead => ⟨2#usize,6#usize,false,0#usize,6#usize,false,0,0⟩
  | .InputSaltTail => ⟨0#usize,2#usize,false,6#usize,2#usize,false,0,0⟩
  | .PrivatePathCurrent _ => ⟨0#usize,8#usize,false,1#usize,8#usize,false,0,0⟩
  | .PrivatePathLeft _ => ⟨0#usize,8#usize,false,0#usize,8#usize,false,0,0⟩
  | .PrivatePathRight _ => ⟨8#usize,8#usize,false,8#usize,8#usize,true,0,0⟩
  | .ValueSource v => ⟨0#usize,1#usize,false,10#usize,1#usize,false,if v.val = 1 then 1 else 0,0⟩
  | .ConservationInput => ⟨10#usize,1#usize,false,0#usize,1#usize,false,0,0⟩
  | .ConservationRecipient => ⟨10#usize,1#usize,false,1#usize,1#usize,false,0,0⟩
  | .ConservationChange => ⟨10#usize,1#usize,false,1#usize,1#usize,false,0,0⟩
  | .ConservationPartial => ⟨2#usize,1#usize,false,0#usize,1#usize,false,0,0⟩
  | .InputSecondCommitment => ⟨8#usize,8#usize,true,2#usize,8#usize,false,0,0⟩
  | .InputSelectedSide => ⟨0#usize,1#usize,false,10#usize,1#usize,false,0,0⟩
  | .OutputSecondCommitment => ⟨0#usize,8#usize,false,2#usize,8#usize,false,1,0⟩
  | .OutputPairFirst => ⟨0#usize,8#usize,false,0#usize,8#usize,false,1,0⟩
  | .OutputPairFirstWithdrawal => ⟨0#usize,8#usize,false,0#usize,8#usize,false,2,0⟩
  | .OutputPairSecond => ⟨2#usize,8#usize,false,8#usize,8#usize,true,0,0⟩
  | .AppendCurrentLeft l => ⟨0#usize,8#usize,false,0#usize,8#usize,false,3,l.val⟩
  | .AppendCurrentRight l => ⟨0#usize,8#usize,false,8#usize,8#usize,true,4,l.val⟩

/-- The `(start, count, tweak)` shape of each of the 14 `COPY_PATTERNS` entries. -/
def patParams25 : Nat → Nat × Nat × Bool
  | 0 => (0,16,false)
  | 1 => (0,8,false)
  | 2 => (2,6,false)
  | 3 => (0,6,false)
  | 4 => (0,2,false)
  | 5 => (6,2,false)
  | 6 => (0,1,false)
  | 7 => (10,1,false)
  | 8 => (1,1,false)
  | 9 => (2,1,false)
  | 10 => (8,8,true)
  | 11 => (2,8,false)
  | 12 => (1,8,false)
  | 13 => (8,8,false)
  | _ => (99,99,false)

/-- A `COPY_PATTERNS` entry describes the limbs of `tuple_cells row start count tweak`:
lane `i` is a used cell `(column start+i, offset)` when `i < count`, and padding otherwise. -/
def PatternIs25 (pat : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (s c : Nat) (t : Bool) : Bool :=
  (List.range 16).all fun i =>
    decide (pat.kinds[i]!.val = (if i < c then 1 else 0)) &&
    decide (pat.columns[i]!.val = (if i < c then s + i else 0)) &&
    decide (pat.offsets[i]!.val = (if i < c then (if t = true ∧ i = 7 then 1051521018 else 0) else 0))

theorem patterns_ok25 : (List.range 14).all (fun p =>
    PatternIs25 copyPatterns[p]! (patParams25 p).1 (patParams25 p).2.1 (patParams25 p).2.2) = true := by
  decide +kernel

def entryOk25 (e : CopyLink) (s : PoolV1PairCopyRowLinkV1) (k : Nat) : Bool :=
  let q := params25 s
  decide (e.tag.val = 1124073472 + k) && decide (e.weight_kind.val = q.wk) &&
  decide (e.weight_level.val = q.wl) &&
  decide (e.producer.row = s.producer_row) && decide (e.consumer.row = s.consumer_row) &&
  decide (e.producer.pattern.val < 14) && decide (e.consumer.pattern.val < 14) &&
  decide (patParams25 e.producer.pattern.val = (q.ps.val,q.pc.val,q.pt)) &&
  decide (patParams25 e.consumer.pattern.val = (q.cs.val,q.cc.val,q.ct))

def dfltRow25 : PoolV1PairCopyRowLinkV1 := ⟨.OwnerOutput,0#u16,0#u16⟩

/-- The 136 emitted terminal link constants against the transcribed per-kind parameters and the
explicit forest schedule `forestModelRows10`: tag, weight code, rows, and the pattern of each endpoint. -/
theorem copy_links_table25 : (List.range 136).all (fun k =>
    entryOk25 (copyLinks.val.getD k default) (I2.forestModelRows10.getD k dfltRow25) k) = true := by
  decide +kernel

#print axioms patterns_ok25
#print axioms copy_links_table25
end I3
