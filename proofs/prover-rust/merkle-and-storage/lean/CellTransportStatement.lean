import BankFrame
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

/-- The value consumed at one physical address by the bank body.  This helper
only names the existing branch expression; it supplies no external contract. -/
def physicalSource (pt : Parts) (k : Usize) (isLate : Bool) : Result U32 := do
  if isLate then
    let r ← k % 1024#usize
    let block ← r / 16#usize
    let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (Array U32 256#usize)) pt.blocks block
    let localRow ← r % 16#usize
    let c ← k / 1024#usize
    Array.index_usize a (Usize.wrapping_add (Usize.wrapping_mul localRow 16#usize) c)
  else
    let c ← k / 1024#usize
    let r ← k % 1024#usize
    copy_cell pt c r

/-- Open shared transport obligation. Families instantiate pt, the actual
successful bank-loop and column returns, c,r,k,isLate,x.  The two source
premises refer only to the selector/read consumed at this one address in this
execution, never to a contract over all external-call states. -/
def PhysicalCellTransport : Prop :=
  ∀ (_platform : I1.PlatformWord64) pt stable late bank (c r k : Usize) isLate x,
    c.val < 16 → r.val < 1024 → k.val = c.val * 1024 + r.val →
    merged_banks_loop { start := 0#usize, «end» := 16384#usize } pt
      (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) =
      ok (stable, late) →
    late_row k = ok isLate → physicalSource pt k isLate = ok x →
    columns (if isLate then late else stable) = ok bank →
    (bank[c.val]!).val[r.val]! = x
end I2
