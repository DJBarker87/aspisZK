#!/usr/bin/env python3
"""Ensure AspisV2ClientPin8/FunsExternal.lean re-exports the four concrete definitions
from AspisV2Client/{TypesExternal,FunsExternal}.lean (`core.array.iter.IntoIter`,
`into_iter`, `next`, `core.option.Option.and_then`) so `AspisV2ClientPin8/Funs.lean`
uses the concrete List-backed array iterator instead of the opaque `_root_` axioms."""
from pathlib import Path
import sys

CONTENT = """module
public import Aeneas
public import AspisV2ClientPin8.Types
public import AspisV2Client.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
namespace AspisV2ClientPin8
abbrev core.array.iter.IntoIter := @AspisV2Client.core.array.iter.IntoIter
abbrev Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter := @AspisV2Client.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
abbrev core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next := @AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
abbrev core.option.Option.and_then := @AspisV2Client.core.option.Option.and_then
protected abbrev Array.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize
protected abbrev zeroize.Zeroize.Blanket.zeroize := @AspisV2Client.zeroize.Zeroize.Blanket.zeroize
protected abbrev zeroize.Zeroizing.new := @AspisV2Client.zeroize.Zeroizing.new
protected abbrev zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
protected abbrev zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
protected abbrev zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
protected noncomputable abbrev core.sync.atomic.compiler_fence := @AspisV2Client.core.sync.atomic.compiler_fence
protected noncomputable abbrev alloc.collections.btree.set.BTreeSet.insert := @AspisV2Client.alloc.collections.btree.set.BTreeSet.insert
end AspisV2ClientPin8
"""


def main() -> None:
    dst = Path(sys.argv[1])
    dst.write_text(CONTENT)
    print(f"Wrote {dst}")


if __name__ == "__main__":
    main()
