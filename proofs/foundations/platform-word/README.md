# Platform word width (`PlatformWord`)

This folder holds `PlatformWord.lean`, which packages `System.Platform.numBits_eq` (`System.Platform.numBits = 32 ∨ System.Platform.numBits = 64`) and the arithmetic bounds that hold uniformly on both 32-bit (`wasm32`) and 64-bit (`x86_64`) targets without assuming a 64-bit word size.

- **Status**: closed pending audit.
- **Role**: imported by the 92 repaired published modules and by the incoming real-prover chain so one Lean proof covers both 32-bit browser and 64-bit host targets.
