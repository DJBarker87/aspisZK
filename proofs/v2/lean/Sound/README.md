# V2 acceptance and extraction

I proved the acceptance implication in [Core.lean](Core.lean) and the recovery of the trace in [Extraction.lean](Extraction.lean). [Registered.lean](Registered.lean) applies both results to the oracle words and lists constructed from the prover's transcript. The [soundness note](../../LEAN-SOUND.md#hypotheses-of-the-acceptance-theorem) specifies the remaining mathematical hypotheses.

With the dependencies compiled in the [order given in the note](../../LEAN-SOUND.md#reproduction-and-measurements), check a single target from the repository root using the built Mathlib project in AspisFormal.

```sh
dir="$PWD/docs/v2-128/lean"
cd AspisFormal
export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
/usr/bin/time -l lake env lean -j2 -M6144 --root="$dir" "$dir/Sound/Registered.lean"
```
