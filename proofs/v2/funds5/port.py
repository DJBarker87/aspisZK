"""Prepare the earlier Lean proofs for the PIN-3 Pool in a private source directory."""
from pathlib import Path
import sys
from scope_writes import scope_writes

root = Path(__file__).resolve().parent
out = Path(sys.argv[1])
for group in ('funds2', 'funds3', 'funds4', 'funds5'):
    (out / group).mkdir(parents=True, exist_ok=True)
    for src in (root.parent / group).glob('*.lean'):
        s = src.read_text()
        # PIN-3 takes the lane as input and derives the salt before computing the note.
        if src.stem in ('CheckpointProvenance24', 'Poseidon24Match'):
            a = s.index('theorem compute_deposit_append_w24_sound')
            b = s.index('/-!', a)
            t = s[a:b].replace('master_key lane owner_key amount asset_id salt =',
                'master_key lane laneId owner_key amount asset_id =').replace(
                '.Ok (laneId, nextIdx,', '.Ok (nextIdx,')
            t = t.replace('(laneId : U8)', '''(laneId : U8)
    (hDerive : pair_forest_w24.derive_deposit_salt_24_pool laneId lane.tree.next_leaf_index = .ok salt)
   ''')
            t = t.replace('unfold pair_forest_w24.compute_deposit_append_w24 at hOk',
                'unfold pair_forest_w24.compute_deposit_append_w24 at hOk\n  rw [hDerive, bind_ok] at hOk')
            start = t.index('  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rLane')
            end = t.index('      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨leaf', start)
            t = t[:start] + '''  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨bCanon, _, hOk⟩ := hOk
  cases bCanon with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
  | true =>
    simp only [↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨m, hIndex, hOk⟩ := hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨z, hZero, hOk⟩ := hOk
    cases z with
    | true =>
      simp only [↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
''' + t[end:]
            t = t.replace('(Prod.mk.inj hTup).2', 'hTup')
            t = t.replace('nextRoot = tree\'.root ∧', '''nextRoot = tree'.root ∧
      (∃ m, Array.index_usize cm 9#usize = .ok m ∧
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq m aspis_core.field.M31.ZERO = .ok false) ∧''')
            t = t.replace('hRootEq, hLeafAlg⟩', 'hRootEq, ⟨m, hIndex, hZero⟩, hLeafAlg⟩')
            s = s[:a] + t + s[b:]
            s = s.replace('private theorem digest_from_state_24_spec', 'theorem digest_from_state_24_spec')
        if src.stem == 'NativePoolHandlers24':
            s = scope_writes(s)
        (out / group / src.name).write_text(s)
