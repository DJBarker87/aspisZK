"""Specialise the two slice-copy proofs to the three client preimages."""
from pathlib import Path
import re

base = Path(__file__).resolve().parent.parent
source = (base / 'funds3/Poseidon24Match.lean').read_text().splitlines(True)
raw = (base / 'xclient/raw/AspisV2Client/Funs.lean').read_text()
def part(a, b):
    return ''.join(source[a-1:b])

print("""import Sponge
namespace V2.ClientProof
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Client aspis_statement.poseidon24
open V2.Funds.BoundedCollision
open Perm (StateCanonical state24OfArray digest24OfArray DigestCanonical digestOfState24)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
""")
print(part(378, 397))
print("""def firstTen (st : State) : Result Words := do""")
print(raw.split('def aspis_statement.poseidon24.hash_fields_24\n')[1].split(' domain input\n', 1)[1].split('\n\n')[0])
print(part(1620, 1652).replace('private theorem digest_from_state_24_spec', 'theorem firstTen_spec')
      .replace('pair_forest_w24.digest_from_state_24','firstTen'))

print("""def packed (s : Perm.State24) : Digest24 :=
  fun i => s ⟨if i.val < 4 then i.val+10 else i.val-4, by split <;> omega⟩
theorem extract (st : State) :
    ∃ d : Words, extract_packed_salt_24 st = .ok d ∧
      digest24OfArray d = packed (state24OfArray st) ∧
      (StateCanonical st → DigestCanonical d) := by
  unfold extract_packed_salt_24""")
lanes = [10, 11, 12, 13, 0, 1, 2, 3, 4, 5]
for k in lanes:
    print(f"  rw [array_index_usize_ok st {k}#usize (by decide), bind_ok]")
print("""  refine ⟨_, rfl, ?_, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · intro h i
    fin_cases i""")
for k in lanes:
    print(f"    · exact h ⟨{k}, by decide⟩")

for n in [20, 22, 24]:
    print(f"""theorem pack{n} (l r : Words) :
    ∃ t : Array U32 {n}#usize, t.val = l.val ++ r.val ++ List.replicate {n-20} aspis_core.field.M31.ZERO ∧""")
    if n == 20:
        print("""      derive_nullifier_state_24 l r =
        hash_fields_state_24 aspis_statement.spend.DOMAIN_NULLIFIER t.to_slice := by""")
    if n == 22:
        print("""      ∀ v a, note_commitment_24 l v a r = (do
        let u ← Array.update t 20#usize v
        let w ← Array.update u 21#usize a
        hash_fields_24 aspis_statement.spend.DOMAIN_NOTE w.to_slice) := by""")
    if n == 24:
        print("""      ∀ occ, pair_leaf_compress_24 l r occ = (do
        let u ← Array.update t 22#usize (if occ then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO)
        let w ← Array.update u 23#usize PAIR_LEAF_COMPRESSION_TWEAK
        let z ← aspis_statement.poseidon24.permute24 w
        firstTen z) := by""")
    body = part(1675,1775).replace('replicate 4 ', f'replicate {n-20} ')
    body = re.sub(r'\b14\b',str(n-10),body)
    print(re.sub(r'\b24\b',str(n),body))
    print('  unfold st1 at hIdx2')
    print('  refine ⟨st2,hst2Val,?_⟩')
    if n == 22:
        print('  intro v a')
    if n == 24:
        print('  intro occ\n  cases occ')
    fn = {20:'derive_nullifier_state_24',22:'note_commitment_24',24:'pair_leaf_compress_24'}[n]
    extra = ',ite_true,Bool.false_eq_true,ite_false,firstTen' if n == 24 else ''
    print(f'  all_goals simp only [{fn},hIdx1,hIdx2,lift,hS2,hS5,uncurry,bind_ok{extra}]')
    print('  all_goals rfl')
print("""#print axioms extract
#print axioms pack20
#print axioms pack22
#print axioms pack24
end V2.ClientProof""")
