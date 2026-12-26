"""Reuse the PIN-5 writer schedule with an invariant on the auxiliary region."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
out = Path(sys.argv[1])
header = """noncomputable section
namespace V2.ClientProof.Construction.Auxiliary
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {sel : U32}
"""

def take(name, start, stop='#print'):
    folder = 'clientproof2' if name.startswith('Write') else 'clientproof3'
    text = (root/folder/(name+'.lean')).read_text()
    i = text.index(start)
    return text[i:text.index(stop, i)]


def emit(module, prior, text):
    (out/(module+'.lean')).write_text('import '+prior+'\n'+header+
        (text if module.startswith('Region') else text.replace('Good ', 'Tracked sel '))+'\nend V2.ClientProof.Construction.Auxiliary\n')


emit('RouteBlocks', 'PathWriter',
     take('WriteSponge','private theorem core_cmp','theorem stopAt')+
     take('WriteSponge','theorem spongeState')+
     take('WriteHash','theorem finishHash','theorem nodeState')+
     take('WriteHash','theorem nodeWrite')+
     take('ClientDigests','theorem padding','def note')+
     take('ClientDigests','theorem writeNote')+
     take('ClientOutputs','theorem writeOutput','theorem finishPayment'))

walk = (take('ClientWalk','theorem compress','def branchAt') + """
theorem oriented (x y : Words) (b : U32) (h : b.val ≤ 1) :
    Aligned b x (orient x y b).1 (orient x y b).2 := by
  refine ⟨h,?_⟩
  unfold orient
  by_cases z : b = 0#u32
  · subst b; rfl
  have nz : b.val ≠ 0 := fun e => z (UScalar.val_eq_imp _ _ e)
  simp only [z,nz,ite_false]

theorem upperOne (j : U8) (i : Usize) : (upperBit j i).val ≤ 1 := by
  let z := U8.wrapping_shr j (UScalar.cast .U32 i) &&& 1#u8
  change (UScalar.cast .U32 z).val ≤ 1
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
  unfold z
  simp
  omega

""" + take('ClientWalk','theorem climbOne','def walk')+
    take('ClientWalk','theorem localWalk'))
walk = walk.replace('(hb : b.val < P24)', '(hb : b.val < P24) (bit : b.val ≤ 1) (pos : 0 < i.val)').replace(
    '(cleanOfCanonical _ both.2)', '(cleanOfCanonical _ both.2) (oriented x y b bit) sel (by rw [ite_eq_right (by omega)])').replace(
    'hx cy (lowBit _)','hx cy (lowBit _) (by unfold localBit; simp; omega)\n      (by rw [smallAdd (by change 1+i.val ≤ 64; omega)]; change 0 < 1+i.val; omega)').replace(
    'hx cy (upperSmall j i)', 'hx cy (upperSmall j i) (upperOne j i)\n      (by rw [smallAdd (by change 21+i.val ≤ 64; omega)]; change 0 < 21+i.val; omega)')
emit('RouteWalk','RouteBlocks',walk)

opening = take('ClientOpening','variable {x','abbrev Common')+take('ClientOpening','theorem finishOpen')
opening = opening.replace('Good v ∧ DigestCanonical (Path.leaf','Tracked (slot x) v ∧ DigestCanonical (Path.leaf').replace(
    '(cleanOfCanonical _ h.second)\n  obtain ⟨d,v', '''(cleanOfCanonical _ h.second)
    (by unfold Aligned chosen slot; cases x.selected_second <;> exact ⟨by decide,rfl⟩)
    (slot x) rfl
  obtain ⟨d,v''')
common = take('ClientCommon','private theorem copy2').replace(
    'Good u ∧ StateCanonical s', 'Tracked (slot x) u ∧ StateCanonical s')
emit('RouteCommon','RouteWalk',opening+common+'\n#print axioms common\n')


def prior(name, start, stop):
    s = (root/'clientproof4'/('Client'+name+'.lean')).read_text()
    return s[s.index(start):s.index(stop,s.index(start))]

preserve = """
open Value

def Safe (r : Nat) := 912 ≤ r ∧ r ≠ 1014 ∧ r ≠ 1015 ∧ r ≠ 1017

def Stable (a u : Grid) := ∀ c r, Safe r → read u c r = read a c r

theorem stableWritten {a u : Grid} {xs : Values} (f : Stable a u)
    (h : Written sel a xs 3) : Written sel u xs 3 := by
  refine ⟨⟨(f _ _ (by unfold Safe; omega)).trans h.1.1,
    fun j hj => moveRoute (h.1.2 j hj) (fun c r l b => f c r (by unfold Safe; omega))⟩,?_⟩
  intro i hi
  have p := h.2 i hi
  rw [ite_eq_left hi] at p ⊢
  intro x hx
  apply keepContents (p _ hx)
  intro c r hr
  exact f c r (by unfold base at hr; unfold Safe; split_ifs at hr <;> omega)

"""
diff = prior('Difference','theorem writeDifference','#print').replace(
    '30 u :=', '30 u ∧ Stable a u :=').replace(
    'layout x y z n v)', 'layout x y z n v ∧ Stable a v)').replace(
    '⟨g,h,by simp⟩', '⟨g,⟨h,by simp⟩,fun _ _ _ => rfl⟩').replace(
    'extend hv.2 st e⟩', '''extend hv.2.1 st e,fun c r hr =>
      (st.2 c r (.inr (by unfold Safe at hr; unfold row; split <;> omega))).trans (hv.2.2 c r hr)⟩''')
balance = prior('Balance','theorem writeHeader','theorem transport').replace(
    '(g : Good t)', '(g : Tracked sel t)').replace(
    'Good u ∧ layout x y z 30 u.state','Good u ∧ Written sel u.state (Array.make 3#usize [x,y,z]) 3 ∧ layout x y z 30 u.state').replace(
    'u,hu,gu⟩','u,hu,gu,written⟩').replace(
    'v,hv,gv,lay⟩','v,hv,gv,lay,stable⟩').replace(
    '⟩,lay⟩','''⟩,stableWritten ?_ written,lay⟩
  intro i j hj
  rw [stable i j hj]
  unfold Safe at hj
  rw [s4.2 _ _ (by omega),s3.2 _ _ (by omega),s2.2 _ _ (by omega),
    s1.2 _ _ (by omega),s0.2 _ _ (by omega)]''').replace(
    'exact ⟨_,rfl,⟨gv','refine ⟨_,rfl,⟨gv')
stamp = prior('Balance','theorem stamp','#print').replace(
    '(y z : U32) (h : layout x.value y z 30 w.state)', '').replace(
    'layout x.value y z 30 u.state','Stable w.state u.state').replace(
    'transport ?_ h','?_').replace('intro i j _ hj','intro i j hj\n  unfold Safe at hj')
emit('RegionFrame','AmountWriter',preserve+diff.replace('row','Value.row')+balance+stamp+'\n#print axioms writeHeader\n')

finish = take('ClientOutputs','theorem finishPayment','  obtain ⟨w,hw,gw⟩').replace(
    'Good t','Tracked (slot x) t').replace(
    'Good out ∧ Occupancy out x','''Written (slot x) out.state (Array.make 3#usize [x.value,y,z]) 3 ∧
      Value.layout x.value y z 30 out.state''')
finish += """
  obtain ⟨w,hw,gw,r,lay⟩ := writeHeader v _ _ _ _ gv amt
  obtain ⟨u,hu,gu,q⟩ := stamp w x gw bit
  obtain ⟨after,out,ho,⟨_,frame⟩,_⟩ := Framed.late (before := u) s hs u pair
    ⟨⟨gu.1,fun _ _ _ => rfl⟩,gu.2⟩ c
  obtain ⟨u',hu',_,h'⟩ := Value.stamp w x gw bit y z lay
  cases Result.ok_injective (hu.symm.trans hu')
  exact ⟨pair,v,w,u,after,out,hv,hw,hu,ho,
    stableWritten (fun i j h => (frame i j h.1).trans (q i j h)) r,
    Value.transport (fun i j h _ => frame i j (by omega)) h'⟩
"""
build = take('ClientBuild','open f5w24_prover.client_wallet','def witnessInput').replace(
    'Matrix.init','Auxiliary.init')
for y in ['r.value','p.amount']:
    build = build.replace('Good t ∧ Occupancy t x',
        f'''Written (slot x) t.state (Array.make 3#usize [x.value,{y},c.value]) 3 ∧
      Value.layout x.value {y} c.value 30 t.state''',1)
emit('RegionSchedule','RouteCommon\nimport RegionFrame',finish+build+
     '\n#print axioms transferSuccess\n#print axioms withdrawalSuccess\n')
