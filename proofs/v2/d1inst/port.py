"""Specialise the MODEL4 boundary lemmas to D1 and to each payment kind."""
from pathlib import Path
import re
OLD = Path(__file__).resolve().parents[1]/'model4'

def port(name,tr,reads):
    s=(OLD/(name+'.lean')).read_text()
    if name=='Checks':
        s=s.replace('import Priv3.Cells\n','').replace('i.val ≠ 135 ∧ i.val ≠ 136 ∧ ','')
        s=s.replace('p,q,width','width').replace('  simp [Pin3.offset,p,q]\n','')
        if tr:
            s=s.replace('fun _ => ⟨by decide,by decide,?_⟩','fun h => absurd h (by decide)')
    if name=='Shape':
        # The padding threshold still comes from chunk, while the initial
        # state uses fixedD1 and Option B3 pair-leaf blocks 4 and 33.
        # For a squeeze, the first absorb word is a tag.
        s=s.replace('def width','local instance (b : ℕ) : Decidable (fixedD1 stmt b) := by unfold fixedD1; infer_instance\n\ndef width')
        s=s.replace('else if fixed stmt b ∨','else if fixedD1 stmt b ∨').replace('initial stmt','initialD1 stmt').replace('unfold initial','unfold initialD1')
        old_init_check = 'if node b then (¬ (10 ≤ i ∧ i < 20)) → value (16*b) i = (if i = 23 then 0x41531005 else 0)'
        new_init_check = '''if node b then
      if b = 4 then (¬ (10 ≤ i ∧ i < 20) ∧ i ≠ 22) → value (16*b) i = (if i = 23 then 0x41531006 else 0)
      else if b = 33 then
        if i = 22 then value (16*b) i = (if stmt.transfer = true then 1 else 0)
        else if 10 ≤ i ∧ i < 20 then (stmt.transfer = false → value (16*b) i = 0)
        else value (16*b) i = (if i = 23 then 0x41531006 else 0)
      else (¬ (10 ≤ i ∧ i < 20)) → value (16*b) i = (if i = 23 then 0x41531005 else 0)'''
        assert old_init_check in s
        s=s.replace(old_init_check, new_init_check)
        old_init_proof = '''  · rename_i hn
    rw [ite_eq_left hn] at e
    split
    · rfl
    · rw [e (by assumption)]
      split <;> rw [map_natCast] <;> norm_num'''
        new_init_proof = '''  · rename_i hn
    rw [ite_eq_left hn] at e
    by_cases hb4 : r / 16 = 4
    · simp only [hb4, ↓reduceIte] at e ⊢
      split
      · rfl
      · split
        · rfl
        · rw [e ⟨by assumption, by assumption⟩]
          split <;> rw [map_natCast] <;> norm_num
    · by_cases hb33 : r / 16 = 33
      · simp only [hb33, show (33 : ℕ) ≠ 4 by decide, ↓reduceIte] at e ⊢
        by_cases hmid : 10 ≤ i ∧ i < 20
        · simp only [hmid, show i ≠ 22 by omega, show i ≠ 23 by omega, ↓reduceIte, and_self] at e ⊢
          cases ht : stmt.transfer with
          | true => rfl
          | false => simp [ht, e ht]
        · by_cases h22 : i = 22
          · simp only [h22, ↓reduceIte] at e ⊢
            rw [e]; split_ifs <;> simp
          · simp only [hmid, h22, ↓reduceIte] at e ⊢
            rw [e]; split <;> rw [map_natCast] <;> norm_num
      · simp only [hb4, hb33, ↓reduceIte] at e ⊢
        split
        · rfl
        · rw [e (by assumption)]
          split <;> rw [map_natCast] <;> norm_num'''
        assert old_init_proof in s
        s=s.replace(old_init_proof, new_init_proof)
        s=s.replace('value (16*b+12) j.val = 0','(value (16*b+12) j.val : M) = domainWord stmt b j.val')
        s=s.replace(': cell A r i = 0 := by',': cell A r i - algebraMap M F (domainWord stmt (r/16) i) = 0 := by')
        s=s.replace('hi,e,Nat.cast_zero,map_zero','hi,e,sub_self')
    if name=='Tail':
        s=s.replace('unfold Payment.payment','unfold Payment.paymentD1')
        s=s.replace('theorem occupancyOf (r i : ℕ) (hr : r = 1017 ∨ r = 1018) :\n    occupancy stmt r (cell A r) i = 0 := by',
                    'theorem occupancyOf (r i : ℕ) (hr : r = 1017) :\n    occupancyB3 (cell A r) i = 0 := by')
        i=s.index('  have hv')
        j=s.index('theorem paid')
        s=s[:i]+'''  subst r
  have zero (c : ℕ) (hc : c < 2) : cell A 1017 c = 0 := by
    have hv : ∀ j : Fin 2, value 1017 j.val = 0 := by decide
    rw [tailCell h (by decide) (by decide) (by omega),hv ⟨c,hc⟩,Nat.cast_zero,map_zero]
  unfold occupancyB3
  rw [zero 0 (by decide),zero 1 (by decide)]
  split_ifs <;> simp

'''+s[j:]
        s=s.replace('  unfold Pin3.payment\n  split\n  · subst r; exact sentinelOf h i\n',
                    '  change Payment.paymentD1 stmt r (cell A r) (cell A (r+1)) (cell A (r ^^^ 12)) i = 0\n')
    if tr and name=='Amounts':
        s=re.sub(r'\b(700|263|300)\b',lambda m:str(int(m[0])+(-100 if m[0]=='700' else 100)),s)
    if tr and name=='Digests':
        s=s.replace('ite_eq_right (by simp [stmt,pay] : ¬ (r/16 = 28 ∧ stmt.transfer = true)),',
        '''show (if r/16 = 28 ∧ stmt.transfer = true then cell A r k.val -
          algebraMap M F (stmt.recipient k) else 0) = 0 by
            simp only [and_iff_left (show stmt.transfer = true from rfl)]
            exact eq 28 (by decide) stmt.recipient (by decide),''')
        s=s.replace('stmt.transfer = false from rfl, Bool.false_eq_true, false_and, or_false, true_and',
                    'stmt.transfer = true from rfl, Bool.true_eq_false, false_and, true_and')
        s=s.replace('  all_goals subst r;', '''  all_goals try contradiction
  all_goals first | subst r | (rename_i pos; rcases pos with rfl|rfl)
  all_goals''')
    if name=='Normal':
        s=s.replace('import Priv3.Example','import Priv3.Priv.P15.FreeDisjoint')
    if name=='Client':
        s=s.replace('import model4.Source','import d1sound.Adaptive')
        s=s.replace('def draws', '''open ZK3.Campaign.Deferred
def productLaw (R : Finset Exchange.Bytes) (n : ℕ) : PMF (Randomness R n) :=
  (ZK3.uniformOfFintype (ZK3.Campaign.Deferred.Table R)).bind fun u =>
    (ZK3.uniformOfFintype (Fin n → Digest)).bind fun x => PMF.pure (u,x)

def draws''')
        if tr: s=s.replace('fun _ => 187','fun _ => 170')
    if name=='Offer':
        s=s[:s.index('def schedule')]+s[s.index('attribute [local irreducible]'):]
        s=s.replace('by change (1769567162 : M) ≠ 0; decide',f'by change ({1241990902 if tr else 163711363} : M) ≠ 0; decide')
        if tr: s=s.replace('fun h => absurd h (by decide)','fun _ => by change (1907197723 : M) ≠ 0; decide')
        s=s.replace('#print axioms fixedLink\n#print axioms noConstantLink\n','')
    return s.replace('1287',str(reads))
