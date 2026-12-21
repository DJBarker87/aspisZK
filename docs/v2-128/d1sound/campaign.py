"""Instantiate the adaptive game with the PIN-4 wallet and verifier."""
import re

def batch(s):
    return re.sub(r'\b(runBatch|runCost)\b',r'V2.Campaign.Pin3.\1',s)

def live(body,get):
    s=body['Priv3.Disclosure']
    body['Priv3.Disclosure']='import d1sound.Opening\n'+batch(s).replace('opened (s :=', 'openedD1 (s :=')
    s=body['Priv3.Reductions']
    d1_red = '''
/-- Pair of domain-separated `FG.Tag` salt preimages for `FG.profile FG.d1` (`V2-PIN-5`). -/
structure D1SaltPair where
  t₁ : V2Model.FG.Tag
  t₂ : V2Model.FG.Tag

def D1SaltPair.valid (p : D1SaltPair) : Prop :=
  p.t₁ ≠ p.t₂ ∧ p.t₁.valid ∧ p.t₂.valid ∧ p.t₁.eval V2Model.FG.d1 = p.t₂.eval V2Model.FG.d1

def D1SaltCR {α : Type} (meter : WorkMeter α D1SaltPair) : Prop :=
  ∀ (law : PMF α) (red : α → Option D1SaltPair) (t : ℕ),
    withinWork meter law red t →
    mass law (fun a => ∃ pr, red a = some pr ∧ pr.valid) ≤ (saltCRBound t : ℝ)

def d1SaltReduction {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (ledgerOfTape : Keys h → Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim) : Keys h × Tape n Q → Option D1SaltPair
  | (x, sw) =>
    let b := build (publish d x)
    let v := seen b.family b.client sw
    let L := ledgerOfTape x sw
    match dupClaim v with
    | some (n₁, _, n₂, _) =>
      match V2Model.FG.lookup L n₁.origin, V2Model.FG.lookup L n₂.origin with
      | some t₁, some t₂ => some ⟨t₁, t₂⟩
      | _, _ => none
    | none => none

theorem d1DupHit_gives_reduction {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (ledgerOfTape : Keys h → Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim) (x : Keys h) (sw : Tape n Q)
    (hL : LedgerValid (V2Model.FG.profile V2Model.FG.d1) (ledgerOfTape x sw))
    (hhit : dupNoteHit modelPoseidon24Ops (ledgerOfTape x sw)
      (dupClaim (seen (build (publish d x)).family (build (publish d x)).client sw))) :
    (∃ pr, nfReduction d build dupClaim (x, sw) = some pr ∧ pr.valid) ∨
    (∃ pr, d1SaltReduction d build ledgerOfTape dupClaim (x, sw) = some pr ∧ pr.valid) := by
  let b := build (publish d x)
  let v := seen b.family b.client sw
  let L := ledgerOfTape x sw
  obtain ⟨n₁, sk₁, n₂, sk₂, hcl, hn₁, hn₂, horig, _, _, hnf⟩ := hhit
  by_cases hinp : joinInput sk₁ n₁.salt = joinInput sk₂ n₂.salt
  · right
    have hsaltEq : n₁.salt = n₂.salt := (joinInput_injective hinp).2
    obtain ⟨t₁, hlu₁, hat₁, hv₁, hev₁⟩ := V2Model.FG.source hL hn₁
    obtain ⟨t₂, hlu₂, hat₂, hv₂, hev₂⟩ := V2Model.FG.source hL hn₂
    refine ⟨⟨t₁, t₂⟩, ?_, ?_, hv₁, hv₂, by rw [hev₁, hev₂, hsaltEq]⟩
    · unfold d1SaltReduction; dsimp only; rw [hcl]; simp only [hlu₁, hlu₂]
    · intro heq; exact horig (V2Model.FG.unique hL hat₁ hat₂ heq)
  · left
    unfold nfReduction
    dsimp only
    set f : Fin k → Option NullifierPair := fun i' =>
      match algorithm build (publish d x) sw i' with
      | some y' =>
        (List.finRange m).findSome? fun j' =>
          if y' ≠ input d x j' ∧ nf y' = nf (input d x j') then some ⟨y', input d x j'⟩ else none
      | none => none
    cases hfr : (List.finRange k).findSome? f with
    | some pr =>
      refine ⟨pr, rfl, ?_⟩
      obtain ⟨i', _, hfi'⟩ := findSome?_sound hfr
      simp only [f] at hfi'
      cases hai' : algorithm build (publish d x) sw i' with
      | none => rw [hai'] at hfi'; cases hfi'
      | some y' =>
        rw [hai'] at hfi'
        obtain ⟨j', _, hgj'⟩ := findSome?_sound hfi'
        split_ifs at hgj' with hcond
        · cases hgj'; exact hcond
    | none =>
      have hnf' : nf (joinInput sk₁ n₁.salt) = nf (joinInput sk₂ n₂.salt) := hnf
      refine ⟨NullifierPair.mk (joinInput sk₁ n₁.salt) (joinInput sk₂ n₂.salt), ?_, hinp, hnf'⟩
      change (match dupClaim v with
        | some (a, b1, c, d1) =>
          let x₁ := joinInput b1 a.salt
          let x₂ := joinInput d1 c.salt
          if x₁ ≠ x₂ ∧ nf x₁ = nf x₂ then some (NullifierPair.mk x₁ x₂) else none
        | none => none) = _
      rw [hcl]
      simp [hinp, hnf']
'''
    body['Priv3.Reductions'] = batch('import fgred.Ledger\n' + s[:s.index('end V2Model.Live')] + d1_red + '\n#print axioms d1DupHit_gives_reduction\nend V2Model.Live\n')
    l = body['Priv3.Ledger']
    l = (l.replace('import model.Bridge.Entry', 'import model.Bridge.Entry\nimport fgred.Ledger')
          .replace('Pin3AirRelation', 'D1AirRelation')
          .replace('Pin3TraceExtra', 'D1TraceExtra')
          .replace('Payment.relation', 'Payment.baseD1')
          .replace('relation_normStmt', 'Payment.normBase')
          .replace('pin3Profile modelPoseidon24Ops v2FaerieSaltSpec', 'V2Model.FG.profile V2Model.FG.d1')
          .replace('poolDepositsValid : ∀ x v, PoolDepositsValid v2FaerieSaltSpec (poolDeposits x v)',
                   'poolDepositsValid : ∀ x v, (∀ i (hi : i < (poolDeposits x v).length), ProfileDepositValid (V2Model.FG.profile V2Model.FG.d1) ((poolDeposits x v)[i]\'hi)) ∧ (∀ i j (hi : i < (poolDeposits x v).length) (hj : j < (poolDeposits x v).length), i ≠ j → ((poolDeposits x v)[i]\'hi).lane ≠ ((poolDeposits x v)[j]\'hj).lane ∨ ((poolDeposits x v)[i]\'hi).pairIdx ≠ ((poolDeposits x v)[j]\'hj).pairIdx)')
          .replace('priorSpendsValid : ∀ x v, PriorSpendsValid v2FaerieSaltSpec (priorSpends x v)',
                   'priorSpendsValid : ∀ x v, (∀ i (hi : i < (priorSpends x v).length), ProfileSpendRelation (V2Model.FG.profile V2Model.FG.d1) ((priorSpends x v)[i]\'hi).pub ((priorSpends x v)[i]\'hi).wit) ∧ (∀ i j (hi : i < (priorSpends x v).length) (hj : j < (priorSpends x v).length), i ≠ j → ((priorSpends x v)[i]\'hi).pub.nullifier ≠ ((priorSpends x v)[j]\'hj).pub.nullifier)')
          .replace('(S.poolDepositsValid x v).valid', '(S.poolDepositsValid x v).1')
          .replace('(S.poolDepositsValid x v).distinctPos',
                   'fun i j hi hj hne h => (S.poolDepositsValid x v).2 i j hi hj hne |>.elim (fun h1 => h1 (congrArg Prod.fst h)) (fun h2 => h2 (congrArg Prod.snd h))')
          .replace('(S.priorSpendsValid x v).valid', '(S.priorSpendsValid x v).1')
          .replace('(S.priorSpendsValid x v).distinctNf', '(S.priorSpendsValid x v).2'))
    body['Priv3.Ledger'] = batch(l)
    p = body['Priv3.Premises']
    d1_prem = '''
structure WorkAccountingD1 {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (ledgerOfTape : Keys h → Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim)
    (ownerMeter : Meter h m k (Tape n Q))
    (nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Tape n Q) D1SaltPair)
    (U : ℕ) : Prop where
  ownerAccounted : accounted schedule build ownerMeter U
  nfAccounted : ∀ keyLaw : PMF (Keys h),
    withinWork nfMeter (simTapeJoint keyLaw n Q)
      (nfReduction schedule build dupClaim) (work n Q k U)
  saltAccounted : ∀ keyLaw : PMF (Keys h),
    withinWork saltMeter (simTapeJoint keyLaw n Q)
      (d1SaltReduction schedule build ledgerOfTape dupClaim) (work n Q k U)

structure CryptoAssumptionsD1 {h m k n Q : ℕ}
    (ownerMeter : Meter h m k (Tape n Q))
    (nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × Tape n Q) D1SaltPair) : Prop where
  ownerNfPre : OwnerNfPre ownerMeter
  nullifierCR : GeneralNullifierCR nfMeter
  d1SaltCR : D1SaltCR saltMeter
'''
    body['Priv3.Premises'] = batch(p[:p.index('end V2Model.Live')] + d1_prem + 'end V2Model.Live\n')
    c = body['Priv3.Core']
    c = (c.replace('opened valid.1', 'openedD1 valid.1')
          .replace('Pin3AirRelation', 'D1AirRelation')
          .replace('pin3Profile modelPoseidon24Ops v2FaerieSaltSpec', 'V2Model.FG.profile V2Model.FG.d1')
          .replace('NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape S x sw) ∧\n', '')
          .replace('NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape S p.1 sw) ∧\n', '')
          .replace('    have hnoemp := pin3_no_empty_commitment modelPoseidon24Ops v2FaerieSaltSpec _ hL\n', '')
          .replace('⟨sw, hsup, rfl, hok, hL, hnoemp, hno⟩', '⟨sw, hsup, rfl, hok, hL, hno⟩')
          .replace('SaltCollisionPair', 'D1SaltPair')
          .replace('saltReduction', 'd1SaltReduction')
          .replace('WorkAccounting schedule', 'WorkAccountingD1 schedule')
          .replace('(C : CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter)',
                   '(C : CryptoAssumptionsD1 ownerMeter nfMeter saltMeter)')
          .replace('C.faerieSaltCR', 'C.d1SaltCR')
          .replace('exact dupHit_gives_reduction v2FaerieSaltSpec schedule build (derivedLedgerOfTape S) S.dupClaim x sw hL hhit',
                   'exact d1DupHit_gives_reduction schedule build (derivedLedgerOfTape S) S.dupClaim x sw hL hhit')
          .replace('pr.valid v2FaerieSaltSpec', 'pr.valid'))
    c = c[:c.index('end V2Model.Live')] + '#print axioms simulate_of_close\n#print axioms general_diverted_hit\n#print axioms secure_of_close\nend V2Model.Live\n'
    body['Priv3.Core'] = batch(c)
    # Keep the definitions and lemmas used by REDIRECT3. Exclude the
    # schedule-specific wallet and the old offset-theorem applications.
    for m,stop in [('Accounting','def verifierReads'),('Birthday','private def remaining'),
                   ('SoundWork','variable {I V : Type}'),('ReductionWork','/-- An execution relation')]:
        key='model4.'+m
        s=get(key).replace('import priv3.Secure','import Priv3.Core')
        body[key]=s[:s.index(stop)].rstrip()+'\nend V2Model.Work\n'
    body['fgred.Reduction']=get('fgred.Reduction').replace('import model4.Work','import model4.ReductionWork')

def instantiate(s):
    s=re.sub(r'\boffset\b','d1',s)
    return batch(s).replace('Pin3TraceExtra','D1TraceExtra').replace('Pin3AirRelation','D1AirRelation')

def adaptive(body,get):
    live(body,get)
    s=instantiate(get('redirect3.Pin'))
    body['redirect3.Pin']=s.replace('opened valid','openedD1 valid').replace('exact opened (','exact openedD1 (')
    body['redirect3.Ledger']=('import model.Bridge.Entry\n'+instantiate(get('redirect3.Ledger'))).replace(
        '(p.positions z.1 v).valid',
        '(fun i hi => let h := (p.positions z.1 v).valid i hi; ⟨h.1, h.2.1, h.2.2.1⟩)')
    # Option B3 (V2-PIN-5) removes NoEmptyCommitment / d1_no_empty; empty-leaf
    # and unoccupied-second resistance use witnessed-child PairLeafCR and
    # PairLeafZeroPreimage (docs/v2-128/fgred/Ledger.lean).
    s=instantiate(get('redirect3.Secure'))
    s=s.replace('      NoEmptyCommitment modelPoseidon24Ops (ledger g W p (x,sw)) ∧\n', '')
    s=s.replace('pin3_no_empty_commitment _ _ _ good,', '')
    body['d1sound.Ledger']=s[:s.index('\nnamespace V2Model\n')]
    body['redirect3.D1']=get('redirect3.D1').replace('secureD1Adaptive','secureD1Conditional')
    # Compare every requested payment, including conflicting instructions
    # that refer to a single origin. Retain the separate conflict charge.
    s=get('model4.Redirect3').replace('import redirect3.Secure','import d1sound.Adaptive')
    s=s[:s.index('theorem d1Payments')]+s[s.index('#print axioms alternatives'):]
    body['model4.Redirect3']=instantiate(s.replace('#print axioms d1Payments\n','')).replace(
        'pin3Payments','d1Payments').replace('secureAdaptive','secureD1Adaptive').replace(
        'Offset.Model','D1.Model').replace('Q u 4','Q u 6').replace('3*h','6*h').replace(
        '(Q+u) 4','(Q+u) 6').replace('b ideal).2.2.2','b ideal).2.2.2.2')
    t=body['Priv3.Priv.P14.Owner']
    proof=t[t.index('theorem owner_campaignBound_enclosure'):t.index('theorem owner_campaignBound_bits')]
    proof=proof.replace('(2 ^ 96) (2 ^ 20) (2 ^ 20)','(2 ^ 96) 0 0').replace(
        'owner_campaignBound_enclosure','zeroAllowancesD1')
    body['d1sound.Enclosure']='''import Priv3.Priv.P14.Owner
noncomputable section
namespace V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open Sound Sound.RO Hybrid Hybrid.Lazy Honest
open scoped Classical V2.Sound.Concrete
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
'''+proof+'''#print axioms zeroAllowancesD1
end V2.ZK3.Campaign.Seeded.Online.Wire.Joint
'''
