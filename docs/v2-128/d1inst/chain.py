"""Bounded block certificates for a separate AS2D ledger with two spends."""
from capture import external, constants, P

def rounds(z,m):
    full,partial,_,_=constants()
    z=external([(v+(m[i] if i<len(m) else 0))%P for i,v in enumerate(z)])
    yield z[:]
    for j in range(0,8,2):
        if j==4:
            for i,k in enumerate(partial):
                z[0]=pow(z[0]+k,5,P)
                total=sum(z)
                z=[(total+(-2 if u==0 else 2**(u-1))*v)%P for u,v in enumerate(z)]
                if i%2: yield z[:]
        for c in full[j:j+2]:
            z=external([pow(a+k,5,P) for a,k in zip(z,c)])
        yield z[:]

def emit(rows):
    intro = '''
noncomputable section
namespace V2Model.D1Inst.Chain
open V2.Sound V2.Redirect2 V2.ZK.P15
open V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
'''
    end='\nend V2Model.D1Inst.Chain\n'
    sk=rows[12][:10]
    recipient=rows[444][:10]
    data={'sk':sk,'recipient':recipient}
    def block(name,start,msg):
        nonlocal s
        state=data[start] if isinstance(start,str) else [0]*14+list(start)+[0]*8
        init=start if isinstance(start,str) else f'(tag {start[0]} {start[1]})'
        steps=list(rounds(state,msg))
        assert len(steps)==16
        data[name]=steps[-1]
        s+=f'def {name} : List ℕ := {steps[-1]}\n'
        s+=f'theorem {name}Cert : poseidonBlockNat {init} {msg} = {name} :=\n'
        s+=f'  @poseidonBlockNat_steps2 {init} {msg}\n    '
        s+='\n    '.join(map(str,steps[:-1]))+f'\n    {name}\n    '+' '.join(['(Eq.refl _)']*16)+'\n'
    def note(name,pk,value,salt):
        nonlocal s
        a=data[pk][:10]+data[salt][:4]
        b=data[salt][4:10]+[value,77]
        block(name+'Mid',(0x41530003,22),a)
        block(name,name+'Mid',b)
        assert data[name][9]
        s+=f'''theorem {name}Eq : modelPoseidon24Ops.noteCommitment (dig {pk}) (({value} : ℕ) : M)
    77 (dig {salt}) = dig {name} :=
  note _ _ {value} (by decide) (by decide) {name}MidCert {name}Cert
#print axioms {name}Eq
'''
    def spend(name,salt,roles):
        nonlocal s
        block(name+'Mid',(0x41530002,20),sk+data[salt][:4])
        block(name,name+'Mid',data[salt][4:10])
        s+=f'''theorem {name}State : StateMatches (nullifierFinalState (dig sk) (dig {salt})) {name} :=
  serial _ _ (by decide) (by decide) {name}MidCert {name}Cert
theorem {name}Eq : modelPoseidon24Ops.nullifierHash (dig sk) (dig {salt}) = dig {name} :=
  low {name}State
#print axioms {name}Eq
'''
        for i,label in enumerate(roles):
            block(label+'Out',name,[0x41530007+i])
            out=data[label+'Out']
            data[label]=out[10:14]+out[:6]
            s+=f'''def {label} : List ℕ := {data[label]}
theorem {label}Eq : FG.d1 {str(bool(i)).lower()} (dig sk) (dig {salt}) = dig {label} := by
  have eq := salt {str(bool(i)).lower()} {name}State (by decide) {label}OutCert
  exact eq.trans (funext (by decide : ∀ i, packed {label}Out i = dig {label} i))
#print axioms {label}Eq
'''
    s='import d1inst.Cells\n'+intro+f'def sk : List ℕ := {sk}\ndef recipient : List ℕ := {recipient}\n'
    block('pk',(0x41530001,10),sk)
    block('dep',(0x41530006,2),[3,0])
    assert data['pk']==rows[11][:24] and data['dep'][0]!=rows[28][10]
    s+='''theorem pkEq : owner (dig sk) = dig pk :=
  low (step (ownerMsg (dig sk)) (initial _ _) (by decide) pkCert)
theorem depEq : v2FaerieSaltSpec.depositSalt 3 0 = dig dep :=
  low (step (depositMsg 3 0) (initial _ _) (by decide) depCert)
#print axioms pkEq
#print axioms depEq
'''
    note('inputCM','pk',1000,'dep')
    yield 'Deposit',s+end
    s='import d1inst.Deposit\n'+intro
    spend('nfA','dep',['changeA','delivery'])
    note('changeCM','pk',363,'changeA')
    note('receivedCM','recipient',600,'delivery')
    yield 'Transfer',s+end
    s='import d1inst.Transfer\n'+intro
    spend('nfB','changeA',['changeB'])
    note('finalCM','pk',26,'changeB')
    assert data['nfA'][0]!=data['nfB'][0]
    yield 'Withdrawal',s+end
