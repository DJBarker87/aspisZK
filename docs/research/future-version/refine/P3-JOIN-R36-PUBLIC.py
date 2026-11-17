"""Generate corrected-public encoding certificates, bounded at 32-byte fields."""
from pathlib import Path
import re,json,sys
out=Path('docs/research/future-version/lean/refine');rec=Path('docs/research/future-version/refine');check='--check' in sys.argv
old=(rec/'P3-JOIN-R35-GENERATE.py').read_text();exec(old[old.index('def local_read('):old.index('def gen_read(')])
def lit(x):return 'octets ['+','.join(map(str,x))+']' if len(x)<=128 else '('+' ++ '.join(lit(x[a:a+128]) for a in range(0,len(x),128))+')'
text=(out/'AspisPinnedPublic.lean').read_text().split('def root')[0]
pub=bytes(int(x) for ns in re.findall(r'octets \[([0-9,]*)\]',text) for x in ns.split(','))
assert len(pub)==1520
head='''set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
'''
s='import AspisPinnedByteCertificates\nimport R1SemanticPublicWireRoundTrip\n'+head
fields={};defs=[]
def dig(name,a):
 global s
 ns=[int.from_bytes(pub[z:z+4],'little') for z in range(a,a+32,4)]
 assert all(x<2147483647 for x in ns),(name,ns)
 fields[name]=(a,32);defs.append(name)
 s+=f'def {name} : SemanticPublicWire.Digest := !['+','.join(map(str,ns))+']\n'
 s+=f'theorem {name}_bytes : PublicFieldBlockCodec.encodeDigest {name} = {lit(pub[a:a+32])} := by rfl\n'
for name,a in [('pubAnchor',1),('pubNullifier',33),('pubRecipient',70),('pubChange',102),('pubNextRoot',783)]:dig(name,a)
for stem,a in [('pubSnapshot',143),('pubFrontier',815)]:
 for i in range(20):dig(stem+f'{i:02}',a+32*i)
 s+=f'def {stem} : SemanticPublicWire.Frontier := !['+','.join(stem+f'{i:02}' for i in range(20))+']\n'
 s+=f'theorem {stem}_bytes : PublicFieldBlockCodec.encodeFrontier {stem} = '+ ' ++ '.join(lit(pub[a+32*i:a+32*(i+1)]) for i in range(20))+' := by\n'
 s+=f'  simp only [PublicFieldBlockCodec.encodeFrontier,FixedWidthDecoder.encode,{stem},List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_succ]\n'
 s+='  rw ['+', '.join(stem+f'{i:02}_bytes' for i in range(20))+']\n  simp only [List.append_nil,List.append_assoc]\n'
assert pub[0]==0 and pub[69]==1 and pub[134]==0
index=int.from_bytes(pub[135:143],'little');asset=int.from_bytes(pub[65:69],'little')
assert pub[-1]==0
s+=f'''def pubCommon : SemanticPublicWire.Common where
  anchor := pubAnchor
  nullifier := pubNullifier
  assetId := {asset}
  change := pubChange
  nextPairIndex := ⟨{index}, by omega⟩
  snapshotFrontier := pubSnapshot
  nextRoot := pubNextRoot
  nextFrontier := pubFrontier
  pool := ⟨{lit(pub[1455:1487])},by rfl⟩
  deploymentDomain := ⟨{lit(pub[1487:1519])},by rfl⟩
  destination := none

def pinnedPublicWire : SemanticPublicWire.Wire := .transfer pubCommon pubRecipient
def pinnedDecodedPublic := SemanticPublicWire.toPublic pinnedPublicWire

theorem pinned_public_shape : PublicOptionShape.canonical pinnedDecodedPublic := by
  simp only [pinnedDecodedPublic,pinnedPublicWire,SemanticPublicWire.toPublic,pubCommon,
    PublicOptionShape.canonical,PublicOptionShape.bindingLengths,Option.isSome_some,
    Option.map_none,octets_length,List.length_cons,List.length_nil,true_and,and_self]
  intro d hd
  contradiction
'''
# Symbolic encoder is reduced by its named field certificates. Byte comparison
# uses the accepted 64-byte named-atom algorithm, never whole-public reduction.
left=lit(pub[:1])+ ' ++ '+ ' ++ '.join(lit(pub[a:a+n]) for a,n in [(1,32),(33,32),(65,4),(69,1),(70,32),(102,32),(134,1),(135,8),*[(143+32*i,32) for i in range(20)],(783,32),*[(815+32*i,32) for i in range(20)],(1455,32),(1487,32),(1519,1)])
s+=named_bytes('publicEncoding',left,'publicBytes',('',24,pub))
s+=f'''theorem publicAsset_bytes : ExactLeafFieldCodec.encodeM31 ({asset} : SemanticPublicWire.M31) = {lit(pub[65:69])} := by rfl
theorem publicIndex_bytes : PublicIndexListCodec.encode pubCommon.nextPairIndex = {lit(pub[135:143])} := by rfl
'''
s+='''theorem pinned_public_encoding : SemanticPublicWire.encode pinnedPublicWire = publicBytes := by
  have hi := publicIndex_bytes
  change PublicIndexListCodec.encode ⟨1, _⟩ = _ at hi
  unfold pinnedPublicWire
  rw [SemanticPublicWire.encode,SemanticPublicWire.header,SemanticPublicWire.afterBytes,
    SemanticPublicWire.bindingBytes]
  simp only [pinnedPublicWire,pubCommon,SemanticPublicWire.encodeBytes32,
    SemanticPublicWire.encodeDestination]
  rw ['''+', '.join(n+'_bytes' for n in ['pubAnchor','pubNullifier','pubRecipient','pubChange','pubSnapshot','pubNextRoot','pubFrontier'])+''']
  with_unfolding_all simpa only [publicEncoding,List.append_assoc] using publicEncoding_eq

theorem pinned_public_parse : SemanticPublicWire.parsePublic publicBytes = some pinnedDecodedPublic := by
  rw [← pinned_public_encoding]
  exact SemanticPublicWireRoundTrip.parsePublic_encode pinnedPublicWire pinned_public_shape
#print axioms pinned_public_shape
#print axioms pinned_public_encoding
#print axioms pinned_public_parse
end AspisRefine.Pinned
'''
atoms=re.findall(r'def (publicEncodingAtom[0-9]+) :',s)
s=s.replace('with_unfolding_all simpa only [publicEncoding,List.append_assoc] using publicEncoding_eq', 'rw [publicAsset_bytes,hi,← publicEncoding_eq]\n  simp only [publicEncoding,'+','.join(atoms)+',List.append_assoc]\n  repeat first | rfl | apply congrArg₂ List.append')
p=out/'AspisPinnedPublicParse.lean'
if check:assert p.read_text()==s
else:p.write_text(s)
print('Validated' if check else 'Generated','bounded public parser certificates')
