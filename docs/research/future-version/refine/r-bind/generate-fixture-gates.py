import pathlib,json,sys,difflib
out=pathlib.Path('docs/research/future-version/lean/refine/bind')
rows=json.load(open('docs/research/future-version/refine/r-bind/extracted-fixtures.json'))
s=['import PIN2_PublicWireTeeth\nimport R1PublicSourceRawMap\n\nset_option autoImplicit false\nnamespace AspisR1.BindRecordedGates\nopen SemanticPublicWire\n']
# Every concrete field/digest is checked in a small named cell. No parser/frontier kernel reduction.
def emit(t):s.append(t+'\n')
def lit(v):return '['+', '.join(map(str,v))+']'
def vec(v):return '!['+', '.join(map(str,v))+']'
for row in rows:
 k=row['kind'];emit('namespace '+k)
 for n in ['anchor','nullifier','change','recipient','next_root']:
  if row.get(n) is None:continue
  v=row[n];b=[x for a in v for x in a.to_bytes(4,'little')]
  emit(f'def {n} : Digest := {vec(v)}\ndef {n}Bytes : List Byte := {lit(b)}\ntheorem {n}_bytes : PublicFieldBlockCodec.encodeDigest {n} = {n}Bytes := by rfl')
 for n in ['snapshot_frontier','next_frontier']:
  for i,v in enumerate(row[n]):
   b=[x for a in v for x in a.to_bytes(4,'little')]
   emit(f'def {n}{i} : Digest := {vec(v)}\ndef {n}{i}Bytes : List Byte := {lit(b)}\ntheorem {n}{i}_bytes : PublicFieldBlockCodec.encodeDigest {n}{i} = {n}{i}Bytes := by rfl')
  emit(f'def {n} : Frontier := '+vec([n+str(i) for i in range(20)]))
  emit(f'def {n}Bytes : List Byte := '+' ++ '.join(n+str(i)+'Bytes' for i in range(20)))
  emit(f'theorem {n}_bytes : PublicFieldBlockCodec.encodeFrontier {n} = {n}Bytes := by\n  have hs : List.ofFn {n} = ['+', '.join(n+str(i) for i in range(20))+'] := by rfl\n  change (List.ofFn '+n+').flatMap PublicFieldBlockCodec.encodeDigest = _\n  rw [hs]\n  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, '+', '.join(n+str(i)+'_bytes' for i in range(20))+f', {n}Bytes, List.append_assoc]')
 for n in ['asset','amount']:
  if row.get(n) is None:continue
  v=row[n];emit(f'def {n} : M31 := {v}\ndef {n}Bytes : List Byte := {lit(list(v.to_bytes(4,"little")))}\ntheorem {n}_bytes : ExactLeafFieldCodec.encodeM31 {n} = {n}Bytes := by rfl')
 emit(f'def pairIndex : PublicIndexCodec.Index := {row["next_pair_index"]}\ndef indexBytes : List Byte := {lit(list(row["next_pair_index"].to_bytes(8,"little")))}\ntheorem index_bytes : PublicIndexListCodec.encode pairIndex = indexBytes := by rfl')
 for n in ['pool','deployment_domain','destination']:
  if row[n] is not None:emit(f'def {n} : Bytes32 := ⟨{lit(row[n])}, by decide⟩')
 dest='none' if row['destination'] is None else 'some destination'
 emit('def common : Common :=\n  { anchor := anchor, nullifier := nullifier, assetId := asset, change := change,\n    nextPairIndex := pairIndex, snapshotFrontier := snapshot_frontier,\n    nextRoot := next_root, nextFrontier := next_frontier, pool := pool,\n    deploymentDomain := deployment_domain, destination := '+dest+' }')
 wire='.transfer common recipient' if k=='transfer' else '.withdrawal common amount'
 emit(f'def expectedWire : Wire := {wire}\ndef expectedPublic : R0P.Public M31 := toPublic expectedWire')
 # Independent extracted literal byte chunks concatenated at documented offsets.
 prefix=['[0]','anchorBytes','nullifierBytes','assetBytes','[1]','recipientBytes','changeBytes','[0]'] if k=='transfer' else ['[1]','anchorBytes','nullifierBytes','assetBytes','[0]','changeBytes','[1]','amountBytes']
 prefix+=['indexBytes','snapshot_frontierBytes','next_rootBytes','next_frontierBytes','pool.val','deployment_domain.val']
 emit('def recordedPrefix : List Byte := '+' ++ '.join(prefix))
 emit('def recordedPublicBytes : List Byte := recordedPrefix ++ '+('[0]' if k=='transfer' else '(1 :: destination.val)'))
 eqs=[n+'_bytes' for n in ['anchor','nullifier','change','recipient','asset','amount','snapshot_frontier','next_root','next_frontier','index'] if (n not in ['recipient','amount'] or row.get(n) is not None)]
 emit('theorem encoded_recorded : encode expectedWire = recordedPublicBytes := by\n  simp only [expectedWire, encode, header, afterBytes, bindingBytes, common,\n    encodeBytes32, encodeDestination, '+', '.join(eqs)+']\n  simp only [recordedPublicBytes, recordedPrefix, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]')
 emit('theorem canonical : PublicOptionShape.canonical expectedPublic := by\n  simp [expectedPublic, expectedWire, toPublic, common, PublicOptionShape.canonical,\n    PublicOptionShape.bindingLengths'+(', amount' if k=='withdrawal' else '')+', pool, deployment_domain'+(', destination' if k=='withdrawal' else '')+']'+(f'\n  change ({row["amount"]} : ZMod 2147483647) ≠ 0\n  decide' if k=='withdrawal' else ''))
 emit('theorem accepted : parsePublic recordedPublicBytes = some expectedPublic := by\n  rw [← encoded_recorded]\n  exact SemanticPublicWireRoundTrip.parsePublic_encode expectedWire canonical')
 emit('theorem binding : expectedPublic.pool = pool.val ∧\n    expectedPublic.deploymentDomain = deployment_domain.val ∧\n    expectedPublic.destination = '+('none' if k=='transfer' else 'some destination.val')+' := ⟨rfl, rfl, rfl⟩')
 emit('#print axioms accepted\n#print axioms binding\nend '+k)
emit('end AspisR1.BindRecordedGates')
target=out/'BindRecordedGates.lean';generated='\n'.join(s)
if '--write' in sys.argv: target.write_text(generated)
else:
 if generated != target.read_text():
  sys.exit(''.join(difflib.unified_diff(target.read_text().splitlines(True),generated.splitlines(True))))
 print('Gate generator --check: exact source identity; symbolic frontier assembly retained')
