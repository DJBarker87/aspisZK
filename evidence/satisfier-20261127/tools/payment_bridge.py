#!/usr/bin/env python3
"""Emit the small symbolic payment bridge after the Rust export is retained.

The only decidable list facts are lengths of at most 32 elements. No field
operation, whole witness, terminal, recurrence, or large numeral is evaluated.
"""
import pathlib,re
E=pathlib.Path(__file__).resolve().parents[1]
s=(E/'lean/SatPaymentData.lean').read_text()
chunks=re.findall(r'def publicChunk(\d+) : List Nat := \[([^\]]*)\]',s)
assert len(chunks)==48
total=sum(len(cs.split(",")) if cs else 0 for _,cs in chunks)
proof=['import SatPaymentData','import SatWallet','import SatAllocation','import CausalGuard','',
 'noncomputable section','namespace PTOP.Satisfier.Payment','open PTOP.EarlyRows PTOP.TypedSpecPivot',
 'open AspisV8R19.DuplexFrames','set_option autoImplicit false','set_option maxHeartbeats 400000','']
for i,cs in chunks:
 n=len(cs.split(',')) if cs else 0
 assert 0<n<=32
 proof.append(f'theorem publicChunk{i}_length : publicChunk{i}.length = {n} := by decide')
proof += ['', 'theorem publicNats_length : publicNats.length = 1516 := by',
 '  simp only [publicNats, List.length_append, '+', '.join('publicChunk'+i+'_length' for i,_ in chunks)+']',
 '', '/-- Head evaluation reads the first cell only, never the witness columns. -/',
 'theorem publicNats_head : publicNats.head? = some 0 := by rfl',
 '', 'attribute [local irreducible] publicNats columns',
 '', 'def publicBytes : Bytes := publicNats.map (fun n : Nat => (⟨n % 256, Nat.mod_lt _ (by decide)⟩ : AspisV8R19.DuplexFrames.Byte))',
 '', 'attribute [local irreducible] publicBytes',
 '', 'theorem publicBytes_length : publicBytes.length = 1516 := by',
 '  unfold publicBytes',
 '  rw [List.length_map, publicNats_length]',
 '', 'theorem publicBytes_head : publicBytes.head? = some 0 := by',
 '  unfold publicBytes',
 '  rw [List.head?_map, publicNats_head]',
 '  rfl',
 '', 'def publicInput : AspisRR.Public :=',
 '  ⟨publicBytes, by',
 '    rw [publicBytes_length]',
 '    change 75 + 1516 ≤ 131072',
 '    omega, 2⟩',
 '', '/-- Specific public input of r0_fixture::prepare(false), in current format. -/',
 'theorem public_input_specific : publicInput.pubBytes = publicBytes ∧',
 '    publicInput.tag = 2 ∧ publicInput.pubBytes.length = 1516 :=',
 '  ⟨rfl, rfl, publicBytes_length⟩',
 '', 'theorem guard : PVSim.Causal.sourcePublicCheck publicInput = true := by',
 ]
proof += [
 '  unfold PVSim.Causal.sourcePublicCheck',
 '  apply decide_eq_true',
 '  constructor',
 '  · change publicBytes.length % 4 = 0',
 '    rw [publicBytes_length]',
 '  · left',
 '    change (publicBytes.head?.getD 0).val = 0',
 '    rw [publicBytes_head]',
 '    rfl',
 '', '/-- Physical index in the exported compilation, with MSB first. -/',
 'def rowIndex (r : Fin 10 → Bool) : Nat :=',
 '  ∑ i : Fin 10, if r i then 2^(9-i.val) else 0',
 '', '/-- Base-valued witness lifted from the actual 16 compiled columns. -/',
 'def pre : Columns PTOP.Satisfier.F 10 := fun l r =>',
 '  if l.val < 16 then ((columns.getD l.val []).getD (rowIndex r) 0 : PTOP.Satisfier.F) else 0',
 '', '/-- Nat-cast base membership is structural in a symbolic natural. -/',
 'theorem base_nat (n : Nat) : (n : PTOP.Satisfier.F) ∈ PTOP.Satisfier.base := by',
 '  induction n with',
 '  | zero => exact (PTOP.Satisfier.base).zero_mem',
 '  | succ n ih =>',
 '    rw [Nat.cast_succ]',
 '    exact (PTOP.Satisfier.base).add_mem ih (PTOP.Satisfier.base).one_mem',
 '', 'theorem hpre : pre ∈ typedColumns PTOP.Satisfier.base := by',
 '  intro l _ r',
 '  unfold pre',
 '  split',
 '  · exact base_nat _',
 '  · exact (PTOP.Satisfier.base).zero_mem',
 '', '#print axioms guard','#print axioms hpre','#print axioms public_input_specific',
 'end PTOP.Satisfier.Payment','end','']
(E/'lean/SatPayment.lean').write_text('\n'.join(proof).replace('1516',str(total)))
