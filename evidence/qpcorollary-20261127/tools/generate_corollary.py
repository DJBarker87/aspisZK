#!/usr/bin/env python3
"""Specialize the unchanged one-spend statement to the guard theorem's fields/layout."""
import pathlib,re
E=pathlib.Path('evidence/qpcorollary-20261127')
t=pathlib.Path('evidence/clean-20261126/lean/OneSpendFinal.lean').read_text()
prefix,rest=t.split('theorem privacy_one_spend_final',1)
prefix=prefix.replace('import OneSpendEnumeration','import QPCBinding\nimport QPCNative').replace('variable (pivot : Fin 10 → Bool)\n','')
prefix=re.sub(r'set_option hygiene false in\nlocal notation .*?(?=\n\n)', '', prefix, flags=re.S)
statement=rest.split(' := by',1)[0]
statement=statement.replace(' {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]\n    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)', '\n    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)')
layout='(layout25 pivot g terminalShape.toSelectedShape.toPublicShape hfacts.pv_notin (countShape_of_family pivot g hfacts hcode))'
instance='(I52 pivot g base '+layout+' words tower ext pre index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)'
statement=statement.replace('T52e',instance).replace('L52e',layout).replace('R52e','(canonicalRep22 base words tower)')
def subst(s):
 for a,b in [('pivot','(PTOP.GuardModel.physicalRow 0)'),('base','qmBase'),('F','QM31'),('E','WideE')]:s=re.sub(r'\b'+a+r'\b',lambda _:b,s)
 # Preserve the binder's source template, specialize every subsequent g occurrence.
 head,tail=s.split('SourceChallenges)',1)
 tail=re.sub(r'\bg\b','(PTOP.GuardModel.installSourceLayout g)',tail)
 return head+'SourceChallenges)'+tail
statement=subst(statement)
rep='(canonicalRep22 qmBase words tower)'
extra=f'''
    -- MODEL BINDING: mathematical callbacks; Rust computation is a later link.
    (model_binding : PTOP.QPC.ModelBinding g {rep} ext queryPoint foldPoint s)
    (lineNode : Nat → M31)
    (NodeEmbedding : ∀ ch, PTOP.QPC.CheckReached s ch → ∀ n,
      (PTOP.GuardModel.sourceIssued g {rep} ext queryPoint foldPoint ch).node n =
        algebraMap M31 WideE (lineNode n))
    (Geometry : ∀ ch, PTOP.QPC.CheckReached s ch → PTOP.SpecAttemptPivot.geo
      (PTOP.GuardModel.physicalRow 0)
      (PTOP.GuardModel.sourceIssued g {rep} ext queryPoint foldPoint ch))
    (GeometryBase : ∀ ch, PTOP.QPC.CheckReached s ch → PTOP.TypedSpecPivot.geoBase qmBase
      (PTOP.GuardModel.sourceIssued g {rep} ext queryPoint foldPoint ch))
    (Embedding : g.embedding = algebraMap QM31 WideE)
    (LastInactive : ∀ ch, PTOP.QPC.CheckReached s ch → PTOP.GuardModel.inactive
      (PTOP.GuardModel.sourceIssued g {rep} ext queryPoint foldPoint ch) 1023)
'''
statement=statement.replace('\n :\n',extra+'\n :\n').replace('nativeG063 s store publish0 d v','PTOP.QPC.quickNativeG063 s store publish0 d v')
body=f''' := by
  have installed_check : ∀ ch, s.publicCheck ch =
      decide (PTOP.QPC.IssuedSpec g {rep} ext queryPoint foldPoint ch) := by
    intro ch
    rw [instance_added]
    rfl
  have sufficient := PTOP.QPC.bound_sufficient g {rep} ext queryPoint foldPoint s
    model_binding installed_check lineNode NodeEmbedding Geometry GeometryBase Embedding LastInactive
  rw [PTOP.QPC.quick_native_eq s store publish0 sufficient d]
  exact privacy_one_spend_final (PTOP.GuardModel.physicalRow 0)
    (PTOP.GuardModel.installSourceLayout g) qmBase words ext tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    terminalShape Code hfacts hcode store s instance_added publish0 guard w26 hpre geometry chart degree valid
    nodes_distinct_added helper_balance_added material_degree_added material_cube_added
    padding_support_added padding_total_added weights_total evaluation_total d mu nu walletKeys_added

#check privacy_one_spend_final_quick
#print axioms privacy_one_spend_final_quick
end PTOP.AspisPrivacyCertificate62
end
'''
out=prefix+'\nopen FieldInstance54\nopen PTOP.GuardModel (qmBase)\n\n/-! Same one-spend conclusion for the quick model. The fields, pivot, base and\ninstalled source layout are the specialization determined by GuardModelInstance.\nLEAD TO CONFIRM: this explicit specialization is the intended model binding. -/\ntheorem privacy_one_spend_final_quick'+statement+body
(E/'lean/QPCCorollary.lean').write_text(out)
