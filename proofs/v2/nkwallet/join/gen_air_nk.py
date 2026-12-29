#!/usr/bin/env python3
"""Port clientproof6/BlockEquations.lean and clientproof6/CopyClasses.lean to V2-PIN-8
(`baseNK`, `AirNK`, 139 copy links, split-key Block 0 and Block 3, `AspisV2ClientPin8`).
"""
from pathlib import Path
import sys


def port_block_equations(v2: Path, out: Path) -> None:
    s = (v2 / "clientproof6/BlockEquations.lean").read_text()

    # Keep only from checkAllBlocks onwards; reuse all helper lemmas from BlockEquations!
    # Actually porting checkAllBlocks + digestAppendBlocks + private helpers + transfer/withdrawal/made
    # avoids any visibility issues with private lemmas.
    old_hdr = """import TraceSchedule
import ClientPublic
noncomputable section
namespace V2.ClientProof.Round
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words)
open V2.ClientProof.Construction
open ZK3.Campaign.Seeded.Online Coupling.R3
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24"""

    new_hdr = """import nkwallet.join.TraceScheduleNK
import nkwallet.join.WriterBridgeNK
import nkwallet.join.ClientPublicNK
import BlockEquations
noncomputable section
namespace V2.ClientProof.Round.NK
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words packed squeeze)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Construction.Auxiliary.NK
open V2.ClientProof.Round V2.ClientProof.Round.NK
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open ZK3.Campaign.Seeded.Online Coupling.R3
open V2Model.NK"""

    assert old_hdr in s, "header mismatch in BlockEquations.lean"
    s = s.replace(old_hdr, new_hdr, 1)

    # Drop the already-compiled public helper lemmas (lines 23..185) and keep from checkAllBlocks
    i_start = s.index("theorem emptyRoots_eq")
    i_check = s.index("theorem checkAllBlocks")
    owner_helper = """private theorem zeroWords_val (k : Nat) :
    wordAt (Array.repeat 10#usize aspis_core.field.M31.ZERO).val k = 0 := by
  unfold wordAt
  simp only [Array.repeat, Array.from_val, List.getElem?_replicate, aspis_core.field.M31.ZERO]
  split <;> simp

private theorem ownerInitialEqNK (D : Geometry M F G) {t' : CTrace} {ak : Words} {r' : Nat → M24} {z' : State24}
    (sl : Slot t' 0 (ownerPreStateNK ak) r' z') (c : Fin 24) (h10 : ¬(10 ≤ c.val ∧ c.val < 20)) :
    cell (Construction.matrix D t') (16 * 0) c.val - algebraMap M F (if c.val = 23 then ownerTweak else 0) = 0 := by
  rw [cellInit D (by decide) sl c]
  unfold ownerPreStateNK
  rw [dite_eq_right h10]
  by_cases h23 : c.val = 23
  · simp [h23, ownerTweak]; exact sub_self _
  · simp [h23]

private theorem authInitialEqNK (D : Geometry M F G) {t' : CTrace} {r' : Nat → M24} {z' : State24}
    (sl : Slot t' 3 (ClientProof.initial 0x41530009 10) r' z') (c : Fin 24) :
    cell (Construction.matrix D t') (16 * 3) c.val -
      (if c.val = 14 then algebraMap M F authDomain else if c.val = 15 then (10 : F) else 0) = 0 := by
  rw [cellInit D (by decide) sl c]
  unfold ClientProof.initial authDomain
  split_ifs <;> first | omega | simp [embed_nat, map_ofNat]

"""
    s = s[:i_start] + owner_helper + s[i_check:]

    # Update checkAllBlocks -> checkAllBlocksNK
    s = s.replace("theorem checkAllBlocks ", "theorem checkAllBlocksNK ", 1)
    s = s.replace("apply checkAllBlocks ", "apply checkAllBlocksNK ")
    s = s.replace("initialD1 st b", "initialNK st b")
    s = s.replace("chunk st b", "chunkNK st b")
    s = s.replace("domainWord st b k", "domainWordB3 st b k")
    s = s.replace("Construction.Auxiliary.Blocks ", "BlocksNK ")
    s = s.replace("unfold Pin3.lanes", "unfold lanesNK")
    s = s.replace("change paymentD1 st r", "change paymentNK st r")
    s = s.replace("unfold paymentD1", "unfold paymentNK")

    # Update transferBlockEquations / withdrawalBlockEquations / madeBlockEquations
    s = s.replace("theorem transferBlockEquations ", "theorem transferBlockEquationsNK ", 1)
    s = s.replace("theorem withdrawalBlockEquations ", "theorem withdrawalBlockEquationsNK ", 1)
    s = s.replace("theorem madeBlockEquations ", "theorem madeBlockEquationsNK ", 1)
    s = s.replace("transferBlockEquations ", "transferBlockEquationsNK ")
    s = s.replace("withdrawalBlockEquations ", "withdrawalBlockEquationsNK ")
    s = s.replace("(x : Construction.Input)", "(x : InputNK)")
    s = s.replace("(h : Send ", "(h : SendNK ")
    s = s.replace("(h : Withdraw ", "(h : WithdrawNK ")
    s = s.replace("(a : Args) (h : ValidInput a)", "(a : ArgsNK) (h : ValidInputNK a)")
    s = s.replace("Request.fields ", "fieldsNK ")
    s = s.replace("Request.builtStatement ", "builtStatementNK ")
    s = s.replace("published (", "publishedNK (")
    s = s.replace("made (", "madeNK (")
    s = s.replace("made a h", "madeNK a h")
    s = s.replace("(built (", "(builtNK (")
    s = s.replace("obtain ⟨t',after',owner,dCh,dRec,pair,chSaltSt,recSaltSt,hTr,recT⟩ :=\n    transferSlots ",
                  "obtain ⟨t',after',ak,owner,dCh,dRec,pair,chSaltSt,recSaltSt,hTr,recT⟩ :=\n    transferSlotsNK ")
    s = s.replace("obtain ⟨t',after',owner,dCh,pair,chSaltSt,hWd,recW⟩ :=\n    withdrawalSlots ",
                  "obtain ⟨t',after',ak,owner,dCh,pair,chSaltSt,hWd,recW⟩ :=\n    withdrawalSlotsNK ")

    # Patch hInit in transferBlockEquationsNK: b = 0 comes FIRST in initialNK, and b = 3 uses authInitialEqNK
    old_tr_init = """    unfold initialD1 Payment.node fixedD1 Payment.note
    by_cases h4 : b = 4"""
    new_tr_init = """    unfold initialNK Payment.node fixedNK Payment.note
    by_cases h0 : b = 0
    · subst b
      rw [ite_eq_left rfl]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left h10]
      · rw [ite_eq_right h10, ceq]
        exact ownerInitialEqNK D com.b0 c h10
    rw [ite_eq_right h0]
    by_cases h4 : b = 4"""
    assert s.count(old_tr_init) == 2, f"expected 2 occurrences of old_tr_init, got {s.count(old_tr_init)}"
    s = s.replace(old_tr_init, new_tr_init)

    # Patch b = 4 and b = 33 and hnode inside initialNK: note suffixB3 instead of inline suffix!
    # Wait: let's check what initialNK has for node b:
    #   else if node b then
    #     if (10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ s.transfer = false)) ∨ (b = 4 ∧ i = 22)
    #     then 0 else z i - algebraMap M F (suffixB3 b (outputBit s b) i)
    # So we replace the h4 / h33 / hnode / b=0 / b=3 branches cleanly!
    # Let's replace the entire b=4..b=30 block in BOTH transfer and withdrawal cleanly.
    old_tr_h4_end = """    by_cases h4 : b = 4
    · subst b
      simp only [show 4 ≤ 4 ∧ 4 < 25 ∨ 33 ≤ 4 ∧ 4 < 57 by decide,ite_true]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      by_cases h22 : i = 22; · rw [ite_eq_right h10,ite_eq_left h22]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) com.b4 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases h33 : b = 33
    · subst b
      simp only [show 4 ≤ 33 ∧ 33 < 25 ∨ 33 ≤ 33 ∧ 33 < 57 by decide,ite_true,
        show (33 : Nat) ≠ 4 by decide,ite_false,show st.transfer = true from hTrans]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      by_cases h22 : i = 22
      · rw [ite_eq_right h10,ite_eq_left h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
        simp [show ¬(c.val < 10) by omega,show ¬(c.val < 20) by omega,show c.val = 22 by omega]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · rw [ite_eq_left hnode,ite_eq_right h4,ite_eq_right h33]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      rw [ite_eq_right h10,ceq]
      by_cases hloc : 5 ≤ b ∧ b < 25
      · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
        have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
        rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
      by_cases happ : 34 ≤ b ∧ b < 54
      · have st' := app.levels (b - 34) (by omega)
        rw [show 34 + (b - 34) = b by omega] at st'
        split at st' <;> exact nodeInitialEq D hb st'.1 c h10
      · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
        have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
        rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
    · rw [ite_eq_right hnode]
      by_cases h0 : b = 0
      · subst b; simp only [true_or,or_true,ite_true,ceq]
        exact spongeInitialEq D (by decide) com.b0 c
      by_cases h1 : b = 1
      · subst b; simp only [or_true,true_or,ite_true,
          show (1 : Nat) ≠ 0 by decide,show (1 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b1 c
      by_cases h3 : b = 3
      · subst b; simp only [or_true,true_or,ite_true,
          show (3 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 25 by decide,show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 30 by decide,show (3 : Nat) ≠ 27 by decide,ite_false,false_or,and_false,ceq]
        exact zeroInitialEq D (by decide) com.b3 c
      by_cases h25 : b = 25
      · subst b; simp only [or_true,ite_true,show (25 : Nat) ≠ 0 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b25 c
      by_cases h27 : b = 27
      · subst b; simp only [show st.transfer = true from hTrans,and_self,or_true,true_or,ite_true,
          show (27 : Nat) ≠ 0 by decide,show (27 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) recT.b27 c
      by_cases h30 : b = 30
      · subst b; simp only [or_true,true_or,ite_true,
          show (30 : Nat) ≠ 0 by decide,show (30 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) recT.b30 c
      · rw [ite_eq_right (by simp only [show st.transfer = true from hTrans,Bool.true_eq_false,false_and,true_and,or_false]; omega)]"""

    new_tr_h4_end = """    by_cases h4 : b = 4
    · subst b
      simp only [show 4 ≤ 4 ∧ 4 < 25 ∨ 33 ≤ 4 ∧ 4 < 57 by decide, ite_true,
        show (4 : Nat) ≠ 33 by decide, false_and, not_false_eq_true, and_true, true_and]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left (Or.inl h10)]
      by_cases h22 : i = 22
      · rw [ite_eq_left (Or.inr h22)]
      · rw [ite_eq_right (by rintro (h | h); exact h10 h; exact h22 h), ceq, cellInit D (by decide) com.b4 c, pairInit_val]
        unfold suffixB3 outputBit
        simp only [show (4 : Nat) = 4 ∨ (4 : Nat) = 33 by decide, true_or, or_true, ite_true,
          show (4 : Nat) ≠ 33 by decide, false_and, ite_false]
        split_ifs <;> first | omega | tauto | simp [embed_nat, map_ofNat]
    by_cases h33 : b = 33
    · subst b
      simp only [show 4 ≤ 33 ∧ 33 < 25 ∨ 33 ≤ 33 ∧ 33 < 57 by decide, ite_true,
        show st.transfer = true from hTrans, Bool.true_eq_false, and_false, not_false_eq_true,
        and_true, show (33 : Nat) ≠ 4 by decide, false_and, or_false]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left h10]
      · rw [ite_eq_right h10, ceq, cellInit D (by decide) app.b33 c, pairInit_val]
        unfold suffixB3 outputBit
        simp only [show (33 : Nat) = 4 ∨ (33 : Nat) = 33 by decide, true_or, or_true, ite_true,
          show st.transfer = true from hTrans, and_self]
        split_ifs <;> first | omega | tauto | simp [embed_nat, map_ofNat]
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · rw [ite_eq_left hnode]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left (Or.inl ⟨h10.1, h10.2, by intro ⟨h33', _⟩; exact h33 h33'⟩)]
      · rw [ite_eq_right (by rintro (⟨a, b', _⟩ | ⟨h4', _⟩); exact h10 ⟨a, b'⟩; exact h4 h4'), ceq]
        have hsuf : algebraMap M F (suffixB3 b (outputBit st b) c.val) =
            if c.val = 23 then (0x41531005 : F) else 0 := by
          unfold suffixB3 outputBit
          simp only [h4, h33, false_or, false_and, ite_false]
          split_ifs <;> simp [embed_nat, map_ofNat]
        rw [hsuf]
        by_cases hloc : 5 ≤ b ∧ b < 25
        · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
          have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
          rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
          exact nodeInitialEq D hb st' c h10
        by_cases happ : 34 ≤ b ∧ b < 54
        · have st' := app.levels (b - 34) (by omega)
          rw [show 34 + (b - 34) = b by omega] at st'
          split at st' <;> exact nodeInitialEq D hb st'.1 c h10
        · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
          have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
          rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
          exact nodeInitialEq D hb st' c h10
    · rw [ite_eq_right hnode]
      by_cases h1 : b = 1
      · subst b; simp only [or_true, true_or, ite_true,
          show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 25 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) com.b1 c
      by_cases h3 : b = 3
      · subst b; simp only [or_true, true_or, ite_true, ceq]
        exact authInitialEqNK D com.b3 c
      by_cases h25 : b = 25
      · subst b; simp only [or_true, ite_true, show (25 : Nat) ≠ 3 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) com.b25 c
      by_cases h27 : b = 27
      · subst b; simp only [show st.transfer = true from hTrans, and_self, or_true, true_or, ite_true,
          show (27 : Nat) ≠ 3 by decide, show (27 : Nat) ≠ 25 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) recT.b27 c
      by_cases h30 : b = 30
      · subst b; simp only [or_true, true_or, ite_true,
          show (30 : Nat) ≠ 3 by decide, show (30 : Nat) ≠ 25 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) recT.b30 c
      · rw [ite_eq_right (by simp only [show st.transfer = true from hTrans, Bool.true_eq_false, false_and, true_and, false_or, or_false]; omega)]"""
    assert old_tr_h4_end in s, "old_tr_h4_end not found"
    s = s.replace(old_tr_h4_end, new_tr_h4_end, 1)

    old_wd_h4_end = """    by_cases h4 : b = 4
    · subst b
      simp only [show 4 ≤ 4 ∧ 4 < 25 ∨ 33 ≤ 4 ∧ 4 < 57 by decide,ite_true]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      by_cases h22 : i = 22; · rw [ite_eq_right h10,ite_eq_left h22]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) com.b4 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases h33 : b = 33
    · subst b
      simp only [show 4 ≤ 33 ∧ 33 < 25 ∨ 33 ≤ 33 ∧ 33 < 57 by decide,ite_true,
        show (33 : Nat) ≠ 4 by decide,ite_false,show st.transfer = false from hTrans,Bool.false_eq_true]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left h10,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
        simp only [show ¬(c.val < 10) by omega,ite_false,show c.val < 20 by omega,ite_true,zeroWords_val,map_zero,sub_zero]
      by_cases h22 : i = 22
      · rw [ite_eq_right h10,ite_eq_left h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
        simp [show ¬(c.val < 10) by omega,show ¬(c.val < 20) by omega,show c.val = 22 by omega]
      rw [ite_eq_right h10,ite_eq_right h22,ceq,cellInit D (by decide) app.b33 c,pairInit_val]
      split_ifs <;> first | omega | simp [embed_nat,map_ofNat]
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · rw [ite_eq_left hnode,ite_eq_right h4,ite_eq_right h33]
      by_cases h10 : 10 ≤ i ∧ i < 20; · rw [ite_eq_left h10]
      rw [ite_eq_right h10,ceq]
      by_cases hloc : 5 ≤ b ∧ b < 25
      · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
        have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
        rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
      by_cases happ : 34 ≤ b ∧ b < 54
      · have st' := app.levels (b - 34) (by omega)
        rw [show 34 + (b - 34) = b by omega] at st'
        split at st' <;> exact nodeInitialEq D hb st'.1 c h10
      · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
        have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
        rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
        exact nodeInitialEq D hb st' c h10
    · rw [ite_eq_right hnode]
      by_cases h0 : b = 0
      · subst b; simp only [true_or,or_true,ite_true,ceq]
        exact spongeInitialEq D (by decide) com.b0 c
      by_cases h1 : b = 1
      · subst b; simp only [or_true,true_or,ite_true,
          show (1 : Nat) ≠ 0 by decide,show (1 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b1 c
      by_cases h3 : b = 3
      · subst b; simp only [or_true,true_or,ite_true,
          show (3 : Nat) ≠ 0 by decide,show (3 : Nat) ≠ 25 by decide,show (3 : Nat) ≠ 1 by decide,
          show (3 : Nat) ≠ 30 by decide,show st.transfer = false from hTrans,Bool.false_eq_true,
          ite_false,false_or,false_and,ceq]
        exact zeroInitialEq D (by decide) com.b3 c
      by_cases h25 : b = 25
      · subst b; simp only [or_true,ite_true,show (25 : Nat) ≠ 0 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) com.b25 c
      by_cases h27 : b = 27
      · subst b; simp only [show st.transfer = false from hTrans,Bool.false_eq_true,true_and,or_true,true_or,
          ite_true,show (27 : Nat) ≠ 0 by decide,show (27 : Nat) ≠ 25 by decide,show (27 : Nat) ≠ 1 by decide,
          show (27 : Nat) ≠ 30 by decide,ite_false,false_and,false_or,ceq]
        exact zeroInitialEq D (by decide) recW.b27 c
      by_cases h28 : b = 28
      · subst b; simp only [show st.transfer = false from hTrans,Bool.false_eq_true,true_and,or_true,true_or,
          ite_true,show (28 : Nat) ≠ 0 by decide,show (28 : Nat) ≠ 25 by decide,show (28 : Nat) ≠ 1 by decide,
          show (28 : Nat) ≠ 30 by decide,ite_false,false_and,false_or,ceq]
        exact zeroInitialEq D (by decide) recW.b28 c
      by_cases h30 : b = 30
      · subst b; simp only [or_true,true_or,ite_true,
          show (30 : Nat) ≠ 0 by decide,show (30 : Nat) ≠ 25 by decide,ite_false,ceq]
        exact spongeInitialEq D (by decide) recW.b30 c
      by_cases h32 : b = 32
      · subst b; simp only [show st.transfer = false from hTrans,Bool.false_eq_true,true_and,or_true,true_or,
          ite_true,show (32 : Nat) ≠ 0 by decide,show (32 : Nat) ≠ 25 by decide,show (32 : Nat) ≠ 1 by decide,
          show (32 : Nat) ≠ 30 by decide,ite_false,false_and,false_or,ceq]
        exact zeroInitialEq D (by decide) recW.b32 c
      · rw [ite_eq_right (by simp only [show st.transfer = false from hTrans,Bool.false_eq_true,false_and,true_and,or_false]; omega)]"""

    new_wd_h4_end = """    by_cases h4 : b = 4
    · subst b
      simp only [show 4 ≤ 4 ∧ 4 < 25 ∨ 33 ≤ 4 ∧ 4 < 57 by decide, ite_true,
        show (4 : Nat) ≠ 33 by decide, false_and, not_false_eq_true, and_true, true_and]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left (Or.inl h10)]
      by_cases h22 : i = 22
      · rw [ite_eq_left (Or.inr h22)]
      · rw [ite_eq_right (by rintro (h | h); exact h10 h; exact h22 h), ceq, cellInit D (by decide) com.b4 c, pairInit_val]
        unfold suffixB3 outputBit
        simp only [show (4 : Nat) = 4 ∨ (4 : Nat) = 33 by decide, true_or, or_true, ite_true,
          show (4 : Nat) ≠ 33 by decide, false_and, ite_false]
        split_ifs <;> first | omega | tauto | simp [embed_nat, map_ofNat]
    by_cases h33 : b = 33
    · subst b
      simp only [show 4 ≤ 33 ∧ 33 < 25 ∨ 33 ≤ 33 ∧ 33 < 57 by decide, ite_true,
        show st.transfer = false from hTrans, and_self, not_true_eq_false, and_false,
        show (33 : Nat) ≠ 4 by decide, false_and, or_false, ite_false, ceq,
        cellInit D (by decide) app.b33 c, pairInit_val]
      unfold suffixB3 outputBit
      simp only [show (33 : Nat) = 4 ∨ (33 : Nat) = 33 by decide, true_or, or_true, ite_true,
        show st.transfer = false from hTrans, Bool.false_eq_true, and_false, ite_false]
      by_cases h10 : 10 ≤ c.val ∧ c.val < 20
      · simp only [show ¬(c.val < 10) by omega, ite_false, show c.val < 20 by omega, ite_true,
          zeroWords_val, map_zero, show c.val ≠ 22 by omega, show c.val ≠ 23 by omega, sub_zero]
      · split_ifs <;> first | omega | tauto | simp [embed_nat, map_ofNat]
    by_cases hnode : (4 ≤ b ∧ b < 25) ∨ (33 ≤ b ∧ b < 57)
    · rw [ite_eq_left hnode]
      by_cases h10 : 10 ≤ i ∧ i < 20
      · rw [ite_eq_left (Or.inl ⟨h10.1, h10.2, by intro ⟨h33', _⟩; exact h33 h33'⟩)]
      · rw [ite_eq_right (by rintro (⟨a, b', _⟩ | ⟨h4', _⟩); exact h10 ⟨a, b'⟩; exact h4 h4'), ceq]
        have hsuf : algebraMap M F (suffixB3 b (outputBit st b) c.val) =
            if c.val = 23 then (0x41531005 : F) else 0 := by
          unfold suffixB3 outputBit
          simp only [h4, h33, false_or, false_and, ite_false]
          split_ifs <;> simp [embed_nat, map_ofNat]
        rw [hsuf]
        by_cases hloc : 5 ≤ b ∧ b < 25
        · let j : Usize := UScalar.ofNatCore (b - 5) (by scalar_tac)
          have st' := (com.localSteps j (by change b - 5 < 20; omega)).2.1
          rw [show 5 + j.val = b by change 5 + (b - 5) = b; omega] at st'
          exact nodeInitialEq D hb st' c h10
        by_cases happ : 34 ≤ b ∧ b < 54
        · have st' := app.levels (b - 34) (by omega)
          rw [show 34 + (b - 34) = b by omega] at st'
          split at st' <;> exact nodeInitialEq D hb st'.1 c h10
        · let j : Usize := UScalar.ofNatCore (b - 54) (by scalar_tac)
          have st' := (com.upperSteps j (by change b - 54 < 3; omega)).2.1
          rw [show 54 + j.val = b by change 54 + (b - 54) = b; omega] at st'
          exact nodeInitialEq D hb st' c h10
    · rw [ite_eq_right hnode]
      by_cases h1 : b = 1
      · subst b; simp only [or_true, true_or, ite_true,
          show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 25 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) com.b1 c
      by_cases h3 : b = 3
      · subst b; simp only [or_true, true_or, ite_true, ceq]
        exact authInitialEqNK D com.b3 c
      by_cases h25 : b = 25
      · subst b; simp only [or_true, ite_true, show (25 : Nat) ≠ 3 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) com.b25 c
      by_cases h27 : b = 27
      · subst b; simp only [show st.transfer = false from hTrans, Bool.false_eq_true, true_and, or_true, true_or,
          ite_true, show (27 : Nat) ≠ 3 by decide, show (27 : Nat) ≠ 25 by decide, show (27 : Nat) ≠ 1 by decide,
          show (27 : Nat) ≠ 30 by decide, ite_false, false_and, false_or, ceq]
        exact zeroInitialEq D (by decide) recW.b27 c
      by_cases h28 : b = 28
      · subst b; simp only [show st.transfer = false from hTrans, Bool.false_eq_true, true_and, or_true, true_or,
          ite_true, show (28 : Nat) ≠ 3 by decide, show (28 : Nat) ≠ 25 by decide, show (28 : Nat) ≠ 1 by decide,
          show (28 : Nat) ≠ 30 by decide, ite_false, false_and, false_or, ceq]
        exact zeroInitialEq D (by decide) recW.b28 c
      by_cases h30 : b = 30
      · subst b; simp only [or_true, true_or, ite_true,
          show (30 : Nat) ≠ 3 by decide, show (30 : Nat) ≠ 25 by decide, ite_false, ceq]
        exact spongeInitialEq D (by decide) recW.b30 c
      by_cases h32 : b = 32
      · subst b; simp only [show st.transfer = false from hTrans, Bool.false_eq_true, true_and, or_true, true_or,
          ite_true, show (32 : Nat) ≠ 3 by decide, show (32 : Nat) ≠ 25 by decide, show (32 : Nat) ≠ 1 by decide,
          show (32 : Nat) ≠ 30 by decide, ite_false, false_and, false_or, ceq]
        exact zeroInitialEq D (by decide) recW.b32 c
      · rw [ite_eq_right (by simp only [show st.transfer = false from hTrans]; omega)]"""
    assert old_wd_h4_end in s, "old_wd_h4_end not found"
    s = s.replace(old_wd_h4_end, new_wd_h4_end, 1)

    # Patch hRate: domainWordB3, chunkNK, fixedNK, and b = 3 uses 10 (not 0)!
    s = s.replace("unfold domainWord V2Model.FG.domain", "unfold domainWordB3 V2Model.FG.domain")
    s = s.replace("have dwZero : domainWordB3 st b k = 0 := by unfold domainWord;",
                  "have dwZero : domainWordB3 st b k = 0 := by unfold domainWordB3;")
    s = s.replace("unfold chunk fixed Payment.node at hk", "unfold chunkNK fixedNK Payment.node at hk")
    s = s.replace(
        "by_cases h3 : b = 3; · subst b; exact rateZeroTail D (by decide) com.b3 com.zt 0 (fun _ _ _ => rfl) k (Nat.zero_le _) h24",
        "by_cases h3 : b = 3; · subst b; simp at hk; exact rateZeroTail D (by decide) com.b3 com.zt 10 (fun _ h _ => ite_eq_right (by omega)) k hk h24",
    )

    # Fix footer #print axioms and end namespace
    s = s.replace("#print axioms checkAllBlocks\n", "#print axioms checkAllBlocksNK\n")
    s = s.replace("#print axioms transferBlockEquations\n", "#print axioms transferBlockEquationsNK\n")
    s = s.replace("#print axioms withdrawalBlockEquations\n", "#print axioms withdrawalBlockEquationsNK\n")
    s = s.replace("#print axioms madeBlockEquations\n", "#print axioms madeBlockEquationsNK\n")
    s = s.replace("end V2.ClientProof.Round", "end V2.ClientProof.Round.NK")
    s = s.replace("cases a with\n  | send", "cases a with\n  | send")

    (out / "BlockEquationsNK.lean").write_text(s)
    print(f"Wrote {out / 'BlockEquationsNK.lean'} ({len(s.splitlines())} lines)")


def port_copy_classes(v2: Path, out: Path) -> None:
    s = (v2 / "clientproof6/CopyClasses.lean").read_text()

    # Reuse all helper lemmas from CopyClasses (spongeChainLink..pathTripleLink) except pathTripleLink (uses CommonRecord)
    i_path = s.index("theorem pathTripleLink ")
    tail = s[i_path:]

    hdr = """import nkwallet.join.BlockEquationsNK
import CopyClasses
noncomputable section
namespace V2.ClientProof.Round.NK
open Aeneas Aeneas.Std V2.Funds.BoundedCollision
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open Perm (State24 state24OfArray StateCanonical digest24OfArray DigestCanonical digestOfState24)
open V2.ClientProof.Matrix
open V2.ClientProof (Words packed squeeze)
open V2.ClientProof.NK V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Construction.Auxiliary V2.ClientProof.Construction.Auxiliary.NK
open V2.ClientProof.Round V2.ClientProof.Round.NK
open V2.ClientProof.Interval (inc number more ended)
open AspisV2Client aspis_statement.pool_v1.f5w24_trace aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open ZK3.Campaign.Seeded.Online Coupling.R3
open V2Model.NK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option pp.maxSteps 140

private theorem listWordAt_noteNK (o s : Words) (v a : U32) :
    (∀ j < 10, wordAt (o.val ++ s.val ++ [v, a]) j = wordAt o.val j) ∧
    (∀ j < 10, wordAt (o.val ++ s.val ++ [v, a]) (10 + j) = wordAt s.val j) ∧
    wordAt (o.val ++ s.val ++ [v, a]) 20 = (v.val : M24) := by
  have lo : o.val.length = 10 := o.property
  have ls : s.val.length = 10 := s.property
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [wordAt_append_left (by rw [List.length_append, lo, ls]; omega), wordAt_append_left (by omega)]
  · rw [wordAt_append_left (by rw [List.length_append, lo, ls]; omega),
      wordAt_append_right (by omega), lo, show 10 + j - 10 = j by omega]
  · rw [wordAt_append_right (by rw [List.length_append, lo, ls])]
    have : 20 - (o.val ++ s.val).length = 0 := by rw [List.length_append, lo, ls]
    rw [this]; rfl

private theorem listWordAt_nfNK (k s : Words) :
    (∀ j < 10, wordAt (k.val ++ s.val) j = wordAt k.val j) ∧
    (∀ j < 10, wordAt (k.val ++ s.val) (10 + j) = wordAt s.val j) := by
  have lk : k.val.length = 10 := k.property
  refine ⟨fun j hj => wordAt_append_left (by omega), fun j hj => ?_⟩
  rw [wordAt_append_right (by omega), lk, show 10 + j - 10 = j by omega]

theorem authKeyLinkNK {t' : CTrace} {ak owner : Words} {x : InputNK} {a : U32} {anchor nullifier : Words}
    (com : CommonRecordNK ak owner x a anchor nullifier t')
    (k : Nat) (hk : k < 10) :
    actual t' (Fin.ofNat 27 (0 + k)) (Fin.ofNat 1024 59) =
    actual t' (Fin.ofNat 27 (10 + k)) (Fin.ofNat 1024 0) := by
  have hsrc := actualOut (by decide) com.b3 ⟨k, by omega⟩
  have hdst := actualInit (by decide) com.b0 ⟨10 + k, by omega⟩
  rw [show 16 * 3 + 11 = 59 by decide] at hsrc
  rw [show 16 * 0 = 0 by decide] at hdst
  rw [Nat.zero_add, hsrc, hdst]
  unfold ownerPreStateNK
  rw [dite_eq_left (show 10 ≤ 10 + k ∧ 10 + k < 20 by omega)]
  have hlen : ak.val.length = 10 := ak.property
  change (sponge 0x41530009 x.auth_secret.val ⟨k, by omega⟩ : M24) =
      ((ak.val[(10 + k) - 10]'(by rw [hlen]; omega)).val : M24)
  simp only [Nat.add_sub_cancel_left]
  exact (congrFun com.akEq ⟨k, hk⟩).symm

theorem occupancyBitLinkNK {t : CTrace} {rW : Words} {r1 : Nat → M24} {z1 : State24} {x : InputNK}
    (h4 : Slot t 4 (pairInit rW (occNK x)) r1 z1)
    (hbit : x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32)
    (hflag : Construction.read t.state 0 1017 = some x.pair_leaf.second_occupied) :
    actual t (Fin.ofNat 27 22) (Fin.ofNat 1024 64) =
    actual t (Fin.ofNat 27 0) (Fin.ofNat 1024 1017) := by
  rw [show (64 : Nat) = 16*4 by decide, actualInit (by decide) h4 ⟨22, by decide⟩, pairInit_val,
    Construction.Auxiliary.stored t 0 1017 (by decide) (by decide) _ hflag]
  rcases hbit with e | e <;> simp [occNK, e] <;> rfl

"""

    # Port pathTripleLink and madeBlockLinks in tail
    tail = tail.replace("occupancyBitLink ", "occupancyBitLinkNK ")
    tail = tail.replace("theorem pathTripleLink ", "theorem pathTripleLinkNK ", 1)
    tail = tail.replace("pathTripleLink ", "pathTripleLinkNK ")
    tail = tail.replace("CommonRecord owner x", "CommonRecordNK ak owner x")
    tail = tail.replace("{owner : Words} {x : Construction.Input}", "{ak owner : Words} {x : InputNK}")
    tail = tail.replace("Construction.chosen x", "chosenNK x")
    tail = tail.replace("Construction.slot x", "slotNK x")
    tail = tail.replace("⟨slot x,", "⟨slotNK x,")
    tail = tail.replace("listWordAt_note ", "listWordAt_noteNK ")
    tail = tail.replace("listWordAt_nf ", "listWordAt_nfNK ")
    tail = tail.replace("theorem madeBlockLinks ", "theorem madeBlockLinksNK ", 1)
    tail = tail.replace("Construction.Auxiliary.BlockLinks ", "BlockLinksNK ")
    tail = tail.replace("(a : Args) (h : ValidInput a)", "(a : ArgsNK) (h : ValidInputNK a)")
    tail = tail.replace("Request.fields ", "fieldsNK ")
    tail = tail.replace("Request.builtStatement ", "builtStatementNK ")
    tail = tail.replace("published a h", "publishedNK a h")
    tail = tail.replace("published (", "publishedNK (")
    tail = tail.replace("made a h", "madeNK a h")
    tail = tail.replace("made (", "madeNK (")
    tail = tail.replace("(built a h)", "(builtNK a h)")
    tail = tail.replace("Construction.Auxiliary.schedule ", "scheduleNK ")
    tail = tail.replace("witnessInput a", "witnessInputNK a")
    tail = tail.replace("Construction.Auxiliary.paid a", "paidNK a")
    tail = tail.replace("(x : Construction.Input)", "(x : InputNK)")
    tail = tail.replace("(owner dCh : Words)", "(ak owner dCh : Words)")
    tail = tail.replace("intro t' x ch asset anchor nullifier change owner dCh", "intro t' x ch asset anchor nullifier change ak owner dCh")
    tail = tail.replace("change Send ", "change SendNK ")
    tail = tail.replace("change Withdraw ", "change WithdrawNK ")
    tail = tail.replace("obtain ⟨t',after',owner,dCh,dRec,pair,chSaltSt,recSaltSt,hTr,recT⟩ :=\n      transferSlots ",
                        "obtain ⟨t',after',ak,owner,dCh,dRec,pair,chSaltSt,recSaltSt,hTr,recT⟩ :=\n      transferSlotsNK ")
    tail = tail.replace("obtain ⟨t',after',owner,dCh,pair,chSaltSt,hWd,recW⟩ :=\n      withdrawalSlots ",
                        "obtain ⟨t',after',ak,owner,dCh,pair,chSaltSt,hWd,recW⟩ :=\n      withdrawalSlotsNK ")
    tail = tail.replace("        owner dCh chSaltSt eqT", "        ak owner dCh chSaltSt eqT")
    tail = tail.replace("sponge 0x41530001 x.nullifier_key.val ⟨0 + k,by omega⟩",
                        "Perm.permute24 (ownerInitNK ak x.nullifier_key) ⟨0 + k, by omega⟩")

    # Drop duplicate private listWordAt_note / listWordAt_nf in tail
    i_lw = tail.index("private theorem listWordAt_noteNK ")
    i_mb = tail.index("theorem madeBlockLinksNK ")
    tail = tail[:i_lw] + tail[i_mb:]

    # In madeBlockLinksNK, handle LinkNK (Fin 139): split i.val = 138 vs i.val < 138!
    # Inside both `| send` and `| withdraw` arms:
    for arm_old, rec_var in [
        ("    rw [eqT]\n    intro i hrem on; dsimp only; intro k hk\n    by_cases hcc : i.val ∈ ({0,1,3,4,5,6,7,8,10,15,132,134,135} : Finset Nat) ∨ (60 ≤ i.val ∧ i.val < 132)\n    · exact commonAndChange t' x ch pubIn.asset_id pubIn.anchor_root pubIn.nullifier pubIn.change_commitment\n        ak owner dCh chSaltSt eqT rfl eqZ h.opening.bit recT.common recT.b29 recT.dChEq recT.b30 recT.b31 i hcc k hk",
         "recT"),
        ("    rw [eqT]\n    intro i hrem on; dsimp only; intro k hk\n    by_cases hcc : i.val ∈ ({0,1,3,4,5,6,7,8,10,15,132,134,135} : Finset Nat) ∨ (60 ≤ i.val ∧ i.val < 132)\n    · exact commonAndChange t' x ch pubIn.asset_id pubIn.anchor_root pubIn.nullifier pubIn.change_commitment\n        ak owner dCh chSaltSt eqT rfl eqZ h.opening.bit recW.common recW.b29 recW.dChEq recW.b30 recW.b31 i hcc k hk",
         "recW"),
    ]:
        arm_new = f"""    rw [eqT]
    intro i hrem on; dsimp only; intro k hk
    by_cases h138 : i.val = 138
    · have ei : i = ⟨138, by decide⟩ := Fin.ext h138
      subst ei
      rw [edgeNK_138] at hk ⊢
      exact authKeyLinkNK {rec_var}.common k hk
    have hlt138 : i.val < 138 := by have := i.isLt; omega
    let i7 : Link3 := ⟨i.val, hlt138⟩
    have hei : i = ⟨i7.val, by omega⟩ := rfl
    rw [hei, edgeNK_lt i7] at hk ⊢
    rw [hei, enabledNK_lt st i7] at on
    change Pin3.enabled st i7 = true at on
    change ∀ _, _ at *
    have hrem7 : i7.val < 11 ∨ i7.val = 15 ∨ 16 < i7.val := hrem
    clear hrem hei h138 hlt138
    rename_i i_unused
    let i := i7
    by_cases hcc : i.val ∈ ({{0,1,3,4,5,6,7,8,10,15,132,134,135}} : Finset Nat) ∨ (60 ≤ i.val ∧ i.val < 132)
    · exact commonAndChange t' x ch pubIn.asset_id pubIn.anchor_root pubIn.nullifier pubIn.change_commitment
        ak owner dCh chSaltSt eqT rfl eqZ h.opening.bit {rec_var}.common {rec_var}.b29 {rec_var}.dChEq {rec_var}.b30 {rec_var}.b31 i hcc k hk"""
        assert arm_old in tail, f"arm_old for {rec_var} not found"
        tail = tail.replace(arm_old, arm_new, 1)

    # Fix `let i := i7` substitution: simpler to use `generalize` / `revert` or rename directly!
    # Actually `subst ei` needs `i` to be a free variable, NOT a `let`!
    # Replace that block cleanly by defining `have step7 : ∀ (i : Link3), ...`!
    tail = tail.replace("    rename_i i_unused\n    let i := i7\n", "")
    # Better: use `suffices ∀ (i : Link3), (i.val < 11 ∨ i.val = 15 ∨ 16 < i.val) → Pin3.enabled st i = true → ∀ k < (Pin3.edge i).src.width, actual t' (Fin.ofNat 27 ((Pin3.edge i).src.start + k)) (Fin.ofNat 1024 (Pin3.edge i).src.r) = actual t' (Fin.ofNat 27 ((Pin3.edge i).dst.start + k)) (Fin.ofNat 1024 (Pin3.edge i).dst.r) from this i7 hrem on k hk; intro i hrem on k hk`!
    bad_frag = """    have hrem7 : i7.val < 11 ∨ i7.val = 15 ∨ 16 < i7.val := hrem
    clear hrem hei h138 hlt138"""
    good_frag = """    revert on hk
    generalize h_i7 : i7 = j
    intro on hk
    have hrem7 : j.val < 11 ∨ j.val = 15 ∨ 16 < j.val := by rw [← h_i7]; exact hrem
    clear hrem hei h138 hlt138 h_i7 i i7
    rename_i i"""
    assert tail.count(bad_frag) == 2
    tail = tail.replace(bad_frag, good_frag)
    # Wait: `rename_i i` won't rename `j` if `j` is named; just use `clear ... i; rename j => i` -> better: use `suffices`!
    good_frag2 = """    suffices h7 : ∀ (i : Link3), (i.val < 11 ∨ i.val = 15 ∨ 16 < i.val) → Pin3.enabled st i = true →
        ∀ k < (Pin3.edge i).src.width,
          actual t' (Fin.ofNat 27 ((Pin3.edge i).src.start + k)) (Fin.ofNat 1024 (Pin3.edge i).src.r) =
          actual t' (Fin.ofNat 27 ((Pin3.edge i).dst.start + k)) (Fin.ofNat 1024 (Pin3.edge i).dst.r) from
      h7 i7 hrem on k hk
    clear i hrem on k hk hei h138 hlt138 i7
    intro i hrem on k hk"""
    tail = tail.replace(good_frag, good_frag2)

    # Also fix `omega` in hcases (since `hrem` is in scope) and footer #print axioms + add `made_valid_air_nk`
    tail = tail.replace("    change ∀ _, _ at *\n", "")
    tail = tail.replace("#print axioms spongeChainLink\n", "")
    tail = tail.replace("#print axioms outToRateLink\n", "")
    tail = tail.replace("#print axioms outToInitLink\n", "")
    tail = tail.replace("#print axioms rateToRateLink\n", "")
    tail = tail.replace("#print axioms occupancyBitLink\n", "")
    tail = tail.replace("#print axioms appendLevelLink\n", "")
    tail = tail.replace("#print axioms pathTripleLink\n", "#print axioms pathTripleLinkNK\n")
    tail = tail.replace("#print axioms madeBlockLinks\n", """
attribute [local irreducible] madeNK publishedNK baseNK RemainingLanesNK CopiesNK actual

/-- **Complete PIN-8 client trace AIR validity**: every honest `AspisV2ClientPin8.transfer` or
`AspisV2ClientPin8.withdrawal` produces a 139-link, 215-active-row trace satisfying both
`IOP.Valid (baseNK (Wire.statement p).statement D)` and `AirNK (Wire.statement p).statement D`. -/
theorem made_valid_air_nk (a : ArgsNK) (h : ValidInputNK a) (p : Wire.PublicPayment)
    (fields : fieldsNK a = inputs p) (treeOK : correctTree p) (D : Geometry M F G) :
    IOP.Valid (baseNK (Wire.statement p).statement D) (Coupling.R3.Witness.logical (actual (madeNK a h))) ∧
    AirNK (Wire.statement p).statement D (Coupling.R3.Witness.logical (actual (madeNK a h))) := by
  have hvalid : IOP.Valid (baseNK (Wire.statement p).statement D) (Coupling.R3.Witness.logical (actual (madeNK a h))) :=
    validTraceNK (Wire.statement p).statement D a h
      (allFamiliesNK a h p fields D
        (familiesNK a h p fields D
          (madeBlockEquationsNK a h p fields treeOK D)))
      (includeBalanceNK (Wire.statement p).statement a h
        (linksNK (Wire.statement p).statement a h
          (madeBlockLinksNK a h p fields treeOK)))
  exact ⟨hvalid, (exactAirNK (Wire.statement p).statement D _).mpr hvalid⟩

#print axioms authKeyLinkNK
#print axioms madeBlockLinksNK
#print axioms made_valid_air_nk
""")
    tail = tail.replace("end V2.ClientProof.Round", "end V2.ClientProof.Round.NK")

    # Fix `edgeB3` -> `Pin3.edge` in `edgeNK_lt` / `enabledNK_lt` (edgeB3 IS Pin3.edge!)
    # Check if `edgeNK_lt` gives `edgeB3 i7` which is defeq to `Pin3.edge i7` -> yes!

    (out / "CopyClassesNK.lean").write_text(hdr + tail)
    print(f"Wrote {out / 'CopyClassesNK.lean'} ({len((hdr + tail).splitlines())} lines)")


def main() -> None:
    v2 = Path(sys.argv[1])
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    port_block_equations(v2, out)
    port_copy_classes(v2, out)


if __name__ == "__main__":
    main()
