import AspisRRTableEnv
import AspisRRIndepGeneric

/-! Witness-adversary independence and factorisation for arbitrary table providers `T`
at `modelEnvT TSeed D parse`:

1. Pairwise agreement: for any two table providers `T, T'` with `SamePublicFace T T'`,
   both `witnessAdversaryC` and `ownWitnessAdversary` agree identically (and `WitnessGameAnyX`
   is equivalent when `T.base.publicOf` also agrees).
2. Factor form for a family `TT : I → ProgProvider ...` whose public face depends on `i`
   only through `pd i` (`∀ i i', pd i = pd i' → SamePublicFace (TT i) (TT i')`):
   single secret-free functions `factorTableWitnessAdversaryC : PD → WAdversary` and
   `factorTableOwnWitnessAdversary : PD → WAdversary` matching `TT i` at `pd i` for every `i`.
3. `ownWitnessAdversary` has advantage `0` at `modelEnvT TSeed D parse`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace AspisRR.TableEnv

open Classical
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealDeliveredB
open AspisRR.RealSimSplit AspisRR.RealKSBridge AspisRR.RealAssemble AspisRR.BlitzAll6
open AspisRR.Indep
open ManySpend

section TableIndep

variable {F Sample TSim Statement Nullifier W' : Type}

/-! ## 1. Pairwise agreement from `SamePublicFace` -/

theorem table_witnessAdversaryC_eq_of_samePublicFace (TSeed : Type)
    (T T' : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (extract : Extractor (Witness := W') (Publication := RplWire) (Q := Bytes) (A := State))
    (h : SamePublicFace T T') :
    witnessAdversaryC T (modelEnvT (F := F) TSeed D parse) V () x0 C extract =
      witnessAdversaryC T' (modelEnvT (F := F) TSeed D parse) V () x0 C extract :=
  witnessAdversaryC_eq_of_samePublicFace T T' (modelEnvT (F := F) TSeed D parse) V () x0 C extract
    h (Or.inr (fun _ _ _ _ => rfl))

theorem table_ownWitnessAdversary_eq_of_samePublicFace (TSeed : Type)
    (T T' : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (h : SamePublicFace T T') :
    ownWitnessAdversary T (modelEnvT (F := F) TSeed D parse) () x0 C =
      ownWitnessAdversary T' (modelEnvT (F := F) TSeed D parse) () x0 C :=
  ownWitnessAdversary_eq_of_samePublicFace T T' (modelEnvT (F := F) TSeed D parse) () x0 C
    h (Or.inr (fun _ _ _ _ => rfl))

theorem table_witnessGameAnyX_iff_of_samePublicFace (TSeed : Type)
    (T T' : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (Rel : AspisRR.Public → W' → Prop)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (extract : Extractor (Witness := W') (Publication := RplWire) (Q := Bytes) (A := State))
    (h : SamePublicFace T T')
    (hpub : ∀ c r, T.base.publicOf () c r = T'.base.publicOf () c r)
    (d : Draw Unit Bytes State TSeed) :
    WitnessGameAnyX T.base V Rel
      (witnessAdversaryC T (modelEnvT (F := F) TSeed D parse) V () x0 C extract) d ↔
    WitnessGameAnyX T'.base V Rel
      (witnessAdversaryC T' (modelEnvT (F := F) TSeed D parse) V () x0 C extract) d :=
  witnessGameAnyX_iff_of_eq T.base T'.base V Rel Rel _ _ d
    (pubOracle_eq_of_allowed_publicOf T.base T'.base d.family h.allowed_iff
      (fun c r => by cases d.family; exact hpub c r))
    (fun _ _ => Iff.rfl)
    (congrFun (table_witnessAdversaryC_eq_of_samePublicFace TSeed T T' V D parse x0 C extract h) (wview d))

/-! ## 2. Factor form `A : PD → WAdversary` for a family `TT : I → ProgProvider ...` -/

/-- Single secret-free witness adversary `PD → WAdversary` for a family of table providers
`TT : I → ProgProvider ...` whose public face depends on `i` only through `pd i`. -/
def factorTableWitnessAdversaryC {I PD : Type} (TSeed : Type)
    (TT : I → ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (pd : I → PD)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (extract : Extractor (Witness := W') (Publication := RplWire) (Q := Bytes) (A := State))
    (p : PD) :
    WAdversary Unit ManySpend.Request AspisRR.Public W' Bytes State TSeed :=
  if h : ∃ i : I, pd i = p then
    witnessAdversaryC (TT h.choose) (modelEnvT (F := F) TSeed D parse) V () x0 (camp p) extract
  else
    fun _ => .done []

theorem table_witnessAdversaryC_factor {I PD : Type} (TSeed : Type)
    (TT : I → ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (pd : I → PD)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (extract : Extractor (Witness := W') (Publication := RplWire) (Q := Bytes) (A := State))
    (hface : ∀ i i' : I, pd i = pd i' → SamePublicFace (TT i) (TT i'))
    (i : I) :
    witnessAdversaryC (TT i) (modelEnvT (F := F) TSeed D parse) V () x0 (camp (pd i)) extract =
      factorTableWitnessAdversaryC TSeed TT V D parse x0 pd camp extract (pd i) := by
  have hex : ∃ j : I, pd j = pd i := ⟨i, rfl⟩
  unfold factorTableWitnessAdversaryC
  rw [dite_cond_eq_true (eq_true hex)]
  exact table_witnessAdversaryC_eq_of_samePublicFace TSeed (TT i) (TT hex.choose)
    V D parse x0 (camp (pd i)) extract (hface i hex.choose hex.choose_spec.symm)

/-- Single secret-free own-proof witness adversary `PD → WAdversary` for a family of table
providers `TT : I → ProgProvider ...` whose public face depends on `i` only through `pd i`. -/
def factorTableOwnWitnessAdversary {I PD : Type} (TSeed : Type)
    (TT : I → ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (pd : I → PD)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (p : PD) :
    WAdversary Unit ManySpend.Request AspisRR.Public (ManySpend.Witness F) Bytes State TSeed :=
  if h : ∃ i : I, pd i = p then
    ownWitnessAdversary (TT h.choose) (modelEnvT (F := F) TSeed D parse) () x0 (camp p)
  else
    fun _ => .done []

theorem table_ownWitnessAdversary_factor {I PD : Type} (TSeed : Type)
    (TT : I → ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (pd : I → PD)
    (camp : PD → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hface : ∀ i i' : I, pd i = pd i' → SamePublicFace (TT i) (TT i'))
    (i : I) :
    ownWitnessAdversary (TT i) (modelEnvT (F := F) TSeed D parse) () x0 (camp (pd i)) =
      factorTableOwnWitnessAdversary TSeed TT D parse x0 pd camp (pd i) := by
  have hex : ∃ j : I, pd j = pd i := ⟨i, rfl⟩
  unfold factorTableOwnWitnessAdversary
  rw [dite_cond_eq_true (eq_true hex)]
  exact table_ownWitnessAdversary_eq_of_samePublicFace TSeed (TT i) (TT hex.choose)
    D parse x0 (camp (pd i)) (hface i hex.choose hex.choose_spec.symm)

/-! ## 3. Own-proof witness adversary has advantage `0` at `modelEnvT` -/

theorem table_modelEnvT_ownWitnessAdversary_advantage_zero (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (Rel : AspisRR.Public → ManySpend.Witness F → Prop)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (law : HonestCall.Law (Draw Unit Bytes State TSeed))
    (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    witnessAdvantageAnyX T.base V Rel law
      (ownWitnessAdversary T (modelEnvT (F := F) TSeed D parse) () x0 C) = 0 :=
  ownWitnessAdversary_advantage_zero_of_noOwnProve T (modelEnvT (F := F) TSeed D parse)
    V Rel law () x0 C (fun _ _ _ _ => rfl)

end TableIndep

end AspisRR.TableEnv
end

#check @AspisRR.TableEnv.table_witnessAdversaryC_eq_of_samePublicFace
#check @AspisRR.TableEnv.table_ownWitnessAdversary_eq_of_samePublicFace
#check @AspisRR.TableEnv.table_witnessGameAnyX_iff_of_samePublicFace
#check @AspisRR.TableEnv.table_witnessAdversaryC_factor
#check @AspisRR.TableEnv.table_ownWitnessAdversary_factor
#check @AspisRR.TableEnv.table_modelEnvT_ownWitnessAdversary_advantage_zero
#print axioms AspisRR.TableEnv.table_witnessAdversaryC_eq_of_samePublicFace
#print axioms AspisRR.TableEnv.table_ownWitnessAdversary_eq_of_samePublicFace
#print axioms AspisRR.TableEnv.table_witnessGameAnyX_iff_of_samePublicFace
#print axioms AspisRR.TableEnv.table_witnessAdversaryC_factor
#print axioms AspisRR.TableEnv.table_ownWitnessAdversary_factor
#print axioms AspisRR.TableEnv.table_modelEnvT_ownWitnessAdversary_advantage_zero
