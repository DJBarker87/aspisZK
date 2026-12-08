import AspisWXFirstSplit
import AspisRRTableIndep

/-! Table-provider public-face independence and secret-free factorisation for
`witnessAdversaryFirst` (mirroring `AspisRRTableIndep.lean`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace AspisWX

open Classical
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealDeliveredB
open AspisRR.RealSimSplit AspisRR.RealKSBridge AspisRR.RealAssemble AspisRR.BlitzAll6
open AspisRR.Indep AspisRR.TableEnv
open ManySpend

section TableIndepFirst

variable {F Sample TSim Statement Nullifier W' : Type}

theorem table_witnessAdversaryFirst_eq_of_samePublicFace (TSeed : Type)
    (T T' : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (extract : Extractor (Witness := W') (Publication := RplWire) (Q := Bytes) (A := State))
    (h : SamePublicFace T T') :
    witnessAdversaryFirst T (modelEnvT (F := F) TSeed D parse) V () x0 C extract =
      witnessAdversaryFirst T' (modelEnvT (F := F) TSeed D parse) V () x0 C extract :=
  witnessAdversaryFirst_eq_of_samePublicFace T (modelEnvT (F := F) TSeed D parse) V () T' x0 C extract
    h (Or.inr (fun _ _ _ _ => rfl))

theorem table_witnessGameAnyXFirst_iff_of_samePublicFace (TSeed : Type)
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
      (witnessAdversaryFirst T (modelEnvT (F := F) TSeed D parse) V () x0 C extract) d ↔
    WitnessGameAnyX T'.base V Rel
      (witnessAdversaryFirst T' (modelEnvT (F := F) TSeed D parse) V () x0 C extract) d :=
  witnessGameAnyX_iff_of_eq T.base T'.base V Rel Rel _ _ d
    (pubOracle_eq_of_allowed_publicOf T.base T'.base d.family h.allowed_iff
      (fun c r => by cases d.family; exact hpub c r))
    (fun _ _ => Iff.rfl)
    (congrFun (table_witnessAdversaryFirst_eq_of_samePublicFace TSeed T T' V D parse x0 C extract h) (wview d))

/-- Single secret-free one-extraction witness adversary `PD → WAdversary` for a family of
table providers `TT : I → ProgProvider ...` whose public face depends on `i` only through `pd i`. -/
def factorTableWitnessAdversaryFirst {I PD : Type} (TSeed : Type)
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
    witnessAdversaryFirst (TT h.choose) (modelEnvT (F := F) TSeed D parse) V () x0 (camp p) extract
  else
    fun _ => .done []

theorem table_witnessAdversaryFirst_factor {I PD : Type} (TSeed : Type)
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
    witnessAdversaryFirst (TT i) (modelEnvT (F := F) TSeed D parse) V () x0 (camp (pd i)) extract =
      factorTableWitnessAdversaryFirst TSeed TT V D parse x0 pd camp extract (pd i) := by
  have hex : ∃ j : I, pd j = pd i := ⟨i, rfl⟩
  unfold factorTableWitnessAdversaryFirst
  rw [dite_cond_eq_true (eq_true hex)]
  exact table_witnessAdversaryFirst_eq_of_samePublicFace TSeed (TT i) (TT hex.choose)
    V D parse x0 (camp (pd i)) extract (hface i hex.choose hex.choose_spec.symm)

end TableIndepFirst

#check @table_witnessAdversaryFirst_eq_of_samePublicFace
#check @table_witnessGameAnyXFirst_iff_of_samePublicFace
#check @factorTableWitnessAdversaryFirst
#check @table_witnessAdversaryFirst_factor
#print axioms table_witnessAdversaryFirst_eq_of_samePublicFace
#print axioms table_witnessGameAnyXFirst_iff_of_samePublicFace
#print axioms table_witnessAdversaryFirst_factor

end AspisWX
end
