import AspisPrivacyCertificate63_65af

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Native coin-to-read attachment. Opening constructors retain their source
entry and force the exact nonce or salt-seed role. -/
inductive CoinReadOrigin65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    Bytes → State → CoinCoord50 → Prop
  | prelude {a w cn} (source : PreludeCoinRead65 H s store a w cn) : CoinReadOrigin65 H s store a w cn
  | salt (e : SourceEntry36s H s store) (range : e.attempt < 8)
      (tree : TreeFlavour36s) (j : Nat) (bound : j < 2^32) (i : Fin 16)
      (fill : secretFill65 (s.data e.attempt).coins (s.data e.attempt).available = some i) :
      CoinReadOrigin65 H s store (preludePointFrame36s (PreludePoint36s.salt e tree j bound)).address
        e.entry.sec.saltSeed (⟨e.attempt,range⟩,.saltSeed i)
  | binding (e : SourceEntry36s H s store) (range : e.attempt < 8) :
      CoinReadOrigin65 H s store (preludePointFrame36s (PreludePoint36s.poolBinding e)).address
        e.entry.sec.nonce (⟨e.attempt,range⟩,.nonce)

theorem coin_read_live65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (a : Bytes) (w : State) (cn : CoinCoord50)
    (source_added : CoinReadOrigin65 H s store a w cn) : LiveCoinValue65 H s store w cn := by
  cases source_added with
  | prelude source => exact prelude_coin_live65 H s store a w cn source
  | salt e range tree j bound i fill =>
    exact ⟨e.target,e.entry.sec,e.reached,e.entry.secrets,fill,rfl⟩
  | binding e range => exact ⟨e.target,e.entry.sec,e.reached,e.entry.secrets,rfl⟩

theorem coin_read_coordinate65 {C D : Type} (H : Hash) (s0 : CallInputs21 C D) (store : Store)
    (u : J57 → State) (a : Bytes) (w : State) (cn : CoinCoord50)
    (source_added : CoinReadOrigin65 H (withCoins50 s0 (jointCoins62 u)) store a w cn) :
    u (.inr cn) = w :=
  live_coin_coordinate65 H s0 store u w cn (coin_read_live65 H _ store a w cn source_added)

#print axioms coin_read_live65
#print axioms coin_read_coordinate65
end PTOP.AspisPrivacyCertificate62
