import CampaignBound
import ProviderCapacity

/-! Lightweight definition of `ManySpend.CampaignBound.footprintT`, split off
`AspisManyPaymentFootprint` so arithmetic and multi-payment modules do not pull
in the single-payment `AspisManyPayment*` `.olean` tree. -/
set_option autoImplicit false
namespace ManySpend.CampaignBound

def footprintT (V Pw Np : Nat) (b : HonestCall.Budget) : ℚ :=
  ((bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np + b.calls * 1437 + 1 : Nat) : ℚ)

end ManySpend.CampaignBound
