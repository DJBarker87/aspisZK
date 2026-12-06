import PublicSimAdapter

noncomputable section
namespace ManySpend.PublicProvider
open V1Close ManySpend.PublicSampler PVSim.Causal
set_option autoImplicit false

/-- Pure record equality. The only changing fields are the public input,
variant, availability and history; the nonce store is fixed identically. -/
theorem view_binding {C D : Type} (s : CallInputs21 C D) (st : WalletStore)
    (x : AspisRR.Public) (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (publicInput_eq : s.publicInput = x) (history : s.history = st.history)
    (hv : s.variant = variant x) (ha : ∀ k, (s.data k).available = available x st k) :
    pubView s st.nonces = adapterView variant available x st := by
  simp only [pubView,adapterView,publicInput_eq,history,hv,funext ha]

end ManySpend.PublicProvider
end
#print axioms ManySpend.PublicProvider.view_binding
