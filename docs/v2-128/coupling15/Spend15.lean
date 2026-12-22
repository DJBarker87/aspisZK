import Correspondence15
noncomputable section
namespace V2.Coupling.Fifteen.Pool
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine Settlement History Fourteen
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open V2.Campaign.Meter
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 750000

theorem collect {α : Type} {prog : Program α} {ps r}
    (run : Executes prog ps r) :
    ∀ a, r = .ok a → ∃ rs, Trail prog rs (some a) ∧ supplied rs ∧ History.requests rs = ps := by
  induction run with
  | abort | error => intro a h; simp at h
  | silent => rintro a rfl; exact ⟨[],.silent _,by simp [supplied],rfl⟩
  | @digest p d b call read =>
    rintro a h
    cases Result.ok_injective h
    refine ⟨_,.hash p b,?_,rfl⟩
    simp only [supplied,List.forall_mem_singleton]
    right
    rw [AspisV2.r1_pool_adapter_w24.sol_hash,call,bind_ok,read]
  | seq _ _ first next =>
    intro a h
    obtain ⟨l,t,u,v⟩ := first _ rfl
    obtain ⟨k,x,y,z⟩ := next a h
    exact ⟨_,.seq t x,List.forall_mem_append.mpr ⟨u,y⟩,by rw [← v,← z,History.requests,List.map_append]; rfl⟩
  | done _ ih =>
    rintro a h
    cases Result.ok_injective h
    obtain ⟨l,t,u,v⟩ := ih _ rfl
    exact ⟨_,.done t,u,v⟩
  | cont _ _ first next =>
    intro a h
    obtain ⟨l,t,u,v⟩ := first _ rfl
    obtain ⟨k,x,y,z⟩ := next a h
    exact ⟨_,.cont t x,List.forall_mem_append.mpr ⟨u,y⟩,by rw [← v,← z,History.requests,List.map_append]; rfl⟩

variable (H : MultiRho3.Hash) (sha : SHA (block ∘ H)) (spec : agrees H)
variable {p sys : PK} {v : Vault} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  {rb : PoolRefBytes24} {s t : Funds5P.State} {q : Query}

include sha in
theorem accepted (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (step : processAtW24 p v cb cl s t (.spend q)) :
    ∃ c l, Compose.Invoked q c ∧ Trail (program (inner c)) l (some (.Ok ())) ∧
      supplied l ∧ keysOf l = Settlement.keys H (inner c) := by
  have funds := funds_pin5_w24 sdk (.root step (.nil _))
  obtain ⟨c,h,hit⟩ := Compose.invoked_of_accepted (funds.authorisation q (.head _))
  have eq : Settlement.actual (inner c) = .ok (.Ok ()) := hit
  obtain ⟨ps,run,val⟩ := (hostCalls H (inner c) sha (eq ▸ ok_not_div) _).mpr rfl
  obtain ⟨l,a,b,d⟩ := collect run _ eq
  exact ⟨c,l,h,a,b,by rw [← val,← d]; rfl⟩
#print axioms collect
#print axioms accepted
end V2.Coupling.Fifteen.Pool
