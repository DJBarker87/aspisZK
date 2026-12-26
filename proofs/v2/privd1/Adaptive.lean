import privd1.Campaign

noncomputable section
namespace V2Model.PrivD1
open D1Route Redirect3 FG V2.Redirect2 V2.ZK3
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Sound.RO V2.Sound.RO.Exchange V2.MultiRho3 V2.SimSound3 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h n r k : ℕ} {I V : Type}

/-- A predicate on the recorded requests, newest first. Check each
continuation after the disclosure and the proof result have arrived. -/
def every (P : List I → Prop) (reply : I → Disclosure) :
    {u v : ℕ} → Dialogue I V u v → List I → Prop
  | _,_,.done _,qs => P qs
  | _,_,.ask _ cont,qs => ∀ y, every P reply (cont y) qs
  | _,_,.pay i cont,qs => ∀ y, every P reply (cont (reply i) y) (i :: qs)

local notation "E" => v2EquivF_comp
variable (family : I → PublicPayment) (reply : I → Disclosure)
  (P : List I → Prop) (c : Dialogue I V n r) (tr : Trace) (qs : List I)
  (out : Live.CampaignOut I V)

theorem realRequests (w : Live.HonestData family)
    (H : Bytes → Digest) (seeds : Fin n → Digest)
    (ok : every P reply c qs)
    (mem : out ∈ (executeWith traceOrder E H
      (calls family w (record (compile reply c) tr qs)) seeds).support) :
    P out.2.1 := by
  induction c generalizing tr qs with
  | done v =>
    rw [every] at ok
    simp only [Redirect3.compile,V2.SimSound3.record,calls,client,instantiate,executeWith,PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    exact ok
  | ask b f ih =>
    rw [every] at ok
    simp only [Redirect3.compile,V2.SimSound3.record,calls,client,instantiate,executeWith] at mem
    exact ih (H b) ((b,H b)::tr) qs seeds (ok _) mem
  | pay i f ih =>
    rw [every] at ok
    simp only [Redirect3.compile,V2.SimSound3.record,calls,client,instantiate,executeWith] at mem
    exact ih (reply i) _ tr (i::qs) (Fin.tail seeds) (ok _) mem

theorem simRequests (store : Bytes → Option Digest) (ok : every P reply c qs)
    (mem : out ∈ (interact E family (record (compile reply c) tr qs) store).support) :
    P out.2.1 := by
  induction c generalizing tr qs store with
  | done v =>
    rw [every] at ok
    simp only [Redirect3.compile,V2.SimSound3.record,interact,PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    exact ok
  | ask b f ih =>
    rw [every] at ok
    simp only [Redirect3.compile,V2.SimSound3.record,interact] at mem
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
    exact ih ((store b).getD z) _ qs _ (ok _) hz
  | pay i f ih =>
    rw [every] at ok
    simp only [Redirect3.compile,V2.SimSound3.record,interact] at mem
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
    exact ih (reply i) _ tr (i::qs) _ (ok _) hz

variable (g : Redirect3.Game d1 I V h n r k) (W : D1Route.Wallet g)
  (x : Keys h) (hx : good g W x)

/-- An adaptive client may interleave unrelated spends. For a chain
subsequence, the chosen child must select an enabled parent output. -/
def followsOutput (j i : I) :=
  ∃ b, (g.spend x j).path = .output (g.spend x i).path (g.spend x i).key b ∧
    (b = true → (g.wallet x i).data.transfer = true)

def feeds (s : I → Salts) (j i : I) :=
  (s j).input = (s i).change ∨ some (s j).input = (s i).recipient

/-- The selector may read the whole request list. The premise checks
only paths and transfer flags, without referring to any witness salts. -/
theorem adaptiveChain (select : List I → List I)
    (ok : every (fun l => (select l).IsChain (followsOutput g x))
      (answer g x) (g.strategy (g.initialView x)) [])
    (mem : out ∈ (dist g W x hx).support ∨ out ∈ (Pin.simulated g x).support) :
    (select out.2.1).IsChain (feeds (cells g W x hx)) := by
  have links : (select out.2.1).IsChain (followsOutput g x) := by
    rcases mem with real|sim
    · obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp real
      exact realRequests _ _ _ _ [] [] out (W.data x hx) _ z.2 ok hz
    · exact simRequests (g.wallet x) _ _ _ [] [] out start ok sim
  apply links.imp
  intro j i e
  obtain ⟨b,hop,on⟩ := e
  have eq := nextInput g W x hx i j b hop on
  cases b
  · exact .inl (Option.some.inj eq)
  · exact .inr eq

#print axioms realRequests
#print axioms simRequests
#print axioms adaptiveChain
end V2Model.PrivD1
