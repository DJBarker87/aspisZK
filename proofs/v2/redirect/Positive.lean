import Support

noncomputable section
namespace V2.Redirect
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Hybrid V2.ZK.Hybrid.Lazy
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Deferred
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "E" => V2.Cost2.v2EquivF_comp

open V2.ZK.Campaign.Seeded V2.SimSound
variable {I : Type} {a n r : ℕ} (family : I → PublicPayment)
    (w : V2.Campaign.HonestData family)

def reads (I : Type) : (ks : List Bytes) → Client I Unit 0 ks.length
  | [] => .done (PMF.pure ())
  | k :: ks => .ask k fun _ => reads I ks

def requests (i : I) (ks : List Bytes) : (n : ℕ) → Client I Unit n ks.length
  | 0 => reads I ks
  | j+1 => .pay i fun _ => requests i ks j

def logOf (H : Bytes → Digest) (ks : List Bytes) : Exchange.Trace :=
  ks.reverse.map (fun k => (k,H k))

local notation "plan" => instantiate (statement ∘ family) w
private theorem readSupport (ks : List Bytes) (qs : List I) (tr : Exchange.Trace) (h : CacheAt a) :
    (logOf h.base ks ++ tr, qs, ()) ∈
      (Secret.real [] (compile E (plan (Wire.client (V2.SimSound.record (reads I ks) tr qs)))) h).support := by
  induction ks generalizing a tr with
  | nil =>
    simp only [reads, V2.SimSound.record, Wire.client, instantiate, Online.compile, Secret.real,
      logOf, List.reverse_nil, List.map_nil, List.nil_append, PMF.pure_map, PMF.support_pure]
    rfl
  | cons k ks ih =>
    rw [reads, V2.SimSound.record, Wire.client, instantiate, askSupport]
    simpa only [logOf, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, add] using ih ((k,h.base k)::tr) (add h k)

private def possible {A : Type} (h : CacheAt a) (t : Online.Calls A n r) (x : A) :=
  x ∈ (Secret.real [] (Online.compile E t) h).support

private theorem payPossible {A : Type} (h : CacheAt a) (c : Online.Request)
    (t : Outcome → Online.Calls A n r) (x : A)
    (ok : ∀ b (f : CacheAt b), f.base = h.base → ∀ o, possible f (t o) x) :
    possible h (.pay c t) x := paySupport h c t x ok

private theorem reqSupport (ks : List Bytes) (i : I) (qs : List I) (h : CacheAt a) (m : ℕ) :
    possible h (plan (Wire.client (V2.SimSound.record (requests i ks m) [] qs)))
      (logOf h.base ks, List.replicate m i ++ qs, ()) := by
  induction m generalizing a qs with
  | zero =>
    simpa only [possible, requests, List.replicate_zero, List.nil_append, List.append_nil] using
      readSupport family w ks qs [] h
  | succ m ih =>
    rw [requests, V2.SimSound.record, Wire.client, instantiate]
    apply payPossible
    intro b f eq o
    simpa only [List.replicate_succ', List.append_assoc, List.cons_append,
      List.nil_append, eq] using ih (i::qs) f

private theorem tableSupport (H : Bytes → Digest) (t : Client I Unit n r)
    (x : Exchange.Trace × List I × Unit)
    (hx : x ∈ (Secret.real [] (compile E (plan (Wire.client (V2.SimSound.record t [] []))))
      (emptyHistory H)).support) :
    x ∈ (Wire.real E family w (V2.SimSound.record t [] [])).support := by
  let R := Wire.domain E family w (V2.SimSound.record t [] [])
  let v : Table R := fun k => H k.val
  unfold Wire.real Online.campaign Online.actual
  rw [mem_support_bind_iff]
  refine ⟨v, allSupport v, ?_⟩
  have eq : agree R (emptyHistory (V2.ZK.Campaign.Deferred.oracle R start v)) (emptyHistory H) := by
    refine ⟨rfl, fun j => Fin.elim0 j, ?_⟩
    intro k hk
    change V2.ZK.Campaign.Deferred.oracle R start v k = H k
    simp only [V2.ZK.Campaign.Deferred.oracle, start, Option.getD_none, dite_eq_left hk]
    rfl
  rw [localReal R (Online.compile E (plan (Wire.client (V2.SimSound.record t [] [])))) _ _ eq (fun _ h => Finset.mem_union_right _ h)]
  exact hx

theorem positive (ks : List Bytes) (i : I) (m : ℕ) (H : Bytes → Digest)
    (P : V2.Campaign.View I → Prop) (ok : P (logOf H ks, List.replicate m i)) :
    0 < V2.Campaign.mass (V2.Campaign.realView family (requests i ks m) w) P := by
  have hx := reqSupport family w ks i [] (emptyHistory H) m
  rw [List.append_nil] at hx
  have hy := tableSupport family w H (requests i ks m) _ hx
  unfold V2.Campaign.mass V2.Campaign.realView yes
  apply ENNReal.toReal_pos _ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
  refine ⟨(logOf H ks, List.replicate m i), ?_, by simp [ok]⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨_,hy,rfl⟩

#print axioms positive
end V2.Redirect
