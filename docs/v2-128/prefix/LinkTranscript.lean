import LinkSteps

noncomputable section
namespace V2.Campaign.Links
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Redirect
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation "B" => V2.Refine.Block
variable {H : Bytes → B} {z : Exchange.Trace} {pub : Bytes} {a b c : B} {ks ls : List Bytes}


theorem prepare {proof : Slice U8} {s p g}
    (valid : wireChecks (bytes proof.val))
    (phases : Fwd8Param.V2.Refine.PrepPhases H H proof s p g ks)
    (first : ks.head? = some (Pin3Wire.pin3Header ++ pub ++ slice (bytes proof.val) 16 32))
    (sub : TraceContains z (value ∘ H) ks) :
    All z pub ks ∧ Known z pub p.state := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨initial,vals,tail,last,y,ood,inactive,one,two,final,st,t₁,t₂,t₃,t₄,t₅,t₆,u,v,
    win,eo,ed,ef,ec,el,_,ps,l27,seedCalls,l30,l31,l32,l33,l34,l35,
    r27,rseed,r30,r31,r32,r33,r34,r35,order⟩ := phases
  obtain ⟨init,tagged,_,rfl,_,chain,_,_,fr⟩ := win
  rw [order,List.cons_append,List.head?_cons,Option.some.injEq] at first
  have base : Linked z pub init := by
    rw [first]
    exact .initial _ (by simp only [slice,List.length_take,List.length_drop,bytes_length,len]; decide)
  rw [order,List.cons_append] at sub ⊢
  have known : Known z pub (H init) := ⟨_,base,sub _ List.mem_cons_self⟩
  have flow : Flow H (H init) p.state
      (tagged ++ (l27 ++ (seedCalls ++ (l30 ++ (l31 ++ (l32 ++ (l33 ++ (l34 ++ l35)))))))) := by
    rw [ps]
    apply (taggedRows chain).thenDo
    obtain ⟨_,_,_,i,j,k,_,_,_,_,_,rfl,rfl⟩ :=
      Fwd8Param.V2.Refine.outside_run H (param_sha H) s _ _ r27
    obtain ⟨rfl,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H rseed
      (Fwd8Param.V2.Refine.reseed_run H H (param_sha H) _ _)
    apply (outside (H := H) (a := last) i j k (fr []).2).thenDo
    apply (seed H _).thenDo
    obtain ⟨_,ev,_⟩ := Fwd8Param.V2.Refine.affine_run H H (param_sha H) _ _
      (short_section len (by decide) (by decide) eo)
    obtain ⟨eq,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H r30 ev
    have h₁ := (Prod.mk.inj eq).2
    subst t₁
    refine Flow.thenDo (advance (framedFlow (by decide) (frame30 _ _ valid eo [])) affine) ?_
    obtain ⟨_,ev,_⟩ := Fwd8Param.V2.Refine.scalar_log H H (param_sha H) _ 31#u8 _
      (short_section len (by decide) (by decide) ed)
    obtain ⟨eq,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H r31 ev
    have h₂ := (Prod.mk.inj eq).2
    subst t₂
    refine Flow.thenDo (ordinary (framedFlow (by decide) (frame31 _ _ valid ed []))) ?_
    obtain ⟨_,ev⟩ := Fwd8Param.V2.Refine.pair_run H H (param_sha H) _ 32#u8 _
      (short_section len (by decide) (by decide) ef)
    obtain ⟨eq,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H r32 ev
    have h₃ := (Prod.mk.inj eq).2
    subst t₃
    refine Flow.thenDo (advance (framedFlow (by decide) (frame32 _ _ valid ef [])) double) ?_
    obtain ⟨_,ev⟩ := Fwd8Param.V2.Refine.pair_run H H (param_sha H) _ 33#u8 _
      (short_section len (by decide) (by decide) ec)
    obtain ⟨eq,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H r33 ev
    have h₄ := (Prod.mk.inj eq).2
    subst t₄
    refine Flow.thenDo (advance (framedFlow (by decide) (frame33 _ _ valid ec [])) double) ?_
    obtain ⟨lt,ff⟩ := final_frame _ _ valid el
    obtain ⟨_,_,scan,ev,_⟩ := Fwd8Param.V2.Refine.query_schedule H H (param_sha H) _ final
      (by rw [lt]; decide)
    obtain ⟨eq,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H r34 ev
    have h₅ := (Prod.mk.inj eq).2
    subst t₅
    refine Flow.thenDo (Flow.thenDo (framedFlow (by decide) (ff [])) (blocks H (scan.val+1) _)) ?_
    obtain ⟨_,ev,_⟩ := Fwd8Param.V2.Refine.scalar_log H H (param_sha H) _ 35#u8
      (Array.to_slice (Std.Array.empty U8)) (by simp)
    obtain ⟨eq,rfl⟩ := Fwd8Param.V2.Refine.Returns.same H r35 ev
    rw [(Prod.mk.inj eq).2]
    exact ordinary (framedFlow (by decide) (frame35 (bytes proof.val) []))
  obtain ⟨rest,fin⟩ := flow known (fun x hx => sub x (List.mem_cons_of_mem _ hx))
  exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ base) (rest x),fin⟩

#print axioms prepare

theorem three {x y w : Bytes} (flow : Flow H a b [x,y,w]) (seen : Known z pub a)
    (sub : TraceContains z (value ∘ H) (x::y::w::ks))
    (rest : Known z pub b → TraceContains z (value ∘ H) ks → All z pub ks) :
    All z pub (x::y::w::ks) := by
  obtain ⟨l,r⟩ := append (ks := [x,y,w]) (ls := ks) sub
  obtain ⟨hl,hb⟩ := flow seen l
  exact join hl (rest hb r)

set_option maxHeartbeats 400000 in
theorem rounds (cert : Bytes) (n i : ℕ) (t : State) (v : V2.Sound.G)
    (known : Known z pub t.state)
    (sub : TraceContains z (value ∘ H) (readFinal H cert n i t v).calls) :
    All z pub (readFinal H cert n i t v).calls := by
  induction n generalizing t i v with
  | zero => simp [All,readFinal]
  | succ n ih =>
    by_cases ok : WellFormed (slice cert (80*i) 80)
    · simp only [readFinal,ok,↓reduceIte] at sub ⊢
      have len := ok.2.1
      rw [List.length_drop] at len
      have flow : Flow H t.state (H (suffix (H (roundKey t i (slice cert (80*i) 80))) 2))
          [roundKey t i (slice cert (80*i) 80), suffix (H (roundKey t i (slice cert (80*i) 80))) 1,
            suffix (H (roundKey t i (slice cert (80*i) 80))) 2] := by
        apply ordinary
        apply single
        intro z pub h
        apply successor h
        all_goals simp only [List.length_append,List.length_cons,List.length_nil,le32,
          Pin3Wire.pin3Header_length,Pin3Wire.header_length]; omega
      refine three flow known sub ?_
      let key := roundKey t i (slice cert (80*i) 80)
      exact ih (i+1) {t with state := H (suffix (H key) 2)}
        (evaluate (slice cert (80*i) 80) v (ordinaryCoin H (H key)))
    · simp only [readFinal,ok,↓reduceIte]; simp [All]

set_option maxHeartbeats 300000 in
theorem finalPart {p msg claim rhs geo cert s w}
    (fin : Fwd8Param.V2.Refine.FinalEvidence H H p msg claim rhs geo cert s w ks)
    (known : Known z pub p.state) (sub : TraceContains z (value ∘ H) ks) : All z pub ks := by
  obtain ⟨data,coin,_,_,_,_,_,_,_,_,calls,_,_⟩ := fin
  rw [calls] at sub ⊢
  let st : State := ⟨p.state,s⟩
  let x := absorbKey st ROW_CLAIMS data.to_slice
  have flow : Flow H p.state (H (suffix (H x) 2)) [x,suffix (H x) 1,suffix (H x) 2] := by
    apply ordinary
    apply single
    intro z pub h
    unfold x absorbKey
    apply successor h
    all_goals simp [Refine.frame,le32,bytes_length,data.property,
      Pin3Wire.pin3Header_length,Pin3Wire.header_length]
  refine three flow known sub ?_
  exact rounds (H := H) (bytes cert.val) 6 0 {st with state := H (suffix (H x) 2)}
    (absG claim + absG rhs * algebraMap V2.Sound.F V2.Sound.G (absF coin))

#print axioms finalPart
end V2.Campaign.Links
