import StopRuns

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

theorem at_head {l : List Bytes} {k : Bytes} {n : ℕ} (h : l.head? = some k)
    (pre post : List Bytes) (len : pre.length = n) : RequestAt (pre ++ (l ++ post)) n k := by
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons,Option.some.injEq] at h
    exact ⟨pre,l ++ post,by rw [h]; rfl,len⟩

def PreparedAt (H : Bytes → Block) (x : Bytes) (p : PreparedF5W24) (ks : List Bytes) :=
  ∃ init tagged last rest stops,
    ks = (init :: tagged) ++ rest ∧ tagged.length = 81 ∧
    TaggedChain H x 0 27 (H init) last tagged ∧
    Segment H x stops last p.state rest (windows stops) ∧
    ks.length = 156 + width27 stops + width34 stops ∧ StopEvidence H ks stops p.queries

set_option maxRecDepth 4096 in
theorem prepare_at {H : Bytes → Block} (h : SHA H) {b s p g ks}
    (valid : wireChecks (bytes b.val)) (phases : PrepPhases H b s p g ks) :
    PreparedAt H (bytes b.val) p ks := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨initial,vals,tail,last,seed,ood,inactive,first,second,final,st,t₁,t₂,t₃,t₄,t₅,t₆,u,v,
    win,eo,ed,ef,ec,el,ea,ps,l27,seedCalls,l30,l31,l32,l33,l34,l35,
    r27,rseed,r30,r31,r32,r33,r34,r35,order⟩ := phases
  obtain ⟨init,tagged,_,rfl,size,chain,_,_,fr⟩ := win
  obtain ⟨out,o,k27,h27,retry⟩ := outside_row h s last (fun c => (fr c).2) r27 rseed
  obtain ⟨lt,ff⟩ := final_frame _ _ valid el
  obtain ⟨scan,q,k34,h34,scanOk⟩ := scan_row h (by rw [lt]; decide) ff r34
  let stops : Stops := ⟨out,scan⟩
  have a := one_affine h stops (short_section len (by decide) (by decide) eo) (frame30 _ _ valid eo) r30
  have d := one_short h stops 31#u8 (by decide) (short_section len (by decide) (by decide) ed)
    (frame31 _ _ valid ed) r31
  have f := one_pair_row h stops 32#u8 (by decide) (short_section len (by decide) (by decide) ef)
    (frame32 _ _ valid ef) r32
  have c := one_pair_row h stops 33#u8 (by decide) (short_section len (by decide) (by decide) ec)
    (frame33 _ _ valid ec) r33
  have z := one_short h stops 35#u8 (by decide) (by simp) (frame35 (bytes b.val)) r35
  have u27 := o scan
  have u34 := q out
  have all := u27.cons (a.cons (d.cons (f.cons (c.cons (u34.cons z.last)))))
  rw [← List.append_assoc l27 seedCalls] at order
  refine ⟨init,tagged,last,_,stops,order,size,chain,by rw [ps]; exact all,?_,?_⟩
  · rw [order,List.length_append,List.length_cons,size,List.length_append,u27.1]
    simp only [List.length_append,a.1,d.1,f.1,c.1,u34.1,z.1,stops]
    omega
  intro post
  rw [order]
  refine ⟨k27,k34,?_,?_,retry _ ?_,scanOk _ ?_⟩
  · simpa only [List.append_assoc] using at_head h27 (init::tagged)
      (seedCalls ++ l30 ++ l31 ++ l32 ++ l33 ++ l34 ++ l35 ++ post) (n := 82)
      (by rw [List.length_cons,size])
  · simpa only [List.append_assoc] using at_head h34
      ((init::tagged) ++ (l27 ++ seedCalls) ++ l30 ++ l31 ++ l32 ++ l33) (l35 ++ post)
      (n := 82 + width27 stops + 71) (by
        rw [List.length_append,List.length_append,List.length_append,List.length_append,
          List.length_append,u27.1,List.length_cons,size,a.1,d.1,f.1,c.1])
  · intro key hk; simp [hk]
  · intro key hk; simp [hk]

#print axioms at_head
#print axioms prepare_at
end
end V2.Refine.OnlineProof
