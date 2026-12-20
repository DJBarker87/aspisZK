import StopPositions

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

def RecordOf (H : Bytes → Block) (ks : List Bytes) (x claims data : Bytes) (q : Keys)
    (l : List (Fin ks.reverse.length)) (log : Recorded (Refine.history H ks) basisF l) :=
  ∃ s z, l.length ≤ 91 ∧
    parseProof (Refine.history H ks) (script log) x claims s data = some z ∧
    StopsValid basisF (Refine.history H ks) (script log) s ∧
    ScanTest (Refine.history H ks) (absorbed (Refine.history H ks) (script log) 34) s.scan q

theorem source_rows {H : Bytes → Block} {x claims : Bytes} {p : PreparedF5W24}
    {ks pre mid post : List Bytes} {z : Digest} (valid : wireChecks x)
    (order : ks = pre ++ mid ++ post) (prepared : PreparedAt H x p pre)
    (nm : mid.length = 21)
    (finish : ∀ (stops : Stops) (j : Script ks.reverse.length),
      (j .finalBatch 0).pos.val = pre.length →
      (∀ i < 6, (j .finalRounds i).pos.val = pre.length + 3 + 3*i) →
      (List.range' 49 7).foldlM (Sequential.step (history H ks) j x claims stops)
        (value p.state) = some z)
    (pubBytes : Bytes) (len : pubBytes.length = 2037)
    (first : ks.head? = some (header ++ pubBytes ++ slice x 16 32)) :
    ∃ l log, RecordOf H ks x claims pubBytes p.queries l log := by
  obtain ⟨init,tagged,last,rest,s,eq,nt,chain,seg,np,ev⟩ := prepared
  change pre.length = preparedSize s at np
  have size : preparedSize s + 21 ≤ ks.length := by
    rw [order,List.length_append,List.length_append,nm,np]; omega
  obtain ⟨j,pos,_⟩ := make_positions s ks.reverse.length (by simpa using size)
    (fun _ _ => (0,0,[]))
  have save := pos
  obtain ⟨start,early,slots,f,r⟩ := pos
  have head : ks.head? = some init := by rw [order,eq]; rfl
  have rows₁ := chain.steps claims s ks [init] (rest ++ mid ++ post)
    (by simp [order,eq]) j (fun i _ hi => early i hi)
  have rows₂ := seg claims ks (init :: tagged) (mid ++ post) (by simp [order,eq]) j
    (by rw [List.length_cons,nt]; exact slots)
  rw [← np] at f r
  have parsed := parse_rows H x claims ks s j init last p.state z valid head start rows₁ rows₂
    (finish s j f r) pubBytes len (Option.some.inj (head.symm.trans first))


  obtain ⟨l,k,short,same,ok⟩ := recorded_parse (e := basisF) parsed
  exact ⟨l,k,s,z,short,ok,stops_at ev (order.trans (List.append_assoc ..)) save same⟩

#print axioms source_rows
end
end V2.Refine.OnlineProof
