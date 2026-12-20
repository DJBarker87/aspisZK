import E2EPortHL5NightVmRefreshPass

set_option autoImplicit false
namespace AspisE2E.PortH.L5.Night.VmRefresh

variable {count : Nat} {features : Features} {caller : List (Fin count)}
    {metadata : List Handles} {payer target system : InfoView count}

/-- Create refreshes the payer first. Assign refreshes only the target.
Both calls pass the target in the second wrapper slot. -/
def initWritable (create : Bool) (payer target : InfoView count) : List (Fin count) :=
  if create then [payer.index, target.index] else [target.index]

private theorem target_update
    (apart : payer.index ≠ target.index) {t : Translation count}
    (ok : translateWritable features caller metadata [payer, target, system] target.index = some t) :
    t.update = ⟨target.handles, target.index, features.mapped⟩ := by
  have found : [payer, target, system].findIdx? (fun v => v.index == target.index) = some 1 := by
    simp [List.findIdx?_cons, apart]
  unfold translateWritable at ok
  rw [found] at ok
  cases a : caller.idxOf? target.index with
  | none => simp [a] at ok
  | some i =>
    cases b : metadata[i]? with
    | none => simp [a, b] at ok
    | some expected =>
      simp [a, b] at ok
      rw [← ok.2]

theorem read_init_target (loaded : Fin count → Account) (initial : Memory count)
    (apart : payer.index ≠ target.index) (create : Bool) {pass : List (Translation count)}
    (ok : translatedPass features caller metadata [payer, target, system]
      (initWritable create payer target) = some pass) :
    (runPass loaded initial (pass.map Translation.update)).copy loaded target.handles =
      loaded target.index := by
  cases ht : translateWritable features caller metadata [payer, target, system] target.index with
  | none =>
    cases create <;> simp [initWritable, translatedPass, List.mapM_cons, ht] at ok
  | some t =>
    have u := target_update apart ht
    cases create with
    | false =>
      simp [initWritable, translatedPass, List.mapM_cons, ht] at ok
      subst pass
      simp only [List.map_cons, List.map_nil, u]
      have one : runPass loaded initial [⟨target.handles, target.index, features.mapped⟩] =
          Update.apply loaded initial ⟨target.handles, target.index, features.mapped⟩ := by
        generalize features.mapped = mapped
        cases mapped <;> rfl
      rw [one]
      exact Update.copy_destination loaded initial ⟨target.handles, target.index, features.mapped⟩
    | true =>
      cases hp : translateWritable features caller metadata [payer, target, system] payer.index with
      | none => simp [initWritable, translatedPass, List.mapM_cons, hp] at ok
      | some p =>
        simp [initWritable, translatedPass, List.mapM_cons, hp, ht] at ok
        subst pass
        simp only [List.map_cons, List.map_nil, u]
        have same : p.update.directMapped = features.mapped := by
          unfold translateWritable at hp
          have first : [payer, target, system].findIdx? (fun v => v.index == payer.index) = some 0 := by
            simp [List.findIdx?_cons]
          rw [first] at hp
          cases a : caller.idxOf? payer.index with
          | none => simp [a] at hp
          | some i =>
            cases b : metadata[i]? with
            | none => simp [a, b] at hp
            | some expected =>
              simp [a, b] at hp
              rw [← hp.2]
        have pe : p.update = ⟨p.update.destination, p.update.source, features.mapped⟩ := by rw [← same]
        rw [pe, native_pair_replay]
        exact Update.copy_destination loaded _ ⟨target.handles, target.index, features.mapped⟩

#print axioms read_init_target
end AspisE2E.PortH.L5.Night.VmRefresh
