import AspisRRBlitzAllFinal

/-! Map only the call-free reduction's submissions. The source provider,
campaign, publications, journals and observations retain their original types. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzBoundary
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge
open AspisRR.RealAssembleFinal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
variable {P P' Q A Public W : Type}

def mapProg (f : P → P') : CProg P Q A → CProg P' Q A
  | .stop => .stop
  | .ask g q next => .ask g q (fun a => mapProg f (next a))
  | .submit p next => .submit (f p) (fun b => mapProg f (next b))

def mapEntry (f : P → P') : CEntry P Q A → CEntry P' Q A
  | .read g q a => .read g q a
  | .submitted p b => .submitted (f p) b

@[simp] theorem mapProg_id (p : CProg P Q A) : mapProg id p = p := by
  induction p with
  | stop => rfl
  | ask g q next ih => simp only [mapProg]; congr 1; funext a; exact ih a
  | submit p next ih => simp only [mapProg, id_eq]; congr 1; funext b; exact ih b

/-- Verdict continuations are retained, including all earlier dependence on the
full publications seen by the original campaign. No inverse of f is used. -/
theorem run_map (f : P → P') (v : P → Program Q A Bool) (v' : P' → Program Q A Bool)
    (hv : ∀ p, v p = v' (f p)) (H : Q → A) (p : CProg P Q A) :
    (mapProg f p).run v' H = (p.run v H).map (mapEntry f) := by
  induction p with
  | stop => rfl
  | ask g q next ih => simp only [mapProg, CProg.run, List.map_cons, mapEntry, ih]
  | submit p next ih =>
    simp only [mapProg, CProg.run, hv, List.map_append, List.map_cons, List.map_map, ih, Function.comp_def, mapEntry]

@[simp] theorem table_map (f : P → P') (l : List (CEntry P Q A)) :
    ctable (l.map (mapEntry f)) = ctable l := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simp only [List.map_cons, mapEntry, ctable_cons_read, ctable_cons_sub, ih]

@[simp] theorem seg_map (f : P → P') (g : CSeg) (l : List (CEntry P Q A)) :
    segCount g (l.map (mapEntry f)) = segCount g l := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simp [segCount, mapEntry, ih]

@[simp] theorem sub_map (f : P → P') (l : List (CEntry P Q A)) :
    subCount (l.map (mapEntry f)) = subCount l := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> simp [subCount, mapEntry, ih]

/-- Failure transports in both directions, despite arbitrary non-injectivity. -/
theorem fail_map (f : P → P') (stmt : P' → Public) (rel : Public → W → Prop)
    (ext : List (Q × A) → P' → Option W) (l : List (CEntry P Q A)) :
    CFail (fun p => stmt (f p)) rel (fun t p => ext t (f p)) l ↔
      CFail stmt rel ext (l.map (mapEntry f)) := by
  constructor
  · rintro ⟨n,p,hp,hf⟩
    refine ⟨n,f p,?_,?_⟩
    · simpa only [List.getElem?_map, hp, Option.map_some, mapEntry]
    · simpa only [← List.map_take, table_map] using hf
  · rintro ⟨n,p,hp,hf⟩
    rw [List.getElem?_map] at hp
    cases he : l[n]? with
    | none => simp [he] at hp
    | some e =>
      cases e with
      | read g q a => simp [he, mapEntry] at hp
      | submitted p' b =>
        simp only [he, Option.map_some, mapEntry, Option.some.injEq, CEntry.submitted.injEq] at hp
        obtain ⟨rfl,rfl⟩ := hp
        exact ⟨n,p',he,by simpa only [← List.map_take, table_map] using hf⟩

abbrev extPub (toIn : P → Input) (D : Decoder) (c : Coins) :=
  fun (t : List (Bytes × State)) (p : P) => extF D c t (toIn p)

/-- Same model input implies the entire verifier program is equal. -/
theorem verify_fiber (toIn : P → Input) (D : Decoder) (v : P → Program Bytes State Bool)
    (hv : ∀ p, v p = verifyI D (toIn p)) (p q : P) (h : toIn p = toIn q) : v p = v q := by
  rw [hv, hv, h]

/-- Any richer publication, including P × Nat, uses only composition of maps. -/
theorem projection_verify {R : Type} (project : R → P) (toIn : P → Input)
    (D : Decoder) (v : R → Program Bytes State Bool)
    (hv : ∀ r, v r = verifyI D (toIn (project r))) :
    ∀ r, v r = verifyI D ((toIn ∘ project) r) := hv

#check @run_map
#print axioms run_map
#check @fail_map
#print axioms fail_map
#check @verify_fiber
#print axioms verify_fiber
#check @projection_verify
#print axioms projection_verify
end AspisRR.BlitzBoundary
end
