import Priv.P6.Samples

noncomputable section
namespace V2.ZK.Hybrid.Lazy.PrivateDraws
open PMF LinearMap
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
variable {F W A R T : Type} [Field F] [Fintype F] {f : ℕ} [NeZero f]
  (e : Fin f ≃ F) (U : ℕ) [NeZero U]

theorem constant [Fintype A] (p : PMF A) (k l : A → PMF W) {d : ℝ}
    (h : ∀ x, Close (k x) (l x) d) : Close (p.bind k) (p.bind l) d := by
  apply (mixture p k l (fun _ => d) h).mono
  rw [avg,← Finset.sum_mul,mass,one_mul]

def fixture (fail next : PMF W) :=
  (uniformOfFintype (Fin U)).bind fun i => if i = 0 then fail else next

theorem fixtureLaw (fail next : PMF W) : Close (fixture U fail next) next (1 / U) := by
  have h := mixture (uniformOfFintype (Fin U)) (fun i => if i = 0 then fail else next)
    (fun _ => next) (fun i => if i = 0 then 1 else 0)
    (fun i => by split; exact Close.one _ _; exact Close.same _)
  rw [bind_const] at h
  apply h.mono
  simp [avg,mul_ite,uniformOfFintype_apply,one_div]

def stage (fail : PMF W) (k : V M 8250 → V F 3072 → PMF W) :=
  fixture U fail (fixture U fail (fixture U fail (
    vector (limited baseEquiv (2^31) 16) 21345 fail fun _ =>
    vector (limited baseEquiv (2^31) 16) 8250 fail fun x =>
    vector (twice e U) 3072 fail (k x))))

def charge (U f : ℕ) : ℝ := 3 / U + 29595 / 2^496 + 3072 * rejected U f ^ 2

theorem stageLaw (fail : PMF W) (k : V M 8250 → V F 3072 → PMF W) :
    Close (stage e U fail k) ((uniformOfFintype (V M 8250)).bind fun x =>
      (uniformOfFintype (V F 3072)).bind (k x)) (charge U f) := by
  have eq : limited e U 1 = sample e U := by
    rw [limited]
    conv => rhs; rw [← PMF.bind_pure (sample e U)]
    apply congrArg (PMF.bind _)
    funext x
    cases x <;> rfl
  have h : Close (twice e U) ((uniformOfFintype F).map some) (rejected U f^2) := by
    have z := close (U := U) e 2
    rw [limited,eq] at z
    exact z
  unfold stage
  have legacy := baseLaw 21345 fail (fun _ =>
    vector (limited baseEquiv (2^31) 16) 8250 fail fun x =>
    vector (twice e U) 3072 fail (k x))
  rw [bind_const] at legacy
  refine ((fixtureLaw _ _ _).trans ((fixtureLaw _ _ _).trans ((fixtureLaw _ _ _).trans
    (legacy.trans ((baseLaw _ _ _).trans (constant _ _ _ fun x =>
    vectorLaw _ h 3072 fail (k x))))))).mono ?_
  unfold charge
  push_cast
  generalize (2:ℝ)^496 = r
  exact le_of_eq (by ring)

def take : V F 3072 →ₗ[F] (V F 2378 × V F 280) :=
  (LinearMap.pi fun i : Fin 2378 =>
    (LinearMap.proj (⟨i.val,by omega⟩ : Fin 3072) : V F 3072 →ₗ[F] F)).prod
  (LinearMap.pi fun i : Fin 280 =>
    LinearMap.proj (⟨2378+i.val,by omega⟩ : Fin 3072))

structure Projection (P : Public M F) where
  project : (V F 2378 × V F 280) →ₗ[F] Balanced P
  fixes : ∀ y : Balanced P, project y.val = y

def coins {P : Public M F} (a : Projection P) : V F 3072 →ₗ[F] Balanced P :=
  a.project.comp take

theorem coinsLaw {P : Public M F} (a : Projection P) :
    (uniformOfFintype (V F 3072)).map (coins a) = uniformOfFintype (Balanced P) := by
  apply linear_uniform
  intro y
  let x : V F 3072 := fun i => if h : i.val < 2378 then y.val.1 ⟨_,h⟩ else
    if h' : i.val - 2378 < 280 then y.val.2 ⟨_,h'⟩ else 0
  have eq : take x = y.val := by
    apply Prod.ext <;> funext i <;> simp [take,x,i.isLt]
  refine ⟨x,?_⟩
  rw [coins,LinearMap.comp_apply,eq]
  exact a.fixes y

#print axioms constant
#print axioms fixtureLaw
#print axioms stageLaw
#print axioms coinsLaw
end V2.ZK.Hybrid.Lazy.PrivateDraws
