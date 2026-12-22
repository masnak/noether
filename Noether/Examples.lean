import Noether.Basic

/-!
# Noether の定理の応用

1. 並進不変性 `L (x + s • a, v) = L (x, v)` ⇒ 運動量の成分 `∂L/∂q̇ · a` の保存。
2. 生成子 `A` をもつ線形写像の 1 パラメータ族 `φ s`（例：回転）のもとでの不変性
   ⇒ `∂L/∂q̇ · (A q)` の保存（回転の場合は角運動量）。
3. 内積空間における具体的な粒子の Lagrangian `L (x, v) = m/2 ‖v‖² - V x`：
   `∂L/∂q̇ · w = m ⟪v, w⟫` なので、保存量は `m ⟪q̇, a⟫` と `m ⟪q̇, A q⟫` になる。
   自由粒子では速度そのものが一定である。
4. 時間並進不変性（`L` が `t` に依存しない）⇒ エネルギー `E = ∂L/∂q̇ · q̇ - L` の保存。
-/

noncomputable section

namespace Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `s ↦ L (γ s)` が定数で、`γ` の `0` における速度が `w` なら、`DL (γ 0) w = 0`。 -/
theorem fderiv_apply_eq_zero_of_const {L : E × E → ℝ} {p : E × E} (hL : DifferentiableAt ℝ L p)
    {γ : ℝ → E × E} {w : E × E} (hγ : HasDerivAt γ w 0) (hγ0 : γ 0 = p)
    (hconst : ∀ s, L (γ s) = L p) : fderiv ℝ L p w = 0 := by
  have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hfun : (L ∘ γ) = fun _ ↦ L p := funext hconst
  rw [hfun] at h
  exact h.unique (hasDerivAt_const 0 _)

/-! ## 1. 並進と運動量 -/

/-- すべての並進 `x ↦ x + s • a` のもとで不変なら、定ベクトル場 `a` は無限小対称性である。 -/
theorem isInfinitesimalSymmetry_translation {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) :
    IsInfinitesimalSymmetry L (fun _ ↦ a) := by
  refine ⟨differentiable_const a, fun x v ↦ ?_⟩
  have hpath : HasDerivAt (fun s : ℝ ↦ (x + s • a, v)) (a, 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    exact h1.prodMk (hasDerivAt_const 0 v)
  have h0 := fderiv_apply_eq_zero_of_const (hL (x, v)) hpath (by simp) (fun s ↦ hinv s x v)
  rw [fderiv_apply_eq_dLdq_add_dLdv, map_zero, add_zero] at h0
  simp [h0]

/-- **運動量保存則。** `L` が `a` 方向の並進で不変なら、
運動量の成分 `p · a = ∂L/∂q̇ (q, q̇) · a` は保存される。 -/
theorem momentum_conservation {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) {q : ℝ → E} (hEL : IsELSolution L q)
    (t₁ t₂ : ℝ) :
    dLdv L (q t₁) (deriv q t₁) a = dLdv L (q t₂) (deriv q t₂) a :=
  noether hEL (isInfinitesimalSymmetry_translation hL a hinv) t₁ t₂

/-! ## 2. 線形写像の 1 パラメータ族（例：回転） -/

/-- `φ : ℝ → (E →L[ℝ] E)` を、`φ 0 = id` かつ `d/ds φ s |_{s=0} = A` を満たす線形写像の族とする。
すべての `s` で `L (φ s x, φ s v) = L (x, v)` なら
（変換は速度にはその微分で作用し、それは `φ s` 自身である）、生成子 `A` は無限小対称性である。 -/
theorem isInfinitesimalSymmetry_of_linear_family {L : E × E → ℝ} (hL : Differentiable ℝ L)
    (φ : ℝ → E →L[ℝ] E) (A : E →L[ℝ] E) (hφ0 : φ 0 = ContinuousLinearMap.id ℝ E)
    (hφ : HasDerivAt φ A 0) (hinv : ∀ (s : ℝ) x v, L (φ s x, φ s v) = L (x, v)) :
    IsInfinitesimalSymmetry L A := by
  refine ⟨A.differentiable, fun x v ↦ ?_⟩
  have hx : ∀ y : E, HasDerivAt (fun s ↦ φ s y) (A y) 0 := fun y ↦ by
    simpa using hφ.clm_apply (hasDerivAt_const (0 : ℝ) y)
  have h0 := fderiv_apply_eq_zero_of_const (hL (x, v)) ((hx x).prodMk (hx v))
    (by simp [hφ0]) (fun s ↦ hinv s x v)
  rw [fderiv_apply_eq_dLdq_add_dLdv] at h0
  simpa [ContinuousLinearMap.fderiv] using h0

/-- **線形対称性の Noether チャージの保存**（`φ s` が回転なら角運動量）：
`∂L/∂q̇ (q, q̇) · (A q)` は保存される。 -/
theorem linear_symmetry_conservation {L : E × E → ℝ} (hL : Differentiable ℝ L)
    (φ : ℝ → E →L[ℝ] E) (A : E →L[ℝ] E) (hφ0 : φ 0 = ContinuousLinearMap.id ℝ E)
    (hφ : HasDerivAt φ A 0) (hinv : ∀ (s : ℝ) x v, L (φ s x, φ s v) = L (x, v))
    {q : ℝ → E} (hEL : IsELSolution L q) (t₁ t₂ : ℝ) :
    dLdv L (q t₁) (deriv q t₁) (A (q t₁)) = dLdv L (q t₂) (deriv q t₂) (A (q t₂)) :=
  noether hEL (isInfinitesimalSymmetry_of_linear_family hL φ A hφ0 hφ hinv) t₁ t₂

/-! ## 3. ポテンシャル中の粒子 -/

section Particle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `L (x, v) = m/2 ‖v‖² - V x`。 -/
def particleLagrangian (m : ℝ) (V : F → ℝ) (p : F × F) : ℝ := m / 2 * ‖p.2‖ ^ 2 - V p.1

theorem hasFDerivAt_particleLagrangian (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) (p : F × F) :
    HasFDerivAt (particleLagrangian m V)
      ((m / 2) • (2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ F F)
        - (fderiv ℝ V p.1).comp (ContinuousLinearMap.fst ℝ F F)) p := by
  have hk : HasFDerivAt (fun p : F × F ↦ ‖p.2‖ ^ 2)
      ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ F F)) p :=
    (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have hv : HasFDerivAt (fun p : F × F ↦ V p.1)
      ((fderiv ℝ V p.1).comp (ContinuousLinearMap.fst ℝ F F)) p :=
    (hV p.1).hasFDerivAt.comp p hasFDerivAt_fst
  exact (hk.const_mul (m / 2)).sub hv

theorem differentiable_particleLagrangian (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) :
    Differentiable ℝ (particleLagrangian m V) :=
  fun p ↦ (hasFDerivAt_particleLagrangian m hV p).differentiableAt

/-- 粒子の Lagrangian では運動量は `p = m q̇`：`∂L/∂q̇ (x, v) · w = m ⟪v, w⟫`。 -/
theorem dLdv_particleLagrangian (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) (x v w : F) :
    dLdv (particleLagrangian m V) x v w = m * inner ℝ v w := by
  rw [dLdv, (hasFDerivAt_particleLagrangian m hV (x, v)).fderiv]
  simp
  ring

/-- ポテンシャルが `a` 方向の並進で不変なら、運動量の成分 `m ⟪q̇, a⟫` は保存される。 -/
theorem particle_momentum_conservation (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) (a : F)
    (hVinv : ∀ (s : ℝ) x, V (x + s • a) = V x) {q : ℝ → F}
    (hEL : IsELSolution (particleLagrangian m V) q) (t₁ t₂ : ℝ) :
    m * inner ℝ (deriv q t₁) a = m * inner ℝ (deriv q t₂) a := by
  have h := momentum_conservation (differentiable_particleLagrangian m hV) a
    (fun s x v ↦ by simp [particleLagrangian, hVinv]) hEL t₁ t₂
  simpa only [dLdv_particleLagrangian m hV] using h

/-- **自由粒子**（`V = 0`, `m ≠ 0`）：速度は一定である（Newton の第 1 法則）。
すべての方向の運動量保存から導く。 -/
theorem free_particle_velocity_const {m : ℝ} (hm : m ≠ 0) {q : ℝ → F}
    (hEL : IsELSolution (particleLagrangian m (fun _ ↦ 0)) q) (t₁ t₂ : ℝ) :
    deriv q t₁ = deriv q t₂ := by
  refine ext_inner_right ℝ fun a ↦ ?_
  have h := particle_momentum_conservation m (differentiable_const 0) a (fun _ _ ↦ rfl) hEL t₁ t₂
  exact mul_left_cancel₀ hm h

/-- 運動エネルギー項とポテンシャルがともに線形等長写像の族 `φ s` で不変なら
（例：回転と中心力ポテンシャル `V`）、`m ⟪q̇, A q⟫`（角運動量の成分）は保存される。 -/
theorem particle_angular_momentum_conservation (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V)
    (φ : ℝ → F →L[ℝ] F) (A : F →L[ℝ] F) (hφ0 : φ 0 = ContinuousLinearMap.id ℝ F)
    (hφ : HasDerivAt φ A 0) (hisom : ∀ s v, ‖φ s v‖ = ‖v‖) (hVinv : ∀ s x, V (φ s x) = V x)
    {q : ℝ → F} (hEL : IsELSolution (particleLagrangian m V) q) (t₁ t₂ : ℝ) :
    m * inner ℝ (deriv q t₁) (A (q t₁)) = m * inner ℝ (deriv q t₂) (A (q t₂)) := by
  have h := linear_symmetry_conservation (differentiable_particleLagrangian m hV) φ A hφ0 hφ
    (fun s x v ↦ by simp [particleLagrangian, hisom, hVinv]) hEL t₁ t₂
  simpa only [dLdv_particleLagrangian m hV] using h

end Particle

/-! ## 4. 時間並進不変性とエネルギー -/

/-- エネルギー（経路に沿った Hamiltonian）`E(t) = ∂L/∂q̇ (q, q̇) · q̇ - L (q, q̇)`。 -/
def energy (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) : ℝ :=
  dLdv L (q t) (deriv q t) (deriv q t) - L (q t, deriv q t)

/-- **エネルギー保存則。** 自励的な Lagrangian（`t` を陽に含まない、つまり時間並進で不変）では、
エネルギーは任意の `C²` 級の解に沿って一定である。 -/
theorem energy_conservation {L : E × E → ℝ} (hL : Differentiable ℝ L) {q : ℝ → E}
    (hEL : IsELSolution L q) (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    energy L q t₁ = energy L q t₂ := by
  have hd : ∀ t, HasDerivAt (energy L q) 0 t := by
    intro t
    have hq' : HasDerivAt (deriv q) (deriv (deriv q) t) t := (hq2 t).hasDerivAt
    -- d/dt [p(t) (q̇ t)] = ∂L/∂q · q̇ + p · q̈        （積の微分法則 + EL）
    have h1 := (hEL.2 t).clm_apply hq'
    -- d/dt L (q, q̇) = ∂L/∂q · q̇ + ∂L/∂q̇ · q̈       （連鎖律）
    have hpath : HasDerivAt (fun t ↦ (q t, deriv q t)) (deriv q t, deriv (deriv q) t) t :=
      (hEL.1 t).hasDerivAt.prodMk hq'
    have h2 := (hL (q t, deriv q t)).hasFDerivAt.comp_hasDerivAt t hpath
    rw [fderiv_apply_eq_dLdq_add_dLdv] at h2
    have h := h1.sub h2
    rw [sub_self] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

end Noether
