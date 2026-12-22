import Mathlib

/-!
# Noether の定理（有限次元、自励的な Lagrangian）

配位空間は実ノルム空間 `E`（例：`ℝⁿ = EuclideanSpace ℝ (Fin n)`）。
Lagrangian は関数 `L : E × E → ℝ`、`L (q, q̇)` とする。

* `dLdq L x v`, `dLdv L x v`：点 `(x, v)` における偏微分 `∂L/∂q`, `∂L/∂q̇`。
  連続線形汎関数 `E →L[ℝ] ℝ`（余ベクトル）として表す。
* `IsELSolution L q`：`q` が Euler–Lagrange 方程式
  `d/dt (∂L/∂q̇ (q, q̇)) = ∂L/∂q (q, q̇)` を満たすこと（仮定として用いる）。
* `IsInfinitesimalSymmetry L ξ`：ベクトル場 `ξ`（`= δq`）が `L` を 1 次の範囲で不変に保つこと：
  `∂L/∂q · ξ + ∂L/∂q̇ · (Dξ q̇) = 0`。
* `noetherCharge L ξ q t = ∂L/∂q̇ (q t, q̇ t) (ξ (q t))`。

主結果は `Noether.noether`：Noether チャージはすべての解に沿って一定である。
-/

noncomputable section

namespace Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 点 `(x, v)` における `∂L/∂q`：`L` の全微分を第 1 成分に制限したもの。 -/
def dLdq (L : E × E → ℝ) (x v : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ L (x, v)).comp (ContinuousLinearMap.inl ℝ E E)

/-- 点 `(x, v)` における `∂L/∂q̇`：`L` の全微分を第 2 成分に制限したもの。 -/
def dLdv (L : E × E → ℝ) (x v : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ L (x, v)).comp (ContinuousLinearMap.inr ℝ E E)

/-- 全微分は 2 つの偏微分の和に分解される。 -/
theorem fderiv_apply_eq_dLdq_add_dLdv (L : E × E → ℝ) (x v a b : E) :
    fderiv ℝ L (x, v) (a, b) = dLdq L x v a + dLdv L x v b := by
  have : ((a, b) : E × E) = (a, 0) + (0, b) := by simp
  rw [this, map_add]
  rfl

/-- `q : ℝ → E` が `L` の Euler–Lagrange 方程式の解であること：
すべての `t` で `d/dt (∂L/∂q̇ (q t, q̇ t)) = ∂L/∂q (q t, q̇ t)`。 -/
def IsELSolution (L : E × E → ℝ) (q : ℝ → E) : Prop :=
  Differentiable ℝ q ∧
    ∀ t, HasDerivAt (fun t ↦ dLdv L (q t) (deriv q t)) (dLdq L (q t) (deriv q t)) t

/-- `ξ` が `L` の無限小対称性であること（`ξ` の流れを `v ↦ Dξ(x) v` によって速度へ持ち上げたとき、
`L` が 1 次の範囲で不変であること）。 -/
def IsInfinitesimalSymmetry (L : E × E → ℝ) (ξ : E → E) : Prop :=
  Differentiable ℝ ξ ∧ ∀ x v, dLdq L x v (ξ x) + dLdv L x v (fderiv ℝ ξ x v) = 0

/-- Noether チャージ `Q(t) = ∂L/∂q̇ (q t, q̇ t) · ξ (q t)`。 -/
def noetherCharge (L : E × E → ℝ) (ξ : E → E) (q : ℝ → E) (t : ℝ) : ℝ :=
  dLdv L (q t) (deriv q t) (ξ (q t))

/-- Noether チャージの微分は、解に沿って `0` である。 -/
theorem hasDerivAt_noetherCharge {L : E × E → ℝ} {ξ : E → E} {q : ℝ → E}
    (hEL : IsELSolution L q) (hξ : IsInfinitesimalSymmetry L ξ) (t : ℝ) :
    HasDerivAt (noetherCharge L ξ q) 0 t := by
  -- d/dt ξ(q t) = Dξ(q t) (q̇ t)   （連鎖律）
  have hξq : HasDerivAt (fun t ↦ ξ (q t)) (fderiv ℝ ξ (q t) (deriv q t)) t :=
    (hξ.1 (q t)).hasFDerivAt.comp_hasDerivAt t (hEL.1 t).hasDerivAt
  -- `p(t) (u(t))` に積の微分法則を適用し、続いて EL 方程式と対称性の条件を使う
  have h := (hEL.2 t).clm_apply hξq
  rwa [hξ.2] at h

/-- **Noether の定理。** `ξ` が `L` の無限小対称性なら、Noether チャージ `∂L/∂q̇ · ξ` は
Euler–Lagrange 方程式の任意の解に沿って、すべての時刻で同じ値をとる。 -/
theorem noether {L : E × E → ℝ} {ξ : E → E} {q : ℝ → E}
    (hEL : IsELSolution L q) (hξ : IsInfinitesimalSymmetry L ξ) (t₁ t₂ : ℝ) :
    noetherCharge L ξ q t₁ = noetherCharge L ξ q t₂ :=
  is_const_of_deriv_eq_zero
    (fun t ↦ (hasDerivAt_noetherCharge hEL hξ t).differentiableAt)
    (fun t ↦ (hasDerivAt_noetherCharge hEL hξ t).deriv) t₁ t₂

end Noether
