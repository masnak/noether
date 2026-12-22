import Noether.Basic
import Noether.Examples

/-!
# 1918 年の原論文に沿った Noether の定理

E. Noether, *Invariante Variationsprobleme*, Nachr. Ges. Wiss. Göttingen (1918), 235–257.

このファイルは、論文 §1–§2 の議論の流れを力学の場合に絞って再構成する。
独立変数は 1 個（`x = t`）、従属変数は `u = q(t) ∈ E`、Lagrangian は 1 階で
`f = L (q, q̇)`（`t` を陽に含まない）とする。この設定では論文の「Div」は単に `d/dt` になる。

論文の各段階と、このファイルでの対応は次のとおり。

* **§1 独立変数も変換したときの変分 `δ̄u`。**
  無限小変換 `t* = t + ε τ`, `q* = q + ε ξ` は、経路の上に変分 `δ̄q = ξ - q̇ τ` を引き起こす
  （`variation`）。Noether が `Δ` ではなく `δ̄` を使うのは、`δ̄` が微分と可換だから。
* **§1 Lagrange 恒等式** `δf = Σ ψᵢ δuᵢ + Div A`。
  ここでは `δL = ψ · δq + d/dt (∂L/∂q̇ · δq)`。`ψ = ∂L/∂q - d/dt ∂L/∂q̇` は
  *Lagrange の表式*（`lagrangeExpr`、定理 `lagrange_identity`）。これは純粋な恒等式で、
  解に限らず *すべての* 経路で成り立つ。
* **§2 積分の不変性。** `∫ f dx` が群で不変であることは、1 次の範囲で
  `δ̄f + Div (f · Δx) = 0` が `u` について恒等的に成り立つことと同値
  （`IsInvariant`：すべての経路で `δL + d/dt (L τ) = 0`）。
* **§2 定理 I**（有限群 `𝔊_ρ`、ここでは `ρ = 1`）：不変性から、対応する Lagrange の表式の
  1 次結合が発散の形 `Σ ψᵢ δ̄uᵢ = Div B` になる。
  ここでは `ψ · δ̄q = - d/dt J`、`J = ∂L/∂q̇ · δ̄q + L τ`（`theoremI`）。これもすべての経路で成り立つ。
* **§2 保存則（Erhaltungssätze）。** 解の上では `ψ = 0` なので `d/dt J = 0`
  （`erhaltungssatz`、`conservation`）。
* **例**（Noether が §2 で挙げる古典的な場合）：
  空間並進（`τ = 0`, `ξ = a`）からは運動量、時間並進（`τ = 1`, `ξ = 0`）からはエネルギー
  （`J = -(∂L/∂q̇ · q̇ - L)`）が得られる。

扱わないもの：定理 II（無限群 `𝔊_{∞ρ}`。場、つまり独立変数が複数ある場合が必要）、
逆の主張（§3–§5）、発散対称性（Bessel-Hagen 1921）。
-/

noncomputable section

namespace Noether.Original

open Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## §1. Lagrange の表式と Lagrange 恒等式 -/

/-- 経路 `q` に沿った運動量 `∂L/∂q̇`（時間の関数として）。 -/
def momentum (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  dLdv L (q t) (deriv q t)

/-- 経路 `q` に沿った Noether の *Lagrange の表式* `ψ = ∂L/∂q - d/dt ∂L/∂q̇`。
Euler–Lagrange 方程式は `ψ = 0` と書ける。 -/
def lagrangeExpr (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  dLdq L (q t) (deriv q t) - deriv (momentum L q) t

/-- 変分 `δq = η(t)` に対する、経路 `q` に沿った被積分関数の 1 次変分
`δf = ∂L/∂q · δq + ∂L/∂q̇ · (d/dt δq)`。 -/
def variationOfF (L : E × E → ℝ) (q : ℝ → E) (η : ℝ → E) (t : ℝ) : ℝ :=
  dLdq L (q t) (deriv q t) (η t) + dLdv L (q t) (deriv q t) (deriv η t)

/-- **Lagrange 恒等式**（論文 §1 の式 (2) の 1 変数版）：
`δf = ψ · δq + d/dt (∂L/∂q̇ · δq)`。すべての経路で成り立つ（運動方程式ではなく恒等式）。
必要なのは微分可能性だけ。 -/
theorem lagrange_identity {L : E × E → ℝ} {q : ℝ → E} {η : ℝ → E} {t : ℝ}
    (hp : DifferentiableAt ℝ (momentum L q) t) (hη : DifferentiableAt ℝ η t) :
    variationOfF L q η t = lagrangeExpr L q t (η t) + deriv (fun s ↦ momentum L q s (η s)) t := by
  rw [(hp.hasDerivAt.clm_apply hη.hasDerivAt).deriv]
  simp only [variationOfF, lagrangeExpr, sub_apply, momentum]
  ring

/-! ## §2. 無限小変換と積分の不変性 -/

/-- 不変性の恒等式を要請する経路のクラス（`C²` 程度の正則性）。 -/
def IsRegularPath (q : ℝ → E) : Prop :=
  Differentiable ℝ q ∧ Differentiable ℝ (deriv q)

/-- 無限小変換 `t* = t + ε τ(q)`, `q* = q + ε ξ(q)` が経路の上に引き起こす変分
`δ̄q = ξ(q) - τ(q) q̇`（Noether の `δ̄u = Δu - Σ (∂u/∂x) Δx`）。 -/
def variation (ξ : E → E) (τ : E → ℝ) (q : ℝ → E) (t : ℝ) : E :=
  ξ (q t) - τ (q t) • deriv q t

/-- 生成子 `(τ, ξ)` をもつ 1 パラメータ群のもとでの **`∫ L dt` の不変性**。1 次の範囲で、
経路について恒等的に成り立つことを要請する（論文 §2）：`δ̄f + d/dt (f · Δt) = 0`。 -/
def IsInvariant (L : E × E → ℝ) (ξ : E → E) (τ : E → ℝ) : Prop :=
  ∀ q : ℝ → E, IsRegularPath q → ∀ t,
    variationOfF L q (variation ξ τ q) t + deriv (fun s ↦ L (q s, deriv q s) * τ (q s)) t = 0

/-- 定理 I の量 `B`（符号を除く）：`J = ∂L/∂q̇ · δ̄q + L τ`。 -/
def noetherCurrent (L : E × E → ℝ) (ξ : E → E) (τ : E → ℝ) (q : ℝ → E) (t : ℝ) : ℝ :=
  momentum L q t (variation ξ τ q t) + L (q t, deriv q t) * τ (q t)

section Regularity

variable {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ} {q : ℝ → E}

theorem differentiable_variation (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hq : IsRegularPath q) : Differentiable ℝ (variation ξ τ q) :=
  (hξ.comp hq.1).sub ((hτ.comp hq.1).smul hq.2)

theorem differentiable_noetherCurrent (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ)
    (hτ : Differentiable ℝ τ) (hq : IsRegularPath q) (hp : Differentiable ℝ (momentum L q)) :
    Differentiable ℝ (noetherCurrent L ξ τ q) := fun t ↦
  ((hp t).clm_apply (differentiable_variation hξ hτ hq t)).add
    (((hL.comp (hq.1.prodMk hq.2)) t).mul ((hτ.comp hq.1) t))

end Regularity

/-- **定理 I**（論文 §2、`ρ = 1` の場合）：`∫ L dt` が群で不変なら、すべての正則な経路に沿って
Lagrange の表式の結合 `ψ · δ̄q` は全微分になる：`ψ · δ̄q = - d/dt J`。 -/
theorem theoremI {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ}
    (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hinv : IsInvariant L ξ τ) {q : ℝ → E} (hq : IsRegularPath q)
    (hp : Differentiable ℝ (momentum L q)) (t : ℝ) :
    lagrangeExpr L q t (variation ξ τ q t) = - deriv (noetherCurrent L ξ τ q) t := by
  have hvar := differentiable_variation hξ hτ hq
  -- 変分 `δ̄q` に対する Lagrange 恒等式
  have hid := lagrange_identity (hp t) (hvar t)
  -- 積分の不変性
  have hI := hinv q hq t
  -- `d/dt J = d/dt (p · δ̄q) + d/dt (L τ)`
  have hJ : deriv (noetherCurrent L ξ τ q) t =
      deriv (fun s ↦ momentum L q s (variation ξ τ q s)) t
        + deriv (fun s ↦ L (q s, deriv q s) * τ (q s)) t :=
    deriv_add ((hp t).clm_apply (hvar t))
      (((hL.comp (hq.1.prodMk hq.2)) t).mul ((hτ.comp hq.1) t))
  rw [hJ]
  linarith

/-! ## §2. 保存則 -/

/-- **保存則（Erhaltungssatz）。** 経路 `q` に沿って Lagrange の表式が 0 なら（`q` が停留曲線なら）、
定理 I の流れ `J` は定数。 -/
theorem erhaltungssatz {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ}
    (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hinv : IsInvariant L ξ τ) {q : ℝ → E} (hq : IsRegularPath q)
    (hp : Differentiable ℝ (momentum L q)) (hψ : ∀ t, lagrangeExpr L q t = 0) (t₁ t₂ : ℝ) :
    noetherCurrent L ξ τ q t₁ = noetherCurrent L ξ τ q t₂ := by
  refine is_const_of_deriv_eq_zero (differentiable_noetherCurrent hL hξ hτ hq hp)
    (fun t ↦ ?_) t₁ t₂
  have h := theoremI hL hξ hτ hinv hq hp t
  rw [hψ t, zero_apply] at h
  linarith

/-- （`Noether.IsELSolution` の意味での）Euler–Lagrange 方程式の解では、
Lagrange の表式は 0 で、運動量は微分可能。 -/
theorem lagrangeExpr_eq_zero_of_isELSolution {L : E × E → ℝ} {q : ℝ → E}
    (hEL : IsELSolution L q) (t : ℝ) : lagrangeExpr L q t = 0 := by
  have hm : momentum L q = fun t ↦ dLdv L (q t) (deriv q t) := rfl
  rw [lagrangeExpr, hm, (hEL.2 t).deriv, sub_self]

theorem differentiable_momentum_of_isELSolution {L : E × E → ℝ} {q : ℝ → E}
    (hEL : IsELSolution L q) : Differentiable ℝ (momentum L q) :=
  fun t ↦ (hEL.2 t).differentiableAt

/-- Euler–Lagrange 方程式の解について述べた保存則。 -/
theorem conservation {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ}
    (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hinv : IsInvariant L ξ τ) {q : ℝ → E} (hEL : IsELSolution L q)
    (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    noetherCurrent L ξ τ q t₁ = noetherCurrent L ξ τ q t₂ :=
  erhaltungssatz hL hξ hτ hinv ⟨hEL.1, hq2⟩ (differentiable_momentum_of_isELSolution hEL)
    (lagrangeExpr_eq_zero_of_isELSolution hEL) t₁ t₂

/-! ## 例：古典的な保存量 -/

/-- `L (x + s • a, v) = L (x, v)` なら、空間並進 `q* = q + ε a`（`τ = 0`, `ξ = a`）で
`∫ L dt` は不変。 -/
theorem isInvariant_translation {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) :
    IsInvariant L (fun _ ↦ a) (fun _ ↦ 0) := by
  intro q _ t
  have h0 : dLdq L (q t) (deriv q t) a = 0 := by
    simpa using (isInfinitesimalSymmetry_translation hL a hinv).2 (q t) (deriv q t)
  have hv : variation (fun _ ↦ a) (fun _ ↦ (0 : ℝ)) q = fun _ ↦ a := by
    funext s; simp [variation]
  simp [variationOfF, hv, h0]

/-- 定理 I による **運動量** 保存：`J = ∂L/∂q̇ · a`。 -/
theorem momentum_conservation' {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) {q : ℝ → E} (hEL : IsELSolution L q)
    (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    momentum L q t₁ a = momentum L q t₂ a := by
  have h := conservation hL (differentiable_const a) (differentiable_const 0)
    (isInvariant_translation hL a hinv) hEL hq2 t₁ t₂
  simpa [noetherCurrent, variation] using h

/-- `t` を陽に含まない（微分可能な）任意の Lagrangian について、時間並進 `t* = t + ε`
（`τ = 1`, `ξ = 0`）で `∫ L dt` は不変。 -/
theorem isInvariant_timeTranslation {L : E × E → ℝ} (hL : Differentiable ℝ L) :
    IsInvariant L (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro q hq t
  -- d/dt L (q, q̇) = ∂L/∂q · q̇ + ∂L/∂q̇ · q̈
  have hpath : HasDerivAt (fun s ↦ (q s, deriv q s)) (deriv q t, deriv (deriv q) t) t :=
    (hq.1 t).hasDerivAt.prodMk (hq.2 t).hasDerivAt
  have h2 : HasDerivAt (fun s ↦ L (q s, deriv q s))
      (fderiv ℝ L (q t, deriv q t) (deriv q t, deriv (deriv q) t)) t :=
    (hL _).hasFDerivAt.comp_hasDerivAt t hpath
  rw [fderiv_apply_eq_dLdq_add_dLdv] at h2
  -- δ̄q = -q̇
  have hv : variation (fun _ ↦ (0 : E)) (fun _ ↦ (1 : ℝ)) q = fun s ↦ - deriv q s := by
    funext s; simp [variation]
  have hn : deriv (fun s ↦ - deriv q s) t = - deriv (deriv q) t := (hq.2 t).hasDerivAt.neg.deriv
  simp only [variationOfF, hv, hn, mul_one, map_neg, h2.deriv]
  ring

/-- エネルギー `∂L/∂q̇ · q̇ - L` は、時間並進の Noether の流れの符号を反転したもの。 -/
theorem noetherCurrent_timeTranslation (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) :
    noetherCurrent L (fun _ ↦ 0) (fun _ ↦ 1) q t = - energy L q t := by
  simp [noetherCurrent, variation, energy, momentum]
  ring

/-- 定理 I による **エネルギー** 保存。 -/
theorem energy_conservation' {L : E × E → ℝ} (hL : Differentiable ℝ L) {q : ℝ → E}
    (hEL : IsELSolution L q) (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    energy L q t₁ = energy L q t₂ := by
  have h := conservation hL (differentiable_const 0) (differentiable_const 1)
    (isInvariant_timeTranslation hL) hEL hq2 t₁ t₂
  rw [noetherCurrent_timeTranslation, noetherCurrent_timeTranslation] at h
  linarith

/-! ## `Noether.Basic` の現代的な定式化との関係 -/

/-- `Noether.IsInfinitesimalSymmetry` の意味での純粋に空間的な無限小対称性（`τ = 0`）は、
Noether の意味での積分の不変性になっている。 -/
theorem isInvariant_of_isInfinitesimalSymmetry {L : E × E → ℝ} {ξ : E → E}
    (hξ : IsInfinitesimalSymmetry L ξ) : IsInvariant L ξ (fun _ ↦ 0) := by
  intro q hq t
  have hv : variation ξ (fun _ ↦ (0 : ℝ)) q = fun s ↦ ξ (q s) := by
    funext s; simp [variation]
  have hd : deriv (fun s ↦ ξ (q s)) t = fderiv ℝ ξ (q t) (deriv q t) :=
    ((hξ.1 (q t)).hasFDerivAt.comp_hasDerivAt t (hq.1 t).hasDerivAt).deriv
  simp only [variationOfF, hv, hd, mul_zero, deriv_const', add_zero]
  exact hξ.2 (q t) (deriv q t)

end Noether.Original
