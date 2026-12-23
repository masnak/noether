import Noether.Original

/-!
# 停留作用の原理から運動方程式へ

`Basic.lean` では Euler–Lagrange 方程式（運動方程式）を仮定として置いた。このファイルでは、
それを停留作用の原理から証明する。言葉による説明は `Basic.lean` の
「停留作用の原理から運動方程式へ」にある。

> 停留作用の原理：実際に起こる運動は、両端を固定して経路を少し変えても、
> 作用 `S = ∫ L(q, q̇) dt` が 1 次の範囲で変わらないような経路である。

## 議論の流れ

1. 作用 `S` を定義する（`action`）。
2. 「`S` が停留する」ことを式にする（`IsStationaryOn`, `IsStationary`）。
3. 経路を `q + ε η` に変えたときの `S` の変化の割合を計算する。積分記号の中で微分してよいので、
   `∫ (∂L/∂q · η + p · η̇) dt` になる（`hasDerivAt_action`）。
4. 部分積分で `η̇` を消すと、`∫ ψ · η dt + (両端での p · η の差)` になる
   （`integral_variationOfF`）。ここで `ψ = ∂L/∂q - dp/dt` は「運動方程式からのずれ」。
5. どんな `η` でも `∫ ψ · η dt = 0` なら、`ψ = 0` である（`eq_zero_of_integral_eq_zero`）。
6. 3, 4, 5 を合わせると、停留する経路は運動方程式に従う（`IsStationary.isELSolution`）。
   逆も成り立つ（`isELSolution_iff_isStationary`）。
7. `Basic.lean` の Noether の定理とつなぐと、停留作用の原理と対称性から保存則が出る
   （`noether_of_isStationary`）。

## 仮定

`L` と `q` は 2 回微分できて、2 階の微分も連続（`C²` 級）とする。`dp/dt` を考えるために必要である。
-/

noncomputable section

namespace Noether

open MeasureTheory Set Noether.Original
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : E × E → ℝ} {q η : ℝ → E} {a b : ℝ}

/-! ## 1. 作用と停留 -/

/-- **作用** `S[q] = ∫ L (q, q̇) dt`（時刻 `a` から `b` まで）。経路 `q` を 1 つ決めると、
数が 1 つ決まる。 -/
def action (L : E × E → ℝ) (q : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (q t, deriv q t)

/-- 時刻 `a` から `b` までの作用が、経路 `q` で**停留**すること：両端で 0 になるどんな滑らかな
ずらし方 `η` についても、`ε ↦ S[q + ε η]` の `ε = 0` での微分が 0 である。 -/
def IsStationaryOn (L : E × E → ℝ) (q : ℝ → E) (a b : ℝ) : Prop :=
  ∀ η : ℝ → E, ContDiff ℝ ∞ η → η a = 0 → η b = 0 →
    HasDerivAt (fun ε : ℝ ↦ action L (fun t ↦ q t + ε • η t) a b) 0 0

/-- **停留作用の原理**に従う経路：どの時間の区間で見ても、作用が停留する。 -/
def IsStationary (L : E × E → ℝ) (q : ℝ → E) : Prop :=
  ∀ a b, a < b → IsStationaryOn L q a b

/-! ## 2. 準備：微分してよいこと、積分してよいことの確認

議論の本筋ではない。`L` と `q` が十分に滑らかなら、そこから作られる量も滑らかである。 -/

/-- 組（位置, 速度）は時間について `C¹` 級。 -/
theorem contDiff_pair (hq : ContDiff ℝ 2 q) : ContDiff ℝ 1 (fun t ↦ (q t, deriv q t)) :=
  (hq.of_le (by norm_num)).prodMk (ContDiff.deriv' (n := 1) (by rw [one_add_one_eq_two]; exact hq))

/-- 運動量 `p = ∂L/∂q̇` は時間について `C¹` 級。 -/
theorem contDiff_momentum (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (momentum L q) :=
  ((hL.fderiv_right (m := 1) (by norm_num)).comp (contDiff_pair hq)).clm_comp contDiff_const

/-- 経路に沿った `∂L/∂q` は時間について連続。 -/
theorem continuous_dLdq (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) :
    Continuous (fun t ↦ dLdq L (q t) (deriv q t)) :=
  (((hL.fderiv_right (m := 1) (by norm_num)).comp (contDiff_pair hq)).clm_comp
    contDiff_const).continuous

/-- 運動方程式からのずれ `ψ = ∂L/∂q - dp/dt` は時間について連続。 -/
theorem continuous_lagrangeExpr (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) :
    Continuous (lagrangeExpr L q) :=
  (continuous_dLdq hL hq).sub (contDiff_momentum hL hq).continuous_deriv_one

/-! ## 3. 作用の変化の割合 -/

/-- 経路を `q + ε η` に変えたときの、作用の変化の割合（`ε = 0` での微分）は
`∫ (∂L/∂q · η + ∂L/∂q̇ · η̇) dt` である。 -/
theorem hasDerivAt_action (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η)
    (a b : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ action L (fun t ↦ q t + ε • η t) a b)
      (∫ t in a..b, variationOfF L q η t) 0 := by
  have hq1 : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hη1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  -- 経路を `q + ε η` に変えると、速度は `q̇ + ε η̇` に変わる。
  have hvel : ∀ ε t : ℝ, deriv (fun t ↦ q t + ε • η t) t = deriv q t + ε • deriv η t :=
    fun ε t ↦ ((hq1 t).hasDerivAt.add ((hη1 t).hasDerivAt.const_smul ε)).deriv
  -- 被積分関数を、`ε` と `t` の 2 変数関数 `f` とみる。
  let f : ℝ → ℝ → ℝ := fun ε t ↦ L (q t + ε • η t, deriv q t + ε • deriv η t)
  -- `f` は `ε` と `t` について滑らかなので、積分記号の中で微分してよい。
  have hf : ContDiff ℝ 1 f.uncurry := by
    have hQ := (contDiff_pair hq).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hH := (contDiff_pair hη).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (hL.of_le (by norm_num)).comp
      (hQ.add ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul hH))
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := (0 : ℝ))
    (a := a) (b := b) Filter.univ_mem hf.contDiffOn).hasDerivAt
  -- 各時刻 `t` で `ε` について微分する。位置は `η`、速度は `η̇` の向きに動くので、
  -- 連鎖律により、変化の割合は `∂L/∂q · η + ∂L/∂q̇ · η̇`。
  have hpt : ∀ t, HasDerivAt (fun ε ↦ f ε t) (variationOfF L q η t) 0 := by
    intro t
    have hline : ∀ x y : E, HasDerivAt (fun ε : ℝ ↦ x + ε • y) y 0 := fun x y ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    have hLd : DifferentiableAt ℝ L (q t, deriv q t) := hL.differentiable (by norm_num) _
    have hc := hLd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hline (q t) (η t)).prodMk (hline (deriv q t) (deriv η t))) (by simp)
    rw [fderiv_apply_eq_dLdq_add_dLdv] at hc
    exact hc
  -- それを時間で足し合わせたものが、作用の変化の割合になる。
  have hfd : ∀ t, fderiv ℝ (fun ε ↦ f ε t) 0
      = variationOfF L q η t • ContinuousLinearMap.id ℝ ℝ := by
    intro t
    ext
    simp [(hpt t).deriv]
  simp only [hfd, intervalIntegral.integral_smul_const] at h
  simpa [action, hvel, f] using h

/-! ## 4. 部分積分 -/

/-- Lagrange 恒等式を時間で積分したもの（部分積分）：
`∫ (∂L/∂q · η + p · η̇) dt = ∫ ψ · η dt + (p · η の両端での差)`。 -/
theorem integral_variationOfF (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η)
    (a b : ℝ) :
    ∫ t in a..b, variationOfF L q η t
      = (∫ t in a..b, lagrangeExpr L q t (η t))
        + (momentum L q b (η b) - momentum L q a (η a)) := by
  -- `p · η` は時間について滑らか。
  have hpη : ContDiff ℝ 1 (fun t ↦ momentum L q t (η t)) :=
    (contDiff_momentum hL hq).clm_apply (hη.of_le (by norm_num))
  have hp : Differentiable ℝ (momentum L q) :=
    (contDiff_momentum hL hq).differentiable (by norm_num)
  have hη1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  -- 各時刻の Lagrange 恒等式 `δL = ψ · η + d/dt (p · η)` を、積分の中に入れる。
  simp only [fun t ↦ lagrange_identity (hp t) (hη1 t)]
  -- 和の積分は、積分の和。
  rw [intervalIntegral.integral_add
    (((continuous_lagrangeExpr hL hq).clm_apply hη.continuous).intervalIntegrable _ _)
    (hpη.continuous_deriv_one.intervalIntegrable _ _)]
  -- `d/dt (p · η)` の積分は、`p · η` の両端での差（微分積分学の基本定理）。
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hpη.differentiable (by norm_num) t)
    (hpη.continuous_deriv_one.intervalIntegrable _ _)]

/-! ## 5. 変分法の基本補題 -/

/-- **変分法の基本補題。** 両端で 0 になるどんな滑らかな `η` についても `∫ ψ · η dt = 0` なら、
途中のどの時刻でも `ψ = 0` である。

経路全体についての条件が、各時刻の条件に変わるのはここである。ある時刻で `ψ ≠ 0` なら、その近くだけを
ずらす `η` を選んで積分を 0 でなくせる、というのが理由である。その部分は Mathlib の定理
`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` を使う。 -/
theorem eq_zero_of_integral_eq_zero {ψ : ℝ → E →L[ℝ] ℝ} (hψ : Continuous ψ)
    (h : ∀ η : ℝ → E, ContDiff ℝ ∞ η → η a = 0 → η b = 0 → ∫ t in a..b, ψ t (η t) = 0) :
    ∀ t ∈ Ioo a b, ψ t = 0 := by
  intro t ht
  -- 規則 `ψ t` が 0 であることは、どの向き `w` を入れても 0 になることと同じ。`w` を 1 つとる。
  ext w
  have hc : Continuous (fun s ↦ ψ s w) := hψ.clm_apply continuous_const
  -- まず「ほとんどすべての時刻」で `ψ · w = 0` を示す。
  have hae : ∀ᵐ s, s ∈ Ioo a b → ψ s w = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrable.locallyIntegrableOn _) (fun g hg _ hsupp ↦ ?_)
    -- `g` は、`a` と `b` の間だけで 0 でない値をとる滑らかな関数。両端では 0。
    have hga : g a = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl a (hsupp hm).1
    have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl b (hsupp hm).2
    -- そこで `η = g w`（時刻 `t` に、向き `w` へ `g t` だけずらす）を仮定に入れる。
    have h1 := h (fun s ↦ g s • w) (hg.smul contDiff_const) (by simp [hga]) (by simp [hgb])
    simp only [map_smul] at h1
    -- `g` は区間の外で 0 なので、区間での積分は全体での積分に等しい。
    rwa [intervalIntegral.integral_eq_integral_of_support_subset] at h1
    intro s hs
    have hs' : g s ≠ 0 := fun h0 ↦ hs (by simp [h0])
    exact Ioo_subset_Ioc_self (hsupp (subset_tsupport g hs'))
  -- `ψ · w` は連続なので、例外の時刻はなく、途中のすべての時刻で 0 になる。
  have hEq : EqOn (fun s ↦ ψ s w) (fun _ ↦ 0) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_Ioo).2 hae)
      isOpen_Ioo hc.continuousOn continuousOn_const
  exact hEq ht

/-! ## 6. 停留作用の原理と運動方程式は同じ内容 -/

/-- 時刻 `a` から `b` までの作用が停留するなら、途中のどの時刻でも `ψ = ∂L/∂q - dp/dt = 0`。 -/
theorem IsStationaryOn.lagrangeExpr_eq_zero (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q)
    (h : IsStationaryOn L q a b) : ∀ t ∈ Ioo a b, lagrangeExpr L q t = 0 := by
  -- 基本補題により、両端で 0 になるどんな `η` でも `∫ ψ · η dt = 0` であることを示せばよい。
  refine eq_zero_of_integral_eq_zero (continuous_lagrangeExpr hL hq) fun η hη ha hb ↦ ?_
  have hη2 : ContDiff ℝ 2 η := by exact_mod_cast contDiff_infty.1 hη 2
  -- 作用の変化の割合は、計算（手順 3）では `∫ δL dt`、原理では 0。だから `∫ δL dt = 0`。
  have h0 := (hasDerivAt_action hL hq hη2 a b).unique (h η hη ha hb)
  -- 部分積分（手順 4）をする。両端では `η = 0` なので、両端の項は消える。
  rw [integral_variationOfF hL hq hη2, ha, hb] at h0
  simpa using h0

/-- **停留作用の原理 ⇒ Euler–Lagrange 方程式。** -/
theorem IsStationary.isELSolution (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q)
    (h : IsStationary L q) : IsELSolution L q := by
  refine ⟨hq.differentiable (by norm_num), fun t ↦ ?_⟩
  -- 時刻 `t` を途中に含む区間として、`t - 1` から `t + 1` までをとる。
  have h0 : lagrangeExpr L q t = 0 :=
    (h (t - 1) (t + 1) (by linarith)).lagrangeExpr_eq_zero hL hq t
      ⟨by linarith, by linarith⟩
  -- `ψ = ∂L/∂q - dp/dt = 0` を移項すると、`∂L/∂q = dp/dt`。
  rw [lagrangeExpr, sub_eq_zero] at h0
  rw [h0]
  exact ((contDiff_momentum hL hq).differentiable (by norm_num) t).hasDerivAt

/-- **Euler–Lagrange 方程式 ⇒ 停留作用の原理。** -/
theorem IsELSolution.isStationary (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q)
    (h : IsELSolution L q) : IsStationary L q := by
  intro a b _ η hη ha hb
  have hη2 : ContDiff ℝ 2 η := by exact_mod_cast contDiff_infty.1 hη 2
  have h1 := hasDerivAt_action hL hq hη2 a b
  -- 部分積分したあと、積分の項は `ψ = 0` により、両端の項は `η = 0` により消える。
  rw [integral_variationOfF hL hq hη2, ha, hb] at h1
  simpa [lagrangeExpr_eq_zero_of_isELSolution h] using h1

/-- 停留作用の原理（経路全体の条件）と Euler–Lagrange 方程式（各時刻の条件）は同じ内容である。 -/
theorem isELSolution_iff_isStationary (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) :
    IsELSolution L q ↔ IsStationary L q :=
  ⟨fun h ↦ h.isStationary hL hq, fun h ↦ h.isELSolution hL hq⟩

/-! ## 7. 停留作用の原理から保存則へ -/

/-- **停留作用の原理から出発した Noether の定理。** 作用が停留する経路 `q` に沿って、
`L` の無限小対称性 `ξ` に対応する `∂L/∂q̇ · ξ` は一定である。 -/
theorem noether_of_isStationary {ξ : E → E} (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q)
    (h : IsStationary L q) (hξ : IsInfinitesimalSymmetry L ξ) (t₁ t₂ : ℝ) :
    noetherCharge L ξ q t₁ = noetherCharge L ξ q t₂ :=
  -- 原理から運動方程式が出て、運動方程式と対称性から保存則が出る。
  noether (h.isELSolution hL hq) hξ t₁ t₂

end Noether
