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

/-!
## このファイルの筋道（最初に読むところ）

`Basic.lean` では、位置だけをずらす対称性を扱った。Noether の元の議論は、時刻もずらしてよい、
もっと広いものである。そのおかげで、運動量とエネルギーが同じ 1 つの定理から出てくる。

議論は、次の 2 つの式を並べて引き算するだけである。経路を `δ̄q` だけ変えたときの `L` の変化
`δL` を、2 通りに表す。

* (あ) 計算だけでわかること（Lagrange 恒等式）：
  `δL = ψ · δ̄q + d/dt (p · δ̄q)`
* (い) 対称性からわかること（積分の不変性）：
  `δL = - d/dt (L τ)`

2 つを等しいとおいて整理すると、

  `ψ · δ̄q = - d/dt (p · δ̄q + L τ) = - dJ/dt`  （定理 I）

ここで `ψ = ∂L/∂q - dp/dt` は「運動方程式からのずれ」。実際の運動では `ψ = 0` なので、
`dJ/dt = 0`、つまり `J` は保存される。

この順序の良い点は、対称性の役割と運動方程式の役割が分かれて見えることである。

* 対称性だけから、「`J` の変化の原因は、運動方程式からのずれ `ψ` しかない」とわかる。
* そこに運動方程式 `ψ = 0` を入れると、`J` が変わる原因がなくなる。

記号：`ξ` は位置をずらす向き、`τ` は時刻をずらす量、`p` は運動量 `∂L/∂q̇`。
-/

noncomputable section

namespace Noether.Original

open Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## §1. Lagrange の表式と Lagrange 恒等式 -/

/-- 経路 `q` に沿った運動量 `∂L/∂q̇`（時間の関数として）。 -/
def momentum (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  -- `Basic.lean` の `∂L/∂q̇` に、時刻 `t` での位置と速度を入れたもの。
  dLdv L (q t) (deriv q t)

/-- 経路 `q` に沿った Noether の *Lagrange の表式* `ψ = ∂L/∂q - d/dt ∂L/∂q̇`。
Euler–Lagrange 方程式は `ψ = 0` と書ける。 -/
def lagrangeExpr (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) : E →L[ℝ] ℝ :=
  -- 「力」にあたる `∂L/∂q` から、運動量の変化の速さを引く。0 なら運動方程式どおりの動き。
  dLdq L (q t) (deriv q t) - deriv (momentum L q) t

/-- 変分 `δq = η(t)` に対する、経路 `q` に沿った被積分関数の 1 次変分
`δf = ∂L/∂q · δq + ∂L/∂q̇ · (d/dt δq)`。 -/
def variationOfF (L : E × E → ℝ) (q : ℝ → E) (η : ℝ → E) (t : ℝ) : ℝ :=
  -- 位置が `η` だけ変わった分と、速度が `η` の時間微分だけ変わった分の和。
  -- 経路を `q + ε η` に変えると、速度は `q̇ + ε η̇` になるからである。
  dLdq L (q t) (deriv q t) (η t) + dLdv L (q t) (deriv q t) (deriv η t)

-- 式 (あ)。使うのは積の微分法則だけで、対称性も運動方程式も使わない。
-- `d/dt (p · η) = ṗ · η + p · η̇` を移項した `p · η̇ = d/dt (p · η) - ṗ · η` を `δL` に入れると、
-- `δL = ∂L/∂q · η + p · η̇ = (∂L/∂q - ṗ) · η + d/dt (p · η)`。かっこの中が `ψ` である。
/-- **Lagrange 恒等式**（論文 §1 の式 (2) の 1 変数版）：
`δf = ψ · δq + d/dt (∂L/∂q̇ · δq)`。すべての経路で成り立つ（運動方程式ではなく恒等式）。
必要なのは微分可能性だけ。 -/
theorem lagrange_identity {L : E × E → ℝ} {q : ℝ → E} {η : ℝ → E} {t : ℝ}
    (hp : DifferentiableAt ℝ (momentum L q) t) (hη : DifferentiableAt ℝ η t) :
    variationOfF L q η t = lagrangeExpr L q t (η t) + deriv (fun s ↦ momentum L q s (η s)) t := by
  -- 右辺の `d/dt (p · η)` を、積の微分法則で `ṗ · η + p · η̇` に開く。
  rw [(hp.hasDerivAt.clm_apply hη.hasDerivAt).deriv]
  -- `δL`, `ψ`, `p` を定義の式に戻す。
  simp only [variationOfF, lagrangeExpr, sub_apply, momentum]
  -- 右辺では `- ṗ · η` と `+ ṗ · η` が打ち消し合い、左辺と同じ式になる。
  ring

/-! ## §2. 無限小変換と積分の不変性 -/

/-- 不変性の恒等式を要請する経路のクラス（`C²` 程度の正則性）。 -/
def IsRegularPath (q : ℝ → E) : Prop :=
  -- 速度も加速度も考えられる、なめらかな経路に限る。
  Differentiable ℝ q ∧ Differentiable ℝ (deriv q)

/-!
### 時刻をずらすと、経路はどう変わって見えるか

位置を `ξ` ずらせば、経路は `ξ` だけ変わる。では時刻を `τ` 遅らせるとどうなるか。
同じ動きが `τ` だけ遅れて起こるので、同じ時刻で比べると、粒子は「少し前の位置」にいる。
その差は、速度 × 時間で `- q̇ τ`。電車のダイヤを 1 分遅らせると、同じ時刻に見た電車が
1 分間に走る距離だけ後ろにいるのと同じである。両方を合わせて `δ̄q = ξ - τ q̇` となる。
-/

/-- 無限小変換 `t* = t + ε τ(q)`, `q* = q + ε ξ(q)` が経路の上に引き起こす変分
`δ̄q = ξ(q) - τ(q) q̇`（Noether の `δ̄u = Δu - Σ (∂u/∂x) Δx`）。 -/
def variation (ξ : E → E) (τ : E → ℝ) (q : ℝ → E) (t : ℝ) : E :=
  -- 位置のずれ `ξ` から、時刻のずれの効果 `τ q̇` を引く。
  ξ (q t) - τ (q t) • deriv q t

/-- 生成子 `(τ, ξ)` をもつ 1 パラメータ群のもとでの **`∫ L dt` の不変性**。1 次の範囲で、
経路について恒等的に成り立つことを要請する（論文 §2）：`δ̄f + d/dt (f · Δt) = 0`。 -/
def IsInvariant (L : E × E → ℝ) (ξ : E → E) (τ : E → ℝ) : Prop :=
  -- 式 (い)。第 1 項は「同じ時刻で比べた `L` の変化」。第 2 項は「時刻の目盛りがずれ、足し合わせる
  -- 範囲の両端が動いた効果」。2 つの合計が 0 なら、`L` を時間で足し合わせた値は変わらない。
  -- 大事なのは、実際の運動だけでなく、すべての経路で成り立つと要請すること。
  -- 対称性は `L` という法則の性質であり、個々の運動の性質ではない。
  ∀ q : ℝ → E, IsRegularPath q → ∀ t,
    variationOfF L q (variation ξ τ q) t + deriv (fun s ↦ L (q s, deriv q s) * τ (q s)) t = 0

/-- 定理 I の量 `B`（符号を除く）：`J = ∂L/∂q̇ · δ̄q + L τ`。 -/
def noetherCurrent (L : E × E → ℝ) (ξ : E → E) (τ : E → ℝ) (q : ℝ → E) (t : ℝ) : ℝ :=
  -- `Basic.lean` の `Q = p · ξ` を広げたもの。`τ = 0` とすると、ちょうど `Q` に戻る。
  -- 時刻をずらす場合だけ、両端のずれの効果 `L τ` が加わる。
  momentum L q t (variation ξ τ q t) + L (q t, deriv q t) * τ (q t)

/-!
次の 2 つは「微分してよい」ことの確認で、議論の本筋ではない。なめらかなものを足したり掛けたり
合成したりしても、なめらかである、というだけの内容である。
-/

section Regularity

variable {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ} {q : ℝ → E}

theorem differentiable_variation (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hq : IsRegularPath q) : Differentiable ℝ (variation ξ τ q) :=
  -- `ξ(q)` は微分できるものの合成。`τ(q) q̇` は微分できるものの積。その差も微分できる。
  (hξ.comp hq.1).sub ((hτ.comp hq.1).smul hq.2)

theorem differentiable_noetherCurrent (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ)
    (hτ : Differentiable ℝ τ) (hq : IsRegularPath q) (hp : Differentiable ℝ (momentum L q)) :
    Differentiable ℝ (noetherCurrent L ξ τ q) := fun t ↦
  -- `J` の第 1 項 `p · δ̄q` は、微分できるものの積。
  ((hp t).clm_apply (differentiable_variation hξ hτ hq t)).add
    -- 第 2 項 `L τ` も、微分できるものの積。
    (((hL.comp (hq.1.prodMk hq.2)) t).mul ((hτ.comp hq.1) t))

end Regularity

-- 対称性だけを使い、運動方程式はまだ使わない段階。式 (あ) と式 (い) を組み合わせる。
/-- **定理 I**（論文 §2、`ρ = 1` の場合）：`∫ L dt` が群で不変なら、すべての正則な経路に沿って
Lagrange の表式の結合 `ψ · δ̄q` は全微分になる：`ψ · δ̄q = - d/dt J`。 -/
theorem theoremI {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ}
    (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hinv : IsInvariant L ξ τ) {q : ℝ → E} (hq : IsRegularPath q)
    (hp : Differentiable ℝ (momentum L q)) (t : ℝ) :
    lagrangeExpr L q t (variation ξ τ q t) = - deriv (noetherCurrent L ξ τ q) t := by
  -- 準備：`δ̄q` は微分できる。
  have hvar := differentiable_variation hξ hτ hq
  -- 式 (あ)：`δL = ψ · δ̄q + d/dt (p · δ̄q)`。
  -- 変分 `δ̄q` に対する Lagrange 恒等式
  have hid := lagrange_identity (hp t) (hvar t)
  -- 式 (い)：`δL + d/dt (L τ) = 0`。
  -- 積分の不変性
  have hI := hinv q hq t
  -- `J` は 2 つの項の和なので、微分も 2 つに分かれる。
  -- `d/dt J = d/dt (p · δ̄q) + d/dt (L τ)`
  have hJ : deriv (noetherCurrent L ξ τ q) t =
      deriv (fun s ↦ momentum L q s (variation ξ τ q s)) t
        + deriv (fun s ↦ L (q s, deriv q s) * τ (q s)) t :=
    deriv_add ((hp t).clm_apply (hvar t))
      (((hL.comp (hq.1.prodMk hq.2)) t).mul ((hτ.comp hq.1) t))
  -- 示したい式の `dJ/dt` を、今の 2 項に置き換える。
  rw [hJ]
  -- (あ) を (い) に代入して移項すると、`ψ · δ̄q = - dJ/dt`。`linarith` がこの足し引きを行う。
  linarith

/-! ## §2. 保存則 -/

-- ここで初めて運動方程式 `ψ = 0` を使う。`dJ/dt = - ψ · δ̄q` だから、右辺が 0 になる。
/-- **保存則（Erhaltungssatz）。** 経路 `q` に沿って Lagrange の表式が 0 なら（`q` が停留曲線なら）、
定理 I の流れ `J` は定数。 -/
theorem erhaltungssatz {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ}
    (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hinv : IsInvariant L ξ τ) {q : ℝ → E} (hq : IsRegularPath q)
    (hp : Differentiable ℝ (momentum L q)) (hψ : ∀ t, lagrangeExpr L q t = 0) (t₁ t₂ : ℝ) :
    noetherCurrent L ξ τ q t₁ = noetherCurrent L ξ τ q t₂ := by
  -- 微分がいつも 0 の関数は定数。だから `dJ/dt = 0` を示せばよい。
  refine is_const_of_deriv_eq_zero (differentiable_noetherCurrent hL hξ hτ hq hp)
    (fun t ↦ ?_) t₁ t₂
  -- 定理 I：`ψ · δ̄q = - dJ/dt`。
  have h := theoremI hL hξ hτ hinv hq hp t
  -- `ψ = 0` を入れると、`0 = - dJ/dt`。
  rw [hψ t, zero_apply] at h
  -- 符号を整理して `dJ/dt = 0`。
  linarith

/-- （`Noether.IsELSolution` の意味での）Euler–Lagrange 方程式の解では、
Lagrange の表式は 0 で、運動量は微分可能。 -/
theorem lagrangeExpr_eq_zero_of_isELSolution {L : E × E → ℝ} {q : ℝ → E}
    (hEL : IsELSolution L q) (t : ℝ) : lagrangeExpr L q t = 0 := by
  -- `momentum` は、運動方程式に出てくる `∂L/∂q̇` に別の名前をつけただけ。
  have hm : momentum L q = fun t ↦ dLdv L (q t) (deriv q t) := rfl
  -- 運動方程式で `dp/dt` を `∂L/∂q` に置き換えると、`ψ = ∂L/∂q - ∂L/∂q = 0`。
  rw [lagrangeExpr, hm, (hEL.2 t).deriv, sub_self]

-- 運動方程式は「運動量の微分は `∂L/∂q`」という主張なので、運動量が微分できることも含んでいる。
theorem differentiable_momentum_of_isELSolution {L : E × E → ℝ} {q : ℝ → E}
    (hEL : IsELSolution L q) : Differentiable ℝ (momentum L q) :=
  fun t ↦ (hEL.2 t).differentiableAt

/-- Euler–Lagrange 方程式の解について述べた保存則。 -/
theorem conservation {L : E × E → ℝ} {ξ : E → E} {τ : E → ℝ}
    (hL : Differentiable ℝ L) (hξ : Differentiable ℝ ξ) (hτ : Differentiable ℝ τ)
    (hinv : IsInvariant L ξ τ) {q : ℝ → E} (hEL : IsELSolution L q)
    (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    noetherCurrent L ξ τ q t₁ = noetherCurrent L ξ τ q t₂ :=
  -- 上の 2 つの補題で条件を確認し、保存則に入れる。
  erhaltungssatz hL hξ hτ hinv ⟨hEL.1, hq2⟩ (differentiable_momentum_of_isELSolution hEL)
    (lagrangeExpr_eq_zero_of_isELSolution hEL) t₁ t₂

/-! ## 例：古典的な保存量 -/

/-!
同じ定理に、2 種類の「ずらし方」を入れる。

* 位置だけずらす（`ξ = a`, `τ = 0`） ⇒ `J = p · a`、運動量
* 時刻だけずらす（`ξ = 0`, `τ = 1`） ⇒ `J = - (p · q̇ - L)`、エネルギーの符号違い

運動量とエネルギーは、「どこでも同じ」と「いつでも同じ」に対応する、同じ種類の量だとわかる。
-/

/-- `L (x + s • a, v) = L (x, v)` なら、空間並進 `q* = q + ε a`（`τ = 0`, `ξ = a`）で
`∫ L dt` は不変。 -/
theorem isInvariant_translation {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) :
    IsInvariant L (fun _ ↦ a) (fun _ ↦ 0) := by
  -- どんな経路 `q` と時刻 `t` についても、式 (い) が成り立つことを示す。
  intro q _ t
  -- `a` の向きにずらしても `L` は変わらないので、`∂L/∂q · a = 0`（`Examples.lean` の結果）。
  have h0 : dLdq L (q t) (deriv q t) a = 0 := by
    simpa using (isInfinitesimalSymmetry_translation hL a hinv).2 (q t) (deriv q t)
  -- 時刻はずらさないので、経路の変化 `δ̄q` は、いつも同じ矢印 `a`。
  have hv : variation (fun _ ↦ a) (fun _ ↦ (0 : ℝ)) q = fun _ ↦ a := by
    funext s; simp [variation]
  -- `a` は時間変化しないので速度の分は 0。`τ = 0` なので両端の効果も 0。残る位置の分は `h0` で 0。
  simp [variationOfF, hv, h0]

/-- 定理 I による **運動量** 保存：`J = ∂L/∂q̇ · a`。 -/
theorem momentum_conservation' {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) {q : ℝ → E} (hEL : IsELSolution L q)
    (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    momentum L q t₁ a = momentum L q t₂ a := by
  -- 今示した不変性を、保存則に入れる。
  have h := conservation hL (differentiable_const a) (differentiable_const 0)
    (isInvariant_translation hL a hinv) hEL hq2 t₁ t₂
  -- `ξ = a`, `τ = 0` を `J` の式に入れて整理すると、`J = p · a`。
  simpa [noetherCurrent, variation] using h

-- 時刻のずれでは、各時刻の `L` の値は変わる。ずれた経路では `- dL/dt` の割合で変わるが、
-- 足し合わせる範囲も同じだけずれるので、その効果 `+ dL/dt` と打ち消し合う。
/-- `t` を陽に含まない（微分可能な）任意の Lagrangian について、時間並進 `t* = t + ε`
（`τ = 1`, `ξ = 0`）で `∫ L dt` は不変。 -/
theorem isInvariant_timeTranslation {L : E × E → ℝ} (hL : Differentiable ℝ L) :
    IsInvariant L (fun _ ↦ 0) (fun _ ↦ 1) := by
  -- どんな経路 `q` と時刻 `t` についても、式 (い) が成り立つことを示す。
  intro q hq t
  -- まず `dL/dt` を求める。`L` は `t` を直接含まないので、位置と速度の変化による 2 項だけになる。
  -- d/dt L (q, q̇) = ∂L/∂q · q̇ + ∂L/∂q̇ · q̈
  have hpath : HasDerivAt (fun s ↦ (q s, deriv q s)) (deriv q t, deriv (deriv q) t) t :=
    (hq.1 t).hasDerivAt.prodMk (hq.2 t).hasDerivAt
  -- 組（位置, 速度）が（速度, 加速度）の向きに動くことを使い、`L` を連鎖律で微分する。
  have h2 : HasDerivAt (fun s ↦ L (q s, deriv q s))
      (fderiv ℝ L (q t, deriv q t) (deriv q t, deriv (deriv q) t)) t :=
    (hL _).hasFDerivAt.comp_hasDerivAt t hpath
  -- 位置の分と速度の分に分ける。
  rw [fderiv_apply_eq_dLdq_add_dLdv] at h2
  -- 位置はずらさず、時刻を 1 の割合で遅らせるので、経路の変化は `- q̇`。
  -- δ̄q = -q̇
  have hv : variation (fun _ ↦ (0 : E)) (fun _ ↦ (1 : ℝ)) q = fun s ↦ - deriv q s := by
    funext s; simp [variation]
  -- その時間微分は `- q̈`（加速度の逆向き）。
  have hn : deriv (fun s ↦ - deriv q s) t = - deriv (deriv q) t := (hq.2 t).hasDerivAt.neg.deriv
  -- 式 (い) に全部入れると、`(- ∂L/∂q · q̇ - ∂L/∂q̇ · q̈) + (∂L/∂q · q̇ + ∂L/∂q̇ · q̈)`。
  simp only [variationOfF, hv, hn, mul_one, map_neg, h2.deriv]
  -- すべて打ち消し合って 0。
  ring

/-- エネルギー `∂L/∂q̇ · q̇ - L` は、時間並進の Noether の流れの符号を反転したもの。 -/
theorem noetherCurrent_timeTranslation (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) :
    noetherCurrent L (fun _ ↦ 0) (fun _ ↦ 1) q t = - energy L q t := by
  -- `δ̄q = - q̇`, `τ = 1` を入れると、`J = - p · q̇ + L`。
  simp [noetherCurrent, variation, energy, momentum]
  -- これは `- (p · q̇ - L)`、つまりエネルギーの符号を変えたもの。
  ring

/-- 定理 I による **エネルギー** 保存。 -/
theorem energy_conservation' {L : E × E → ℝ} (hL : Differentiable ℝ L) {q : ℝ → E}
    (hEL : IsELSolution L q) (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    energy L q t₁ = energy L q t₂ := by
  -- 時間並進の不変性を保存則に入れると、`J` は一定。
  have h := conservation hL (differentiable_const 0) (differentiable_const 1)
    (isInvariant_timeTranslation hL) hEL hq2 t₁ t₂
  -- `J = - (エネルギー)` に書き換える。
  rw [noetherCurrent_timeTranslation, noetherCurrent_timeTranslation] at h
  -- `- E(t₁) = - E(t₂)` だから、`E(t₁) = E(t₂)`。
  linarith

/-! ## `Noether.Basic` の現代的な定式化との関係 -/

-- 最後に、`Basic.lean` の対称性が、このファイルの不変性の特別な場合（時刻をずらさない場合）で
-- あることを確かめる。2 つのファイルは、同じ考えを違う広さで述べている。
/-- `Noether.IsInfinitesimalSymmetry` の意味での純粋に空間的な無限小対称性（`τ = 0`）は、
Noether の意味での積分の不変性になっている。 -/
theorem isInvariant_of_isInfinitesimalSymmetry {L : E × E → ℝ} {ξ : E → E}
    (hξ : IsInfinitesimalSymmetry L ξ) : IsInvariant L ξ (fun _ ↦ 0) := by
  -- どんな経路 `q` と時刻 `t` についても、式 (い) が成り立つことを示す。
  intro q hq t
  -- `τ = 0` なので、経路の変化は `ξ (q)` だけ。
  have hv : variation ξ (fun _ ↦ (0 : ℝ)) q = fun s ↦ ξ (q s) := by
    funext s; simp [variation]
  -- その時間微分は、連鎖律で `Dξ(q) q̇`。`Basic.lean` の手順 5 と同じ計算。
  have hd : deriv (fun s ↦ ξ (q s)) t = fderiv ℝ ξ (q t) (deriv q t) :=
    ((hξ.1 (q t)).hasFDerivAt.comp_hasDerivAt t (hq.1 t).hasDerivAt).deriv
  -- 式 (い) に入れると、両端の効果は消え、`∂L/∂q · ξ + ∂L/∂q̇ · (Dξ q̇) = 0` だけが残る。
  simp only [variationOfF, hv, hd, mul_zero, deriv_const', add_zero]
  -- これは無限小対称性の条件そのもの。
  exact hξ.2 (q t) (deriv q t)

end Noether.Original
