# noether — Lean 4 + Mathlib で Noether の定理

「連続対称性があれば保存量がある」という Noether の定理を、有限次元・時間に陽に依存しない
Lagrangian の場合について Lean 4 + Mathlib で形式化したもの。`sorry` なし。
使っている公理は Lean 標準の `propext`, `Classical.choice`, `Quot.sound` のみ。

- Lean `v4.36.0` / Mathlib `v4.36.0`
- ビルド: `lake exe cache get && lake build`

## ファイル

- `Noether/Basic.lean` … 定義と本体の定理 `Noether.noether`
- `Noether/Examples.lean` … 応用（運動量・角運動量・エネルギー保存、自由粒子）
- `Noether/Original.lean` … 1918 年の原論文の議論の流れに沿った再構成（下記）
- `Noether/Action.lean` … 停留作用の原理と Euler–Lagrange 方程式の同値性（下記）

## 設定

配位空間は実ノルム空間 `E`（例えば `ℝⁿ = EuclideanSpace ℝ (Fin n)`）。
Lagrangian は `L : E × E → ℝ` で、`L (q, q̇)` と読む。

### 偏微分（`dLdq`, `dLdv`）

```lean
def dLdq (L : E × E → ℝ) (x v : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ L (x, v)).comp (ContinuousLinearMap.inl ℝ E E)
def dLdv (L : E × E → ℝ) (x v : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ L (x, v)).comp (ContinuousLinearMap.inr ℝ E E)
```

`fderiv ℝ L (x, v)` は点 `(x, v)` での全微分で、`E × E` から `ℝ` への連続線形写像
（`E × E →L[ℝ] ℝ`）。これを第 1 成分の埋め込み `inl : a ↦ (a, 0)` と合成したものが ∂L/∂q、
第 2 成分の埋め込み `inr : b ↦ (0, b)` と合成したものが ∂L/∂q̇ になる。
成分 `∂L/∂qᵢ` を並べたベクトルではなく、「方向 `w` を入れると方向微分を返す」線形汎関数
（余ベクトル）として扱うので、座標や内積を持ち出さずに済む。
運動量 `p = ∂L/∂q̇` もこの形で、`p · w` は `dLdv L x v w` と書く。

### Euler–Lagrange 方程式（仮定として与える）

```lean
def IsELSolution (L : E × E → ℝ) (q : ℝ → E) : Prop :=
  Differentiable ℝ q ∧
    ∀ t, HasDerivAt (fun t ↦ dLdv L (q t) (deriv q t)) (dLdq L (q t) (deriv q t)) t
```

`deriv q t` が速度 q̇(t)。`HasDerivAt f f' t` は「`f` は `t` で微分可能で、微分係数は `f'`」
という Mathlib の述語。ここでは `f` の値が線形汎関数なので、微分係数 `f'` も線形汎関数になる。
したがって 2 行目は d/dt (∂L/∂q̇) = ∂L/∂q そのもの。ここでは仮定にしている。停留作用の原理からの導出は `Noether/Action.lean` で証明する。

### 対称性（無限小変換）

```lean
def IsInfinitesimalSymmetry (L : E × E → ℝ) (ξ : E → E) : Prop :=
  Differentiable ℝ ξ ∧ ∀ x v, dLdq L x v (ξ x) + dLdv L x v (fderiv ℝ ξ x v) = 0
```

ベクトル場 `ξ`（変分 δq = ξ(q)）で点を `x ↦ x + ε ξ(x)` と動かすと、速度は
`v ↦ v + ε Dξ(x) v` と動く。条件は「そのとき L の 1 次の変化がゼロ」、つまり
`∂L/∂q · ξ + ∂L/∂q̇ · (Dξ v) = 0` を言っている。

### Noether チャージと定理

```lean
def noetherCharge (L : E × E → ℝ) (ξ : E → E) (q : ℝ → E) (t : ℝ) : ℝ :=
  dLdv L (q t) (deriv q t) (ξ (q t))

theorem noether {L : E × E → ℝ} {ξ : E → E} {q : ℝ → E}
    (hEL : IsELSolution L q) (hξ : IsInfinitesimalSymmetry L ξ) (t₁ t₂ : ℝ) :
    noetherCharge L ξ q t₁ = noetherCharge L ξ q t₂
```

読み方: `q` が EL 方程式の解で `ξ` が対称性なら、どの 2 時刻でも Q = (∂L/∂q̇)·δq は同じ値になる。

証明は 3 行ほどしかない。
1. 連鎖律で d/dt ξ(q t) = Dξ(q t) q̇(t)（`HasFDerivAt.comp_hasDerivAt`）。
2. 「線形汎関数 × ベクトル」の積の微分（`HasDerivAt.clm_apply`）で
   Q' = (d/dt p)·ξ + p·(d/dt ξ)。EL 方程式から = ∂L/∂q·ξ + ∂L/∂q̇·(Dξ q̇) となり、対称性の条件で 0。
3. 導関数が恒等的に 0 の関数は定数（`is_const_of_deriv_eq_zero`）。

## 応用（`Noether/Examples.lean`）

- `momentum_conservation`: `L (x + s • a, v) = L (x, v)`（a 方向の並進不変）なら
  `∂L/∂q̇ · a` が保存する。`ξ = a`（定数ベクトル場）として本体の定理を適用している。
- `linear_symmetry_conservation`: 線形写像の 1 パラメータ族 `φ s`（`φ 0 = id`、
  s = 0 での微分が `A`）で `L (φ s x, φ s v) = L (x, v)` なら、`∂L/∂q̇ · (A q)` が保存する。
  回転なら角運動量。
- 粒子の Lagrangian `particleLagrangian m V (x, v) = m/2 ‖v‖² - V x`（内積空間）:
  - `dLdv_particleLagrangian`: `∂L/∂q̇ · w = m ⟪v, w⟫`（運動量 = m q̇）
  - `particle_momentum_conservation`: V が a 方向に並進不変なら `m ⟪q̇, a⟫` が保存
  - `free_particle_velocity_const`: V = 0, m ≠ 0 なら速度一定（全方向の運動量保存から）
  - `particle_angular_momentum_conservation`: φ s が等長で V が φ 不変なら `m ⟪q̇, A q⟫` が保存
- `energy_conservation`: L が t に陽に依存しない（時間並進不変）なら、C² 級の解に沿って
  エネルギー `E = ∂L/∂q̇ · q̇ - L` が保存する。

## 原論文に沿った再構成（`Noether/Original.lean`）

E. Noether, *Invariante Variationsprobleme* (1918) の §1–§2 の筋道を、独立変数 1 個（x = t）、
従属変数 q(t) ∈ E、1 階の Lagrangian L(q, q̇) の場合に落としたもの。この設定では論文の Div は d/dt になる。

1. **変分 δ̄u（§1）** `variation ξ τ q`: 無限小変換 t* = t + ετ, q* = q + εξ が経路に引き起こす変分
   δ̄q = ξ − q̇τ。Noether が Δ ではなく δ̄ を使うのは、δ̄ が微分と可換だから。
2. **Lagrange 恒等式（§1）** `lagrange_identity`: δf = Σψᵢδuᵢ + Div A の 1 次元版
   δL = ψ·δq + d/dt(∂L/∂q̇·δq)。ここで `lagrangeExpr` ψ = ∂L/∂q − d/dt ∂L/∂q̇ は Noether の
   「Lagrange の表式」。解に限らず、すべての経路で成り立つ恒等式。
3. **積分の不変性（§2）** `IsInvariant L ξ τ`: ∫L dt が変換群で不変であることを 1 次で表した
   δ̄f + Div(f·Δx) = 0 を、すべての経路について要請する。
4. **定理 I（§2、ρ = 1）** `theoremI`: 不変なら ψ·δ̄q = −d/dt J。
   J = ∂L/∂q̇·δ̄q + Lτ（`noetherCurrent`）で、これもすべての経路で成り立つ恒等式。
5. **保存則（Erhaltungssätze）** `erhaltungssatz` / `conservation`: 解の上では ψ = 0 なので、J は定数。
6. **古典的な例**: 空間並進（τ = 0, ξ = a）から運動量（`momentum_conservation'`）。
   時間並進（τ = 1, ξ = 0）は、L が時刻 t を直接含まなければ自動的に不変（`isInvariant_timeTranslation`）で、
   J = −(∂L/∂q̇·q̇ − L) からエネルギー保存（`energy_conservation'`）が出る。
   `Basic.lean` の形とは違い、エネルギーも同じ定理 I から得られる。
7. **現代版との関係**: `isInvariant_of_isInfinitesimalSymmetry` は、`Basic.lean` の無限小対称性が
   τ = 0 の場合の不変性になっていることを示す。

扱っていないもの: 定理 II（無限群。場、つまり独立変数が複数の場合に意味を持つ）、
逆定理（§3 以降）、発散対称性（Bessel-Hagen 1921）。

## 停留作用の原理との関係（`Noether/Action.lean`）

作用 `S[q] = ∫ L(q, q̇) dt` が、両端を固定したどんな滑らかな変分 η についても停留する
（ε ↦ S[q + εη] の ε = 0 での微分が 0）ことを `IsStationary L q` とする。L と q が C² 級のとき:

- `hasDerivAt_action`: 作用の第 1 変分は `∫ (∂L/∂q·η + ∂L/∂q̇·η̇) dt`
- `integral_variationOfF`: 部分積分（`lagrange_identity` を積分したもの）
- `eq_zero_of_integral_eq_zero`: 変分法の基本補題
- `isELSolution_iff_isStationary`: Euler–Lagrange 方程式 ⇔ 停留作用の原理
- `noether_of_isStationary`: 停留作用の原理から出発した Noether の定理

## 範囲と制限

- 本体の定理は対称性を無限小（1 次）の形で仮定している。有限変換の族からこの条件を導く部分は、
  並進と線形変換の族（回転など）について証明した。一般の非線形な族では混合偏微分の交換が要るので、
  今回は扱っていない。
- 本体の定理 `noether` では EL 方程式を仮定する。停留作用の原理との同値性は、L と q が C² 級の場合に証明した。
- L は時間に陽に依存しない場合のみ扱う。
