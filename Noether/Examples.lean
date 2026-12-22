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

/-!
## このファイルの役割

`Basic.lean` で「対称性 ⇒ 保存量」という一般の仕組みを示した。ここでは具体的な対称性を入れ、
どんな保存量が出てくるかを見る。

* どこでも同じ（平行移動） ⇒ 運動量
* どの向きでも同じ（回転） ⇒ 角運動量
* いつでも同じ（時間をずらす） ⇒ エネルギー

1 と 2 の議論は、いつも同じ 3 段階で進む。

1. 有限の大きさ `s` だけ動かしても `L` は変わらない、と仮定する（目で見てわかる対称性）。
2. `s` で微分し、「少しだけ動かしたときの変化の割合は 0」に直す（無限小対称性）。
3. `Basic.lean` の `noether` に入れる。

段階 2 で `s` について微分できることが、「連続的」な対称性を必要とする理由である。
-/

noncomputable section

namespace Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- 段階 2 の心臓部。`γ s` は、パラメータ `s` を増やすにつれて動く点（位置と速度の組）。
-- 動いても `L` の値が変わらないなら、動き出す向き `w` への `L` の変化の割合は 0 である。
-- 証明では、同じ関数 `s ↦ L (γ s)` の微分を 2 通りに計算して比べる。
/-- `s ↦ L (γ s)` が定数で、`γ` の `0` における速度が `w` なら、`DL (γ 0) w = 0`。 -/
theorem fderiv_apply_eq_zero_of_const {L : E × E → ℝ} {p : E × E} (hL : DifferentiableAt ℝ L p)
    {γ : ℝ → E × E} {w : E × E} (hγ : HasDerivAt γ w 0) (hγ0 : γ 0 = p)
    (hconst : ∀ s, L (γ s) = L p) : fderiv ℝ L p w = 0 := by
  -- 計算 1：連鎖律によれば、微分は「`L` の、向き `w` への変化の割合」。
  have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  -- 一方、仮定によれば `s ↦ L (γ s)` は `s` によらない定数関数である。
  have hfun : (L ∘ γ) = fun _ ↦ L p := funext hconst
  -- そこで計算 1 の関数を、定数関数に書き換える。
  rw [hfun] at h
  -- 計算 2：定数関数の微分は 0。微分係数は 1 つに決まるので、2 つの答えは等しい。
  exact h.unique (hasDerivAt_const 0 _)

/-! ## 1. 並進と運動量 -/

/-!
空間のどこでも法則が同じなら、`a` の向きにずらしても `L` は変わらない。このとき「場所による
`L` の違い」が `a` の向きにはなく、その向きの運動量を変える原因もない。
-/

/-- すべての並進 `x ↦ x + s • a` のもとで不変なら、定ベクトル場 `a` は無限小対称性である。 -/
theorem isInfinitesimalSymmetry_translation {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) :
    IsInfinitesimalSymmetry L (fun _ ↦ a) := by
  -- 示すことは 2 つ。「ずらす向き」が定数の矢印 `a` なので、微分できることは明らか。
  -- 残るのは、`L` の変化の割合が 0 であること。
  refine ⟨differentiable_const a, fun x v ↦ ?_⟩
  -- 位置だけを `x + s a` と動かし、速度 `v` はそのままにする。動き出す向きは `(a, 0)`。
  have hpath : HasDerivAt (fun s : ℝ ↦ (x + s • a, v)) (a, 0) 0 := by
    -- 位置の部分：`x + s a` を `s` で微分すると `a`。
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    -- 速度の部分：`v` は `s` によらないので、微分は 0。2 つを組にする。
    exact h1.prodMk (hasDerivAt_const 0 v)
  -- この動きで `L` は変わらない（`hinv`）。先ほどの補題から、向き `(a, 0)` への変化の割合は 0。
  have h0 := fderiv_apply_eq_zero_of_const (hL (x, v)) hpath (by simp) (fun s ↦ hinv s x v)
  -- それを位置の分と速度の分に分ける。速度は動かしていないので後者は消え、`∂L/∂q · a = 0` が残る。
  rw [fderiv_apply_eq_dLdq_add_dLdv, map_zero, add_zero] at h0
  -- 示したい式でも、定数の矢印 `a` の微分は 0 なので、速度の分は消える。残りは今の `h0`。
  simp [h0]

/-- **運動量保存則。** `L` が `a` 方向の並進で不変なら、
運動量の成分 `p · a = ∂L/∂q̇ (q, q̇) · a` は保存される。 -/
theorem momentum_conservation {L : E × E → ℝ} (hL : Differentiable ℝ L) (a : E)
    (hinv : ∀ (s : ℝ) x v, L (x + s • a, v) = L (x, v)) {q : ℝ → E} (hEL : IsELSolution L q)
    (t₁ t₂ : ℝ) :
    dLdv L (q t₁) (deriv q t₁) a = dLdv L (q t₂) (deriv q t₂) a :=
  -- 「`a` の向きの平行移動は無限小対称性」とわかったので、Noether の定理に入れるだけ。
  -- 保存量 `p · ξ` は、`ξ = a` だから `p · a`、つまり `a` の向きの運動量になる。
  noether hEL (isInfinitesimalSymmetry_translation hL a hinv) t₁ t₂

/-! ## 2. 線形写像の 1 パラメータ族（例：回転） -/

/-!
回転を思い浮かべるとよい。`φ s` は「角度 `s` だけ回す」操作で、`φ 0` は何もしない操作。
`A` は回し始めの速さで、`A x` は点 `x` が動き出す向き（円の接線の向き）を表す。
平行移動との違いは、回すと位置だけでなく速度の矢印も一緒に回ること。
-/

/-- `φ : ℝ → (E →L[ℝ] E)` を、`φ 0 = id` かつ `d/ds φ s |_{s=0} = A` を満たす線形写像の族とする。
すべての `s` で `L (φ s x, φ s v) = L (x, v)` なら
（変換は速度にはその微分で作用し、それは `φ s` 自身である）、生成子 `A` は無限小対称性である。 -/
theorem isInfinitesimalSymmetry_of_linear_family {L : E × E → ℝ} (hL : Differentiable ℝ L)
    (φ : ℝ → E →L[ℝ] E) (A : E →L[ℝ] E) (hφ0 : φ 0 = ContinuousLinearMap.id ℝ E)
    (hφ : HasDerivAt φ A 0) (hinv : ∀ (s : ℝ) x v, L (φ s x, φ s v) = L (x, v)) :
    IsInfinitesimalSymmetry L A := by
  -- ずらす向きは `ξ x = A x`。`A` は比例的な規則なので微分できる。残りは変化の割合が 0 であること。
  refine ⟨A.differentiable, fun x v ↦ ?_⟩
  -- どの矢印 `y` についても、`φ s y` は `s = 0` で `A y` の向きに動き出す。
  -- この後、これを位置 `x` と速度 `v` の両方に使う。
  have hx : ∀ y : E, HasDerivAt (fun s ↦ φ s y) (A y) 0 := fun y ↦ by
    simpa using hφ.clm_apply (hasDerivAt_const (0 : ℝ) y)
  -- 位置と速度を一緒に `(φ s x, φ s v)` と動かす。動き出す向きは `(A x, A v)`。
  have h0 := fderiv_apply_eq_zero_of_const (hL (x, v)) ((hx x).prodMk (hx v))
    -- `s = 0` では元の `(x, v)` にいて、どの `s` でも `L` は同じ（`hinv`）。だから変化の割合は 0。
    (by simp [hφ0]) (fun s ↦ hinv s x v)
  -- 位置の分と速度の分に分けると、`∂L/∂q · (A x) + ∂L/∂q̇ · (A v) = 0`。
  rw [fderiv_apply_eq_dLdq_add_dLdv] at h0
  -- 比例的な規則 `A` の微分は `A` 自身。だから今の式が、そのまま無限小対称性の条件になる。
  simpa [ContinuousLinearMap.fderiv] using h0

/-- **線形対称性の Noether チャージの保存**（`φ s` が回転なら角運動量）：
`∂L/∂q̇ (q, q̇) · (A q)` は保存される。 -/
theorem linear_symmetry_conservation {L : E × E → ℝ} (hL : Differentiable ℝ L)
    (φ : ℝ → E →L[ℝ] E) (A : E →L[ℝ] E) (hφ0 : φ 0 = ContinuousLinearMap.id ℝ E)
    (hφ : HasDerivAt φ A 0) (hinv : ∀ (s : ℝ) x v, L (φ s x, φ s v) = L (x, v))
    {q : ℝ → E} (hEL : IsELSolution L q) (t₁ t₂ : ℝ) :
    dLdv L (q t₁) (deriv q t₁) (A (q t₁)) = dLdv L (q t₂) (deriv q t₂) (A (q t₂)) :=
  -- あとは Noether の定理に入れるだけ。保存量は、運動量の「回る向き」の成分 `p · (A q)`。
  noether hEL (isInfinitesimalSymmetry_of_linear_family hL φ A hφ0 hφ hinv) t₁ t₂

/-! ## 3. ポテンシャル中の粒子 -/

/-!
ここまでの `L` は一般の関数だった。ここでは、高校の力学に出てくる
「運動エネルギー − 位置エネルギー」を入れ、保存量が見慣れた形になることを確かめる。
`inner ℝ v w` は内積 `v · w`、`‖v‖` は速さを表す。
-/

section Particle

-- 運動エネルギーに速さの 2 乗が出てくるので、内積のある空間で考える。
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

-- `p` は組（位置, 速度）で、`p.1` が位置、`p.2` が速度。
/-- `L (x, v) = m/2 ‖v‖² - V x`。 -/
def particleLagrangian (m : ℝ) (V : F → ℝ) (p : F × F) : ℝ := m / 2 * ‖p.2‖ ^ 2 - V p.1

-- この `L` の微分を計算する。1 変数なら、`m v²/2 - V(x)` を `v` で微分して `m v`、
-- `x` で微分して `-V'(x)` を得る計算にあたる。
theorem hasFDerivAt_particleLagrangian (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) (p : F × F) :
    HasFDerivAt (particleLagrangian m V)
      ((m / 2) • (2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ F F)
        - (fderiv ℝ V p.1).comp (ContinuousLinearMap.fst ℝ F F)) p := by
  -- 運動エネルギーの部分：`‖v‖²` の微分は、向き `w` に対して `2 (v · w)`。`(v²)' = 2v` の一般化。
  have hk : HasFDerivAt (fun p : F × F ↦ ‖p.2‖ ^ 2)
      ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ F F)) p :=
    (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd
  -- 位置エネルギーの部分：位置だけの関数なので、位置の動きだけが効く。
  have hv : HasFDerivAt (fun p : F × F ↦ V p.1)
      ((fderiv ℝ V p.1).comp (ContinuousLinearMap.fst ℝ F F)) p :=
    (hV p.1).hasFDerivAt.comp p hasFDerivAt_fst
  -- 前者を `m/2` 倍して、後者を引く。
  exact (hk.const_mul (m / 2)).sub hv

theorem differentiable_particleLagrangian (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) :
    Differentiable ℝ (particleLagrangian m V) :=
  -- 微分が具体的に求まったのだから、もちろん微分できる。
  fun p ↦ (hasFDerivAt_particleLagrangian m hV p).differentiableAt

/-- 粒子の Lagrangian では運動量は `p = m q̇`：`∂L/∂q̇ (x, v) · w = m ⟪v, w⟫`。 -/
theorem dLdv_particleLagrangian (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) (x v w : F) :
    dLdv (particleLagrangian m V) x v w = m * inner ℝ v w := by
  -- 運動量の定義に、今計算した `L` の微分を入れる。
  rw [dLdv, (hasFDerivAt_particleLagrangian m hV (x, v)).fderiv]
  -- 速度だけを `w` の向きに変えるので、位置エネルギーの項は消え、`m/2 · 2 (v · w)` が残る。
  simp
  -- 数の計算で `m (v · w)` になる。
  ring

/-- ポテンシャルが `a` 方向の並進で不変なら、運動量の成分 `m ⟪q̇, a⟫` は保存される。 -/
theorem particle_momentum_conservation (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V) (a : F)
    (hVinv : ∀ (s : ℝ) x, V (x + s • a) = V x) {q : ℝ → F}
    (hEL : IsELSolution (particleLagrangian m V) q) (t₁ t₂ : ℝ) :
    m * inner ℝ (deriv q t₁) a = m * inner ℝ (deriv q t₂) a := by
  -- 運動エネルギーは位置によらず、`V` は `a` の向きにずらしても同じ。だから `L` も変わらず、
  -- 第 1 節の運動量保存が使える。
  have h := momentum_conservation (differentiable_particleLagrangian m hV) a
    (fun s x v ↦ by simp [particleLagrangian, hVinv]) hEL t₁ t₂
  -- 保存量 `∂L/∂q̇ · a` を、具体的な形 `m (q̇ · a)` に書き直す。
  simpa only [dLdv_particleLagrangian m hV] using h

/-!
力が働かなければ、空間はどの向きにも一様である。すると、すべての向きの運動量が保存され、
速度の矢印全体が変わらない。慣性の法則を「空間の一様さ」から読み取ったことになる。
-/

/-- **自由粒子**（`V = 0`, `m ≠ 0`）：速度は一定である（Newton の第 1 法則）。
すべての方向の運動量保存から導く。 -/
theorem free_particle_velocity_const {m : ℝ} (hm : m ≠ 0) {q : ℝ → F}
    (hEL : IsELSolution (particleLagrangian m (fun _ ↦ 0)) q) (t₁ t₂ : ℝ) :
    deriv q t₁ = deriv q t₂ := by
  -- 2 つの矢印が等しいことは、「どんな向き `a` との内積も等しい」ことで示せる。そこで `a` を 1 つとる。
  refine ext_inner_right ℝ fun a ↦ ?_
  -- 位置エネルギーはいつも 0 なので、どの向きにずらしても同じ。`a` の向きの運動量は保存される。
  have h := particle_momentum_conservation m (differentiable_const 0) a (fun _ _ ↦ rfl) hEL t₁ t₂
  -- 両辺を `m`（0 ではない）で割れば、速度の `a` 成分が等しいことがわかる。
  exact mul_left_cancel₀ hm h

/-- 運動エネルギー項とポテンシャルがともに線形等長写像の族 `φ s` で不変なら
（例：回転と中心力ポテンシャル `V`）、`m ⟪q̇, A q⟫`（角運動量の成分）は保存される。 -/
theorem particle_angular_momentum_conservation (m : ℝ) {V : F → ℝ} (hV : Differentiable ℝ V)
    (φ : ℝ → F →L[ℝ] F) (A : F →L[ℝ] F) (hφ0 : φ 0 = ContinuousLinearMap.id ℝ F)
    (hφ : HasDerivAt φ A 0) (hisom : ∀ s v, ‖φ s v‖ = ‖v‖) (hVinv : ∀ s x, V (φ s x) = V x)
    {q : ℝ → F} (hEL : IsELSolution (particleLagrangian m V) q) (t₁ t₂ : ℝ) :
    m * inner ℝ (deriv q t₁) (A (q t₁)) = m * inner ℝ (deriv q t₂) (A (q t₂)) := by
  -- 回転は長さを変えないので（`hisom`）、運動エネルギーは同じ。位置エネルギーも同じ（`hVinv`）。
  -- だから `L` は回転で変わらず、第 2 節の保存則が使える。
  have h := linear_symmetry_conservation (differentiable_particleLagrangian m hV) φ A hφ0 hφ
    (fun s x v ↦ by simp [particleLagrangian, hisom, hVinv]) hEL t₁ t₂
  -- 保存量を `m (q̇ · A q)` に書き直す。平面で `A` が 90 度回転なら、`m (x ẏ - y ẋ)`、
  -- つまり面積速度の `2m` 倍である。Kepler の第 2 法則（面積速度一定）も同じ仕組みで成り立つ。
  -- （ただし万有引力の `V` は中心で定義できないので、この定理の仮定 `hV` にそのままは当てはまらない。）
  simpa only [dLdv_particleLagrangian m hV] using h

end Particle

/-! ## 4. 時間並進不変性とエネルギー -/

/-!
`L` が時刻 `t` を直接含まない（今日も明日も同じ法則）とする。`L` の値は粒子が動けば変わるが、
その原因は位置と速度の変化だけである。すると `p · q̇` の増え方と `L` の増え方がぴったり一致し、
差 `p · q̇ - L` は変わらない。普通の粒子なら `m v² - (m v²/2 - V) = m v²/2 + V` で、
運動エネルギーと位置エネルギーの和になる。

ここでは `noether` を使わず、直接計算する。時間をずらす操作は「位置をずらす矢印 `ξ`」の形では
書けないためである。`Original.lean` では、時間のずれも含めた形で、これも同じ定理から導く。
-/

/-- エネルギー（経路に沿った Hamiltonian）`E(t) = ∂L/∂q̇ (q, q̇) · q̇ - L (q, q̇)`。 -/
def energy (L : E × E → ℝ) (q : ℝ → E) (t : ℝ) : ℝ :=
  dLdv L (q t) (deriv q t) (deriv q t) - L (q t, deriv q t)

/-- **エネルギー保存則。** 自励的な Lagrangian（`t` を陽に含まない、つまり時間並進で不変）では、
エネルギーは任意の `C²` 級の解に沿って一定である。 -/
theorem energy_conservation {L : E × E → ℝ} (hL : Differentiable ℝ L) {q : ℝ → E}
    (hEL : IsELSolution L q) (hq2 : Differentiable ℝ (deriv q)) (t₁ t₂ : ℝ) :
    energy L q t₁ = energy L q t₂ := by
  -- 目標：どの時刻でも、エネルギーの変化の速さは 0。
  have hd : ∀ t, HasDerivAt (energy L q) 0 t := by
    intro t
    -- 速度 `q̇` も時間で微分できると仮定している。その微分が加速度 `q̈`。
    have hq' : HasDerivAt (deriv q) (deriv (deriv q) t) t := (hq2 t).hasDerivAt
    -- `E = p · q̇ - L` の第 1 項の変化の速さ。運動方程式 `dp/dt = ∂L/∂q` をここで使う。
    -- d/dt [p(t) (q̇ t)] = ∂L/∂q · q̇ + p · q̈        （積の微分法則 + EL）
    have h1 := (hEL.2 t).clm_apply hq'
    -- 第 2 項 `L` の変化の速さ。`L` は `t` を直接含まないので、位置と速度の変化による 2 項だけになる。
    -- もし `L` が `t` を直接含めば、ここに余分な項が現れて、下の打ち消しは成り立たない。
    -- d/dt L (q, q̇) = ∂L/∂q · q̇ + ∂L/∂q̇ · q̈       （連鎖律）
    -- まず、組（位置, 速度）は（速度, 加速度）の向きに動く。
    have hpath : HasDerivAt (fun t ↦ (q t, deriv q t)) (deriv q t, deriv (deriv q) t) t :=
      (hEL.1 t).hasDerivAt.prodMk hq'
    -- その動きに沿って `L` を微分する（連鎖律）。
    have h2 := (hL (q t, deriv q t)).hasFDerivAt.comp_hasDerivAt t hpath
    -- 位置の分と速度の分に分ける。
    rw [fderiv_apply_eq_dLdq_add_dLdv] at h2
    -- `h1` と `h2` の右辺はまったく同じ式。引き算すると 0 になる。
    have h := h1.sub h2
    -- 同じものどうしの差は 0。
    rw [sub_self] at h
    exact h
  -- 変化の速さがいつも 0 なので、エネルギーは一定。`Basic.lean` の手順 6 と同じ締めくくり。
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₂

end Noether
