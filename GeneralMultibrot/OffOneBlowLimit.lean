/-
Actual stationary limit mass inequalities on locally uniform
inverse branch limits. The defect is controlled on genuine open
disks, then passed through the product filter and vanishing mass.
-/
module
public import GeneralMultibrot.OffOneBlowMass
public import GeneralMultibrot.PolynomialQuadraticInvariant

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex MeasureTheory
open scoped BigOperators Real
namespace GeneralMultibrot.UnboundedA2.OffOneBlow
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open UnboundedNearNeutralExtraction
variable [Deg : CuspDegree] (S : OffOneBlow)
set_option maxHeartbeats 2000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def pull (J q : ℂ→ℂ) (x : ℂ) : ℂ := q (J x)*deriv J x^2

theorem notMem (x : ℂ) : ∀ᶠ y in 𝓝[≠] x,y∉S.E :=
  OffOneInverseLimitTools.ev_notMem S.closed S.disc x

theorem countable : S.E.Countable :=
  (HereditarilyLindelofSpace.isLindelof S.E).countable_of_isDiscrete S.disc

theorem preconnected : IsPreconnected S.Eᶜ :=
  (S.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected

theorem qt_tendsto {x : ℂ} (hx : x∉S.E) :
    Tendsto (fun v : ℕ × ℂ =>S.qn v.1 v.2/S.N v.1)
      ((S.𝒰 : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (S.q x)) :=
  tlu_tendsto S.closed.isOpen_compl S.conv S.diffQ.continuousOn hx

theorem pull_tendsto {V : Set ℂ} (hV : IsOpen V) {I : ℕ→ℂ→ℂ} {J : ℂ→ℂ}
    (hI : ∀ᶠ n in S.𝒰,DifferentiableOn ℂ (I n) V)
    (hconv : TendstoLocallyUniformlyOn I J S.𝒰 V)
    {x : ℂ} (hx : x∈V) (hJx : J x∉S.E) :
    Tendsto (fun v : ℕ × ℂ =>pull (I v.1) (S.qn v.1) v.2/S.N v.1)
      ((S.𝒰 : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (pull J S.q x)) := by
  have hd := hconv.differentiableOn hI hV
  have tk := tlu_tendsto hV hconv hd.continuousOn hx
  have td := tlu_tendsto hV (hconv.deriv hI hV) (hd.deriv hV).continuousOn hx
  have tQ := tendsto_comp2 (F:=fun n y=>S.qn n y/S.N n)
    (S.qt_tendsto hJx) tk
  exact (tQ.mul (td.pow 2)).congr (fun v=>by dsimp [pull];rw [div_mul_eq_mul_div])

/-- The triangle defect of a single inverse branch vanishes at the
actual limiting point, so the pullback ratio is real nonnegative. -/
theorem limit_one_ratio {x : ℂ} {r C : ℝ} {I : ℕ→ℂ→ℂ} {J : ℂ→ℂ}
    (hI : ∀ᶠ n in S.𝒰,BD (S.B n) (S.k n) (S.α n) (S.γ n) C x r (I n))
    (hconv : TendstoLocallyUniformlyOn I J S.𝒰 (ball x r))
    {v : ℂ} (hv : v∈ball x r) (hve : v∉S.E) (hJv : J v∉S.E) :
    (pull J S.q v / S.q v).im=0 ∧ 0≤(pull J S.q v / S.q v).re := by
  have hO : IsOpen (ball x r∩S.Eᶜ) := isOpen_ball.inter S.closed.isOpen_compl
  obtain ⟨a,ha,haO⟩ := Metric.isOpen_iff.1 hO v ⟨hv,hve⟩
  let t := a/4
  have ht : 0<t := by positivity
  have hsub : closedBall v (2*t)⊆ball x r∩S.Eᶜ :=
    (closedBall_subset_ball (by dsimp [t];linarith)).trans haO
  obtain ⟨ν,G,hG⟩ := S.one_defect ht (hsub.trans inter_subset_right) I
    (hI.mono fun n hn=>hn.mono (ball_subset_closedBall.trans (hsub.trans inter_subset_left)))
  have tp := S.pull_tendsto isOpen_ball (hI.mono fun n hn=>hn.diff) hconv hv hJv
  have tq := S.qt_tendsto hve
  have hdef := defect_lim (l:=(S.𝒰 : Filter ℕ)) (V:=ball v t) isOpen_ball
    (A:=S.qn) (P:=fun n y=>pull (I n) (S.qn n) y) S.one_le (mem_ball_self ht)
    tq tp hG (by simpa using S.mass_zero.const_mul (ν:ℝ))
  rw [add_comm ‖_ - _‖] at hdef
  by_cases hq : S.q v=0
  · simp [hq]
  · have hh := (ratio_of_defect hq hdef).1
    rw [hh]
    exact ⟨Complex.ofReal_im _,by rw [Complex.ofReal_re];positivity⟩

/-- If the limits differ at a point, both branches are genuinely
different on a single physical neighbourhood for eventually all
indices. Their limiting total mass is then at most the terminal mass. -/
theorem limit_two_mass {x₁ x₂ : ℂ} {r₁ r₂ C₁ C₂ : ℝ}
    {I₁ I₂ : ℕ→ℂ→ℂ} {J₁ J₂ : ℂ→ℂ}
    (hI₁ : ∀ᶠ n in S.𝒰,BD (S.B n) (S.k n) (S.α n) (S.γ n) C₁ x₁ r₁ (I₁ n))
    (hI₂ : ∀ᶠ n in S.𝒰,BD (S.B n) (S.k n) (S.α n) (S.γ n) C₂ x₂ r₂ (I₂ n))
    (hconv₁ : TendstoLocallyUniformlyOn I₁ J₁ S.𝒰 (ball x₁ r₁))
    (hconv₂ : TendstoLocallyUniformlyOn I₂ J₂ S.𝒰 (ball x₂ r₂))
    {v : ℂ} (hv₁ : v∈ball x₁ r₁) (hv₂ : v∈ball x₂ r₂)
    (hve : v∉S.E) (hJ₁v : J₁ v∉S.E) (hJ₂v : J₂ v∉S.E)
    (hne : J₁ v≠J₂ v) :
    ‖pull J₁ S.q v‖+‖pull J₂ S.q v‖≤‖S.q v‖ := by
  have hd₁ := hconv₁.differentiableOn (hI₁.mono fun n hn=>hn.diff) isOpen_ball
  have hd₂ := hconv₂.differentiableOn (hI₂.mono fun n hn=>hn.diff) isOpen_ball
  have tI₁ := tlu_tendsto isOpen_ball hconv₁ hd₁.continuousOn hv₁
  have tI₂ := tlu_tendsto isOpen_ball hconv₂ hd₂.continuousOn hv₂
  have he := (tI₁.sub tI₂).eventually_ne (sub_ne_zero.2 hne)
  obtain ⟨A,hA,W,hW,hAW⟩ := eventually_prod_iff.1 he
  have hO : IsOpen (ball x₁ r₁∩ball x₂ r₂∩S.Eᶜ) :=
    (isOpen_ball.inter isOpen_ball).inter S.closed.isOpen_compl
  obtain ⟨a,ha,haO⟩ := Metric.eventually_nhds_iff_ball.1
    (Filter.Eventually.and (hO.mem_nhds ⟨⟨hv₁,hv₂⟩,hve⟩) hW)
  let t := a/4
  have ht : 0<t := by positivity
  have hsub : closedBall v (2*t)⊆ball v a := closedBall_subset_ball (by dsimp [t];linarith)
  have hsub₁ : ball v (2*t)⊆ball x₁ r₁ := fun w hw=>(haO w (hsub (ball_subset_closedBall hw))).1.1.1
  have hsub₂ : ball v (2*t)⊆ball x₂ r₂ := fun w hw=>(haO w (hsub (ball_subset_closedBall hw))).1.1.2
  have hE : closedBall v (2*t)⊆S.Eᶜ := fun w hw=>(haO w (hsub hw)).1.2
  obtain ⟨ν,G,hG⟩ := S.two_defect ht hE I₁ I₂ (hI₁.mono fun n hn=>hn.mono hsub₁)
    (hI₂.mono fun n hn=>hn.mono hsub₂)
  have tp₁ := S.pull_tendsto isOpen_ball (hI₁.mono fun n hn=>hn.diff) hconv₁ hv₁ hJ₁v
  have tp₂ := S.pull_tendsto isOpen_ball (hI₂.mono fun n hn=>hn.diff) hconv₂ hv₂ hJ₂v
  have tq := S.qt_tendsto hve
  let F := fun n y=>max 0 (‖pull (I₁ n) (S.qn n) y/(S.N n:ℂ)‖+
      ‖pull (I₂ n) (S.qn n) y/(S.N n:ℂ)‖-‖S.qn n y/(S.N n:ℂ)‖)
  have hF : Tendsto (fun w : ℕ × ℂ =>F w.1 w.2) ((S.𝒰 : Filter ℕ)×ˢ𝓝 v)
      (𝓝 (max 0 (‖pull J₁ S.q v‖+‖pull J₂ S.q v‖-‖S.q v‖))) :=
    tendsto_const_nhds.max ((tp₁.norm.add tp₂.norm).sub tq.norm)
  have hbound : ∀ᶠ n in S.𝒰,IntegrableOn (G n) (ball v t) ∧
      ∫ y in ball v t,G n y≤ν*S.mass n ∧ ∀ y∈ball v t,F n y≤G n y := by
    filter_upwards [hA,hG] with n hn hg
    refine ⟨hg.1,hg.2.1,?_⟩
    intro y hy
    have hy' : y∈ball v a := ball_subset_ball (by dsimp [t];linarith) hy
    have hdistinct : I₁ n y≠I₂ n y := sub_ne_zero.1 (hAW hn (haO y hy').2)
    obtain ⟨hG0,hGG⟩ := hg.2.2 y hy
    have hN0 : 0<S.N n := one_pos.trans_le (S.one_le n)
    specialize hGG hdistinct
    change ‖pull (I₁ n) (S.qn n) y‖+‖pull (I₂ n) (S.qn n) y‖-‖S.qn n y‖≤G n y at hGG
    apply max_le hG0
    rw [norm_div,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hN0.le,←add_div,←sub_div]
    exact (div_le_div_of_nonneg_right hGG hN0.le).trans (div_le_self hG0 (S.one_le n))
  have h0 := zero_of_integral isOpen_ball (mem_ball_self ht) hF
    (Eventually.of_forall fun n y hy=>le_max_left _ _) hbound
    (by simpa using S.mass_zero.const_mul ν)
  linarith [le_max_right 0 (‖pull J₁ S.q v‖+‖pull J₂ S.q v‖-‖S.q v‖)]

end GeneralMultibrot.UnboundedA2.OffOneBlow
