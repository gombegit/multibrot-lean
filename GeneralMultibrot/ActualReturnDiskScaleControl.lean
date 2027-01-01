/- The genuine proper degree-d normalized return has source
conformal radius comparable to the physical parent diameter.
Only its actual compact invariant set and actual Riemann charts
are used. -/
module
public import GeneralMultibrot.ActualDiskCutRadius
public import GeneralMultibrot.ActualUniqueVisitReturnPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedChartDistortion
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_return_disk_scale_control {d:ℕ}(hd:0<d){K U V:Set ℂ}
    (hK:IsBounded K)(hKn:K.Nontrivial)(hKU:K⊆U)(hKV:K⊆V)
    {F:ℂ→ℂ}(hMap:MapsTo F U V)(hFK:F '' K=K)
    {b:ℂ}(hb:b∈K)
    (C₁:DiskCoordinates U b)(C₂:DiskCoordinates V (F b))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPower:∀z∈ball (0:ℂ) 1,C₂.ψ (F (C₁.φ z))=ω*z^d)
    {R σ t:ℝ}(hR:1≤R)(ht0:0<t)(ht1:t<1)(hσt:σ≤t^d)
    (hBound:∀y∈V,dist y (F b)≤R*Metric.diam K)
    (hInner:∀y∈K,‖C₂.ψ y‖≤σ):
    let s:=Metric.diam K
    s*(1-t)^2/2≤‖deriv C₁.φ 0‖∧
    ‖deriv C₁.φ 0‖≤256*R*s∧
    (∀z∈U,F z∈K → ‖C₁.ψ z‖≤t):=by
  intro s
  have hs:0<s:=Metric.diam_pos hKn hK
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hFb:F b∈K:=hFK ▸ mem_image_of_mem F hb
  have hPow(z:ℂ)(hz:z∈U):‖C₂.ψ (F z)‖=‖C₁.ψ z‖^d:=by
    have H:=hPower _ (C₁.ψb.mapsTo hz)
    rw [C₁.left z hz] at H
    rw [H,norm_mul,hω,one_mul,norm_pow]
  have hUInner:∀z∈U,F z∈K → ‖C₁.ψ z‖≤t:=by
    intro z hz hFz
    have H:‖C₁.ψ z‖^d≤t^d:=by rw [←hPow z hz];exact (hInner _ hFz).trans hσt
    exact le_of_pow_le_pow_left₀ hd.ne' ht0.le H
  have hKInner:∀z∈K,‖C₁.ψ z‖≤t:=fun z hz=>hUInner z (hKU hz) (hFK ▸ mem_image_of_mem F hz)
  have hGrowth1:∀z∈K,dist z b≤‖deriv C₁.φ 0‖/(1-t)^2:=by
    intro z hz
    have hC:=hKInner z hz
    have hG:=UnboundedKoebeGrowth.growth C₁.φd C₁.φb.injOn (hC.trans_lt ht1)
    rw [C₁.left _ (hKU hz),C₁.φ0] at hG
    rw [dist_eq_norm]
    have hDen:0<(1-t)^2:=sq_pos_of_pos (sub_pos.2 ht1)
    have hDen':(1-t)^2≤(1-‖C₁.ψ z‖)^2:=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc
      _≤‖deriv C₁.φ 0‖*‖C₁.ψ z‖/(1-‖C₁.ψ z‖)^2:=hG
      _≤‖deriv C₁.φ 0‖/(1-t)^2:=div_le_div₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg _) (hC.trans ht1.le)) hDen hDen'
  have hDiam:s≤2*(‖deriv C₁.φ 0‖/(1-t)^2):=
    Metric.diam_le_of_forall_dist_le (by positivity) (fun x hx y hy=>by
      have H:=dist_triangle x b y
      rw [dist_comm b y] at H
      linarith [hGrowth1 x hx,hGrowth1 y hy])
  have hLower:s*(1-t)^2/2≤‖deriv C₁.φ 0‖:=by
    have H: s*(1-t)^2≤2*‖deriv C₁.φ 0‖:=by
      have he:=mul_le_mul_of_nonneg_right hDiam (sq_nonneg (1-t))
      rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.2 ht1.ne'))] at he
      exact he
    linarith
  let g:ℂ→ℂ:=fun w=>C₂.φ w-F b
  have hg:DifferentiableOn ℂ g (ball 0 1):=C₂.φd.sub_const _
  have hCauchy:DiffContOnCl ℂ g (ball 0 (1/2)):=hg.diffContOnCl_ball
    (closedBall_subset_ball (by norm_num))
  have hDer:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=(0:ℂ)) (R:=1/2)
    (by norm_num) hCauchy (C:=R*s) (fun w hw=>by
      have hwD:w∈ball (0:ℂ) 1:=closedBall_subset_ball (by norm_num) (sphere_subset_closedBall hw)
      simpa only [g,dist_eq_norm] using hBound _ (C₂.φb.mapsTo hwD))
  have hDer2:‖deriv C₂.φ 0‖≤2*R*s:=by
    have he:deriv g 0=deriv C₂.φ 0:=by dsimp[g];rw [deriv_sub_const]
    rw [he] at hDer
    linarith
  have hFar:∃y∈K,s/3<dist y (F b):=by
    by_contra! H
    have hD:s≤2*(s/3):=Metric.diam_le_of_forall_dist_le (by positivity)
      (fun x hx y hy=>by
        have hh:=dist_triangle x (F b) y
        rw [dist_comm (F b) y] at hh
        linarith [H x hx,H y hy])
    linarith
  obtain ⟨y,hy,hFar⟩:=hFar
  obtain ⟨x,hx,hxy⟩:y∈F '' K:=hFK.symm ▸ hy
  let u:=‖C₂.ψ y‖
  have hu0:0≤u:=norm_nonneg _
  have hu1:u<1:=mem_ball_zero_iff.1 (C₂.ψb.mapsTo (hKV hy))
  let δ:=1/(64*R)
  have hδ:0<δ:=by dsimp[δ];positivity
  have hδhalf:δ<1/2:=by
    dsimp[δ]
    exact (div_lt_iff₀ (by positivity :0<64*R)).2 (by linarith)
  have hUL:δ≤u:=by
    by_contra! h
    have hug:=h.trans hδhalf
    have hG:=UnboundedKoebeGrowth.growth C₂.φd C₂.φb.injOn hu1
    rw [C₂.left y (hKV hy),C₂.φ0] at hG
    have hDen:(1/2:ℝ)^2≤(1-u)^2:=pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hdist:dist y (F b)≤8*R*s*u:=by
      rw [dist_eq_norm]
      calc
        _≤‖deriv C₂.φ 0‖*u/(1-u)^2:=hG
        _≤(2*R*s)*u/(1-u)^2:=div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDer2 hu0) (sq_nonneg _)
        _≤(2*R*s)*u/((1/2:ℝ)^2):=div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen
        _=8*R*s*u:=by ring
    have H:=mul_lt_mul_of_pos_left h (show 0<8*R*s by positivity)
    have he:8*R*s*δ=s/8:=by dsimp[δ];field_simp [hR0.ne'] <;>ring
    rw [he] at H
    linarith
  let v:=‖C₁.ψ x‖
  have hv0:0≤v:=norm_nonneg _
  have hv1:v<1:=mem_ball_zero_iff.1 (C₁.ψb.mapsTo (hKU hx))
  have huv:u=v^d:=by have H:=hPow x (hKU hx);rw [hxy] at H;exact H
  have hvL:δ≤v:=hUL.trans (by rw [huv];simpa using pow_le_pow_of_le_one hv0 hv1.le hd)
  have hKg:=schlicht_difference_lower (C₁.φd.analyticOnNhd isOpen_ball) C₁.φb.injOn
    (C₁.ψb.mapsTo (hKU hx))
  rw [C₁.left x (hKU hx),C₁.φ0] at hKg
  have hDist:‖x-b‖≤s:=by simpa only [dist_eq_norm,s] using Metric.dist_le_diam_of_mem hK hx hb
  have hUpp:‖deriv C₁.φ 0‖≤256*R*s:=by
    have H:δ*‖deriv C₁.φ 0‖/4≤s:=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvL (norm_nonneg _)) (by norm_num)).trans hKg |>.trans hDist
    have H':‖deriv C₁.φ 0‖/(256*R)≤s:=by dsimp[δ] at H;convert H using 1;ring
    have He:‖deriv C₁.φ 0‖≤s*(256*R):=(div_le_iff₀ (by positivity :0<256*R)).1 H'
    nlinarith
  exact ⟨hLower,hUpp,hUInner⟩

end GeneralMultibrot.ActualCircleEnergySeparation
