/- Uniform genuine primitive normalized frame geometry. Both actual
annular heights of the same little continuum are pinned; hence neither
Riemann chart collapses relative to the dynamical Taylor normalization. -/
module
public import GeneralMultibrot.ActualPrimitiveFrameRadialBounds
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology Polynomial
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPrimitiveFrameRadialBounds
open GeneralMultibrot.ActualPrimitiveReturnScale GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveInnerCollarTransport
namespace GeneralMultibrot.ActualPrimitiveUniformFrameScale
set_option maxHeartbeats 2400000

/-- True shared compact-set size renders two genuine centered conformal
radii comparable if both annular heights have upper and lower bounds. -/
theorem actual_two_chart_radii {m H:ℝ}(hm:0<m)(hH:m≤H):
    ∃B C:ℝ,1≤B∧0<C∧∀{U V K:Set ℂ},IsOpen U→IsOpen V→IsBounded U→IsBounded V→
    IsCompact K→IsPreconnected K→K⊆U→K⊆V→∀{x y:ℂ},x∈K→y∈K→
    ∀(A₁:RingCoordinates U K)(A₂:RingCoordinates V K)
    (D₁:DiskCoordinates U x)(D₂:DiskCoordinates V y),
    m≤A₁.h→A₁.h≤H→m≤A₂.h→A₂.h≤H→
    (‖deriv D₁.φ 0‖≤B*‖deriv D₂.φ 0‖)∧
    (‖deriv D₂.φ 0‖≤B*‖deriv D₁.φ 0‖)∧
    (∀z∈K,‖z-x‖≤C*‖deriv D₁.φ 0‖)∧
    (∀z∈K,‖z-y‖≤C*‖deriv D₂.φ 0‖):=by
  obtain ⟨b,C,hb,hC,hAll⟩:=actual_compactum_radius_interval hm hH
  let B:=max 1 (2*C/b)
  refine ⟨B,C,le_max_left _ _,hC,?_⟩
  intro U V K hU hV hUb hVb hK hConn hKU hKV x y hx hy A₁ A₂ D₁ D₂ h1 h1' h2 h2'
  obtain ⟨⟨u,hu,huL⟩,hUpper1⟩:=hAll hU hUb hK hConn hKU hx A₁ D₁ h1 h1'
  obtain ⟨⟨v,hv,hvL⟩,hUpper2⟩:=hAll hV hVb hK hConn hKV hy A₂ D₂ h2 h2'
  have hDist1:‖u-x‖≤2*C*‖deriv D₂.φ 0‖:=by
    have hTri:‖u-x‖≤‖u-y‖+‖x-y‖:=by
      have he:=norm_sub_le (u-y) (x-y)
      rw [show u-y-(x-y)=u-x by ring] at he
      exact he
    exact hTri.trans (by linarith [hUpper2 u hu,hUpper2 x hx])
  have hDist2:‖v-y‖≤2*C*‖deriv D₁.φ 0‖:=by
    have hTri:‖v-y‖≤‖v-x‖+‖y-x‖:=by
      have he:=norm_sub_le (v-x) (y-x)
      rw [show v-x-(y-x)=v-y by ring] at he
      exact he
    exact hTri.trans (by linarith [hUpper1 v hv,hUpper1 y hy])
  have hScale(r s:ℝ)(hs:0≤s)(h:b*r≤2*C*s):r≤B*s:=by
    calc r≤(2*C/b)*s:=by
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hb).2
           simpa [mul_comm] using h
         _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) hs
  refine ⟨hScale _ _ (norm_nonneg _) (huL.trans hDist1),
    hScale _ _ (norm_nonneg _) (hvL.trans hDist2),hUpper1,hUpper2⟩

/-- Exact normalization-scale controlling lemma. If the chart radii
are B-comparable and the physical order-d coefficient is nonzero
by the actual finite chart identity, then both scaled radii are
bounded away from zero uniformly. -/
theorem actual_scaled_radius_bounds (d:ℕ)(hd:2≤d){B a r t:ℝ}(hB:1≤B)
    (ha:0≤a)(hr:0<r)(ht:0<t)(h1:r≤B*t)(h2:t≤B*r)
    (he:a^(d-1)*r^d=t):
    B⁻¹≤a*r∧a*r≤B∧(a*r)^d=a*t∧(B⁻¹)^d≤a*t∧a*t≤B^d:=by
  have hBp:0<B:=by linarith
  have hx:0≤a*r:=mul_nonneg ha hr.le
  have hPow:(a*r)^(d-1)*r=t:=by
    rw [mul_pow,mul_assoc,←pow_succ r,Nat.sub_add_cancel (by omega:1≤d),he]
  have hLow:(B⁻¹:ℝ)≤(a*r)^(d-1):=by
    apply (inv_le_iff_one_le_mul₀' hBp).2
    have hh:r≤B*((a*r)^(d-1)*r):=by rw [hPow];exact h1
    rw [←mul_assoc] at hh
    exact (le_of_mul_le_mul_right (show 1*r≤B*(a*r)^(d-1)*r by simpa only [one_mul] using hh) hr)
  have hHi:(a*r)^(d-1)≤B:=by
    apply le_of_mul_le_mul_right _ hr
    rw [hPow];exact h2
  have hInv:B⁻¹≤1:=inv_le_one_of_one_le₀ hB
  have hL:B⁻¹≤a*r:=by
    by_contra! hn
    have hx1:a*r≤1:=hn.le.trans hInv
    have he':(a*r)^(d-1)≤a*r:=by
      calc _=(a*r)^(d-1-1)*(a*r):=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d-1)]
           _≤1*(a*r):=mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx1) hx
           _=_:=one_mul _
    exact (not_lt_of_ge (hLow.trans he')) hn
  have hH:a*r≤B:=by
    by_contra! hn
    have hx1:1≤a*r:=hB.trans hn.le
    have he':a*r≤(a*r)^(d-1):=by
      calc _=1*(a*r):=(one_mul _).symm
           _≤(a*r)^(d-1-1)*(a*r):=mul_le_mul_of_nonneg_right (one_le_pow₀ hx1) hx
           _=_:=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d-1)]
    exact (not_lt_of_ge (he'.trans hHi)) hn
  have hAt:(a*r)^d=a*t:=by
    calc _=(a*r)^(d-1)*(a*r):=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
         _=a*((a*r)^(d-1)*r):=by ring
         _=_:=by rw [hPow]
  exact ⟨hL,hH,hAt,by rw [←hAt];exact pow_le_pow_left₀ (inv_nonneg.mpr hBp.le) hL _,by rw [←hAt];exact pow_le_pow_left₀ hx hH _⟩

/-- Every actual primitive return with pinned source/target collar
heights has a compact nondegenerate scaled chart frame, uniformly in
the absolute period. This includes singleton-center rotation choices. -/
theorem actual_uniform_scaled_return_frame {d:ℕ}(hd:2≤d){m H:ℝ}(hm:0<m)(hH:m≤H):
    ∃B C:ℝ,1≤B∧0<C∧∀{n:ℕ}{c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    (R:MarkedReturnData d (n+1) c)(hK:IsPreconnected (littleFill R.L))
    (A₁:RingCoordinates R.L.U (littleFill R.L))(A₂:RingCoordinates R.L.V (littleFill R.L)),
    m≤A₁.h→A₁.h≤H→m≤A₂.h→A₂.h≤H→
    ∃D₁:DiskCoordinates R.L.U 0,
    ∃D₂:DiskCoordinates R.L.V ((criticalIter d c)^[n+1] 0),
    ∃ω:ℂ,‖ω‖=1∧
      (∀z∈ball (0:ℂ) 1,D₂.ψ ((criticalIter d c)^[n+1] (D₁.φ z))=ω*z^d)∧
      let a:=‖(scalePolynomial d n σ).eval c‖
      B⁻¹≤a*‖deriv D₁.φ 0‖∧a*‖deriv D₁.φ 0‖≤B∧
      (B⁻¹)^d≤a*‖deriv D₂.φ 0‖∧a*‖deriv D₂.φ 0‖≤B^d∧
      ‖(normalizedCriticalPolynomial d n σ).eval c‖≤C*B:=by
  obtain ⟨B,C,hB,hC,hAll⟩:=actual_two_chart_radii hm hH
  refine ⟨B,C,hB,hC,?_⟩
  intro n c σ hσ R hK A₁ A₂ h1 h1' h2 h2'
  let L:=R.L
  let F:=(criticalIter d c)^[n+1]
  let a:=‖(scalePolynomial d n σ).eval c‖
  obtain ⟨D₁,D₂,ω,hω,hNormal⟩:=actual_little_return_disk_power hd (by omega) L R.component R.connected R.bounded R.full R.skip R.zero
  have hKU:=littleFill_subset_U L
  have hKV:=hKU.trans (subset_closure.trans L.closureIn)
  have hp:F 0∈littleFill L:=littleFill_return_invariant L R.zero
  obtain ⟨h1r,h2r,hDist1,_⟩:=hAll L.Uopen L.Vopen (L.compactClosure.isBounded.subset subset_closure) R.bounded
    (littleFill_isCompact L) hK hKU hKV R.zero hp A₁ A₂ D₁ D₂ h1 h1' h2 h2'
  have hr:0<‖deriv D₁.φ 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D₁.φd D₁.φb.injOn (mem_ball_self one_pos))
  have ht:0<‖deriv D₂.φ 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D₂.φd D₂.φb.injOn (mem_ball_self one_pos))
  have ha:=congrArg norm (actual_return_chart_scale hd hσ L D₁ D₂ hω hNormal)
  simp only [norm_mul,norm_pow,hω,one_mul] at ha
  obtain ⟨hL,hU,hPow,hL',hU'⟩:=actual_scaled_radius_bounds d hd hB (norm_nonneg _) hr ht h1r h2r ha
  refine ⟨D₁,D₂,ω,hω,hNormal,hL,hU,hL',hU',?_⟩
  have hh:=hDist1 _ hp
  rw [sub_zero] at hh
  rw [normalizedCriticalPolynomial_eval,norm_mul]
  change a*‖F 0‖≤C*B
  calc _≤a*(C*‖deriv D₁.φ 0‖):=mul_le_mul_of_nonneg_left hh (norm_nonneg _)
       _=C*(a*‖deriv D₁.φ 0‖):=by ring
       _≤_:=mul_le_mul_of_nonneg_left hU hC.le

end GeneralMultibrot.ActualPrimitiveUniformFrameScale
