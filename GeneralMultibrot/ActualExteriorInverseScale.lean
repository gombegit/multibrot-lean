/- Genuine ordinary exterior scale bound via inversion, Koebe
quarter and growth. No shape or local-connectivity assumption. -/
module
public import GeneralMultibrot.ActualOrdinaryExteriorMonotone
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def reciprocalExterior (φ:ℂ→ℂ)(p w:ℂ):ℂ:=if w=0 then 0 else (φ w⁻¹-p)⁻¹

theorem actual_reciprocal_exterior_chart {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){p:ℂ}(hp:p∈K):
    ∃lam:ℂ,lam≠0∧
      HasDerivAt (reciprocalExterior φ p) lam⁻¹ 0∧
      DifferentiableOn ℂ (reciprocalExterior φ p) (ball 0 1)∧
      InjOn (reciprocalExterior φ p) (ball 0 1):=by
  obtain ⟨lam,hlam,hNorm⟩:=E.phi_norm
  let g:=reciprocalExterior φ p
  have hSmall:Tendsto (fun w:ℂ=>p/w) (cobounded ℂ) (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=p)).mul (tendsto_inv₀_cobounded (α:=ℂ))
  have hRatio:Tendsto (fun w:ℂ=>(φ w-p)/w) (cobounded ℂ) (𝓝 lam):=by
    simpa [sub_div] using hNorm.sub hSmall
  have hgDer:HasDerivAt g lam⁻¹ 0:=by
    rw [hasDerivAt_iff_tendsto_slope]
    have hr:=hRatio.comp (tendsto_inv₀_nhdsNE_zero (α:=ℂ))
    have hi: Tendsto (fun w:ℂ=>((φ w⁻¹-p)/w⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 lam⁻¹):=
      (tendsto_inv₀ hlam).comp hr
    refine hi.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℂ)ᶜ) (a:=(0:ℂ))] with w hw
    have hw0:w≠0:=hw
    simp [slope,g,reciprocalExterior,hw0,div_eq_mul_inv,smul_eq_mul]
  have hG0:g 0=0:=by simp [g,reciprocalExterior]
  have hInv(w:ℂ)(hw:w∈ball (0:ℂ) 1)(h:w≠0):w⁻¹∈exterior:=by
    change 1<‖w⁻¹‖
    rw [norm_inv,one_lt_inv₀ (norm_pos_iff.2 h)]
    exact mem_ball_zero_iff.1 hw
  have hPhiNe(w:ℂ)(hw:w∈exterior):φ w-p≠0:=
    sub_ne_zero.2 (fun H=>E.phi_maps hw (H.symm ▸ hp))
  have hGD:DifferentiableOn ℂ g (ball 0 1):=by
    intro w hw
    by_cases h:w=0
    · subst w;exact hgDer.differentiableAt.differentiableWithinAt
    · have hInvD:HasDerivAt (fun z:ℂ=>z⁻¹) (-(w^2)⁻¹) w:=
        (hasDerivAt_inv h)
      have hφ: DifferentiableAt ℂ φ w⁻¹:=E.phi_diff.differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (hInv w hw h))
      have hD:=((hφ.comp w hInvD.differentiableAt).sub_const p).inv (hPhiNe _ (hInv w hw h))
      refine (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds h] with z hz
      simp [g,reciprocalExterior,hz]
  have hGI:InjOn g (ball 0 1):=by
    intro w hw z hz he
    by_cases hw0:w=0
    · subst w
      by_contra hz0
      have hzNe:z≠0:=Ne.symm hz0
      have H:g z=(φ z⁻¹-p)⁻¹:=if_neg hzNe
      rw [hG0,H] at he
      exact (inv_ne_zero (hPhiNe _ (hInv z hz hzNe))) he.symm
    · by_cases hz0:z=0
      · subst z
        have H:g w=(φ w⁻¹-p)⁻¹:=if_neg hw0
        rw [hG0,H] at he
        exact False.elim ((inv_ne_zero (hPhiNe _ (hInv w hw hw0))) he)
      · change (if w=0 then 0 else (φ w⁻¹-p)⁻¹)=(if z=0 then 0 else (φ z⁻¹-p)⁻¹) at he
        rw [if_neg hw0,if_neg hz0] at he
        exact inv_injective (E.phi_inj (hInv w hw hw0) (hInv z hz hz0)
          (by have H:=inv_injective he;linear_combination H))
  exact ⟨lam,hlam,hgDer,hGD,hGI⟩

theorem actual_exterior_capacity_diameter {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){p:ℂ}(hp:p∈K){lam:ℂ}(hlam:lam≠0)
    (hDer:HasDerivAt (reciprocalExterior φ p) lam⁻¹ 0)
    (hG:DifferentiableOn ℂ (reciprocalExterior φ p) (ball 0 1))
    (hI:InjOn (reciprocalExterior φ p) (ball 0 1)):
    Metric.diam K≤8*‖lam‖:=by
  let g:=reciprocalExterior φ p
  have hg0:g 0=0:=by simp [g,reciprocalExterior]
  have hquarter:=KoebeQuarter.quarter hG hI
  rw [show (reciprocalExterior φ p) 0=0 from hg0,hDer.deriv,norm_inv] at hquarter
  have hL:0<‖lam‖:=norm_pos_iff.2 hlam
  have hP:∀t∈K,dist t p≤4*‖lam‖:=by
    intro t ht
    by_cases he:t=p
    · rw [he,dist_self];positivity
    · have hn:0<dist t p:=dist_pos.2 he
      by_contra! h
      have hsmall: (t-p)⁻¹∈ball (0:ℂ) (‖lam‖⁻¹/4):=by
        rw [mem_ball_zero_iff,norm_inv,←dist_eq_norm]
        apply (lt_div_iff₀ (by norm_num :0<(4:ℝ))).2
        rw [inv_eq_one_div]
        rw [show ‖lam‖⁻¹=1/‖lam‖ from (one_div _).symm]
        apply (lt_div_iff₀ hL).2
        have hh:4*‖lam‖/dist t p<1:=(div_lt_one hn).2 h
        convert hh using 1;ring
      obtain ⟨w,hw,heq⟩:=hquarter hsmall
      have hw0:w≠0:=by
        intro H
        rw [H,show reciprocalExterior φ p 0=0 from hg0] at heq
        exact (inv_ne_zero (sub_ne_zero.2 he)) heq.symm
      have hwe:w⁻¹∈exterior:=by
        change 1<‖w⁻¹‖
        rw [norm_inv,one_lt_inv₀ (norm_pos_iff.2 hw0)]
        exact mem_ball_zero_iff.1 hw
      have heq':(φ w⁻¹-p)⁻¹=(t-p)⁻¹:=by simpa [reciprocalExterior,hw0] using heq
      have he'':φ w⁻¹=t:=by have H:=inv_injective heq';linear_combination H
      exact E.phi_maps hwe (he''.symm ▸ ht)
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  have hT:=dist_triangle x p y
  rw [dist_comm p y] at hT
  linarith [hP x hx,hP y hy]

theorem actual_exterior_norm_upper_from_diameter {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){p:ℂ}(hp:p∈K)(hdiam:0<Metric.diam K)
    {z:ℂ}(hz:z∉K):
    ‖θ z‖≤max 2 (32*dist z p/Metric.diam K):=by
  obtain ⟨lam,hlam,hDer,hG,hI⟩:=actual_reciprocal_exterior_chart E hp
  have hCap:=actual_exterior_capacity_diameter E hp hlam hDer hG hI
  have hL:0<‖lam‖:=norm_pos_iff.2 hlam
  have hN:1<‖θ z‖:=E.theta_maps hz
  by_cases h:‖θ z‖≤2
  · exact h.trans (le_max_left _ _)
  · have hD:0<dist z p:=dist_pos.2 (fun H=>hz (H.symm ▸ hp))
    have hW:0<‖θ z‖:=one_pos.trans hN
    have hζ:‖(θ z)⁻¹‖<1:=by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hN
    have hGrowth:=UnboundedKoebeGrowth.growth hG hI hζ
    rw [show reciprocalExterior φ p 0=0 by simp [reciprocalExterior],
      show reciprocalExterior φ p (θ z)⁻¹=(z-p)⁻¹ by
        simp [reciprocalExterior,inv_ne_zero (norm_pos_iff.1 hW),E.right z hz],
      sub_zero,hDer.deriv,norm_inv,norm_inv,←dist_eq_norm,norm_inv] at hGrowth
    have hHalf:1/2≤1-‖θ z‖⁻¹:=by
      have H:‖θ z‖⁻¹≤1/2:=by rw [inv_eq_one_div];exact (div_le_div_iff_of_pos_left one_pos hW (by norm_num)).2 (not_le.1 h).le
      linarith
    have hDen:(1/2:ℝ)^2≤(1-‖θ z‖⁻¹)^2:=pow_le_pow_left₀ (by norm_num) hHalf 2
    have hU:(dist z p)⁻¹≤4/(‖lam‖*‖θ z‖):=hGrowth.trans (by
      calc
        _≤‖lam‖⁻¹*‖θ z‖⁻¹/((1/2:ℝ)^2):=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen
        _=4/(‖lam‖*‖θ z‖):=by ring)
    have hM:‖lam‖*‖θ z‖≤4*dist z p:=by
      have hh:‖lam‖*‖θ z‖*(dist z p)⁻¹≤4:=by
        simpa only [mul_comm] using (le_div_iff₀ (mul_pos hL hW)).1 hU
      have he:=mul_le_mul_of_nonneg_right hh hD.le
      rwa [mul_assoc,inv_mul_cancel₀ hD.ne',mul_one] at he
    have hh:Metric.diam K*‖θ z‖≤32*dist z p:=by
      calc _≤(8*‖lam‖)*‖θ z‖:=mul_le_mul_of_nonneg_right hCap hW.le
           _=8*(‖lam‖*‖θ z‖):=by ring
           _≤32*dist z p:=by linarith
    have hBound:‖θ z‖≤32*dist z p/Metric.diam K:=by
      apply (le_div_iff₀ hdiam).2
      simpa [mul_comm] using hh
    exact hBound.trans (le_max_right _ _)

end GeneralMultibrot.ActualCircleEnergySeparation
