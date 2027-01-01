/- Calibrate a global topological chart by the ORIGINAL positive
ordinary exterior coordinates outside an arbitrarily small positive
round disk. The inner extension is chosen only below this disk,
not at its possibly non-locally-connected compact core. -/
module
public import GeneralMultibrot.ActualPrimitiveRoundHost
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.TauCeti.Topology.Homeomorph.Piecewise
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_calibrated_ordinary_round_chart {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(E:ExteriorPair K φ θ)
    {r₀ R:ℝ}(hr₀:1<r₀)(hR:r₀≤R):
    ∃χ:ℂ≃ₜℂ,
      (∀z∉K,r₀≤‖θ z‖→χ z=θ z/(R:ℂ))∧
      (∀z:ℂ, radius K θ z≤r₀→‖χ z‖≤r₀/R)∧
      ∀ρ:ℝ,r₀/R≤ρ→{z:ℂ|‖χ z‖≤ρ}=closedOrdinaryDisk K θ (R*ρ):=by
  let U:=roundInside K θ r₀
  let C:=frontier U
  let S:=closedOrdinaryDisk K θ r₀
  let h:ℂ→ℂ:=fun z=>φ ((r₀:ℂ)*z)
  have hr:0<r₀:=one_pos.trans hr₀
  have hR0:0<R:=hr.trans_le hR
  obtain ⟨hJ,hKU,hCl,hFr⟩:=actual_round_disk_jordan hK hKn E hr₀
  change TauCeti.IsJordanDomain U at hJ
  change closure U=S at hCl
  change C=φ ''sphere 0 r₀ at hFr
  have hI:U=TauCeti.filledHull C\C:=
    hJ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hJ.isOpen hJ.isBounded
  have hFC:TauCeti.filledHull C=S:=by
    rw[←hJ.isJordanCurve_frontier.closure_filledHull_sdiff,←hI,hCl]
  obtain ⟨g,hgS,_,hgB⟩:=hJ.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hgB':BijOn g (closedBall 0 1) S:=by
    have H:BijOn g (closedBall 0 1) (g '' closedBall 0 1):=g.injective.injOn.bijOn_image
    rw[hgB,hFC] at H
    exact H
  have hgS':BijOn g (sphere 0 1) C:=by
    have H:BijOn g (sphere 0 1) (g '' sphere 0 1):=g.injective.injOn.bijOn_image
    rwa[hgS] at H
  have hExt(z:ℂ)(hz:1≤‖z‖):(r₀:ℂ)*z∈exterior:=by
    change 1<‖(r₀:ℂ)*z‖
    rw[norm_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact hr₀.trans_le (le_mul_of_one_le_right hr.le hz)
  have hhC:ContinuousOn h (ball 0 1)ᶜ:=
    E.phi_diff.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      (fun z hz=>hExt z (by simpa only[mem_compl_iff,mem_ball_zero_iff,not_lt] using hz))
  have hhS:BijOn h (sphere 0 1) C:=by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rw[hFr]
      exact ⟨(r₀:ℂ)*z,mem_sphere_zero_iff_norm.2 (by rw[norm_mul,norm_real,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.1 hz,mul_one]),rfl⟩
    · intro z hz w hw he
      have hz':(r₀:ℂ)*z∈exterior:=hExt z (mem_sphere_zero_iff_norm.1 hz).ge
      have hw':(r₀:ℂ)*w∈exterior:=hExt w (mem_sphere_zero_iff_norm.1 hw).ge
      have hh:=congrArg θ he
      dsimp[h] at hh
      rw[E.left _ hz',E.left _ hw'] at hh
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') hh
    · intro z hz
      obtain ⟨w,hw,rfl⟩:=hFr ▸ hz
      refine ⟨w/(r₀:ℂ),mem_sphere_zero_iff_norm.2 ?_,?_⟩
      · rw[norm_div,mem_sphere_zero_iff_norm.1 hw,norm_real,Real.norm_of_nonneg hr.le,div_self hr.ne']
      · dsimp[h];congr 1;field_simp [Complex.ofReal_ne_zero.2 hr.ne']
  have hhB:BijOn h (closedBall 0 1)ᶜ Sᶜ:=by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      have hz':1<‖z‖:=by simpa only[mem_compl_iff,mem_closedBall_zero_iff,not_le] using hz
      have he:=hExt z hz'.le
      change ¬radius K θ (h z)≤r₀
      dsimp[h];rw[radius,if_neg (E.phi_maps he),E.left _ he,norm_mul,norm_real,Real.norm_of_nonneg hr.le]
      exact not_le_of_gt (lt_mul_of_one_lt_right hr hz')
    · intro z hz w hw he
      have hz':1<‖z‖:=by simpa only[mem_compl_iff,mem_closedBall_zero_iff,not_le] using hz
      have hw':1<‖w‖:=by simpa only[mem_compl_iff,mem_closedBall_zero_iff,not_le] using hw
      have hh:=congrArg θ he
      dsimp[h] at hh
      rw[E.left _ (hExt z hz'.le),E.left _ (hExt w hw'.le)] at hh
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') hh
    · intro z hz
      have hz':r₀<radius K θ z:=lt_of_not_ge hz
      have hzK:z∉K:=fun hh=>by rw[radius,if_pos hh] at hz';linarith
      rw[radius,if_neg hzK] at hz'
      refine ⟨θ z/(r₀:ℂ),?_,?_⟩
      · rw[mem_compl_iff,mem_closedBall_zero_iff]
        rw[norm_div,norm_real,Real.norm_of_nonneg hr.le]
        exact not_le_of_gt ((one_lt_div hr).2 hz')
      · dsimp[h]
        rw[show (r₀:ℂ)*(θ z/(r₀:ℂ))=θ z by field_simp [Complex.ofReal_ne_zero.2 hr.ne'],E.right _ hzK]
  have hsph:sphere (0:ℂ) 1⊆(ball 0 1)ᶜ:=fun z hz=>by simp[mem_sphere_zero_iff_norm.1 hz]
  let Φh:sphere (0:ℂ) 1≃ₜC:=Continuous.homeoOfEquivCompactToT2 (f:=hhS.equiv h)
    ((hhC.mono hsph).mapsToRestrict hhS.mapsTo)
  let Φg:sphere (0:ℂ) 1≃ₜC:=Continuous.homeoOfEquivCompactToT2 (f:=hgS'.equiv g)
    ((g.continuous.continuousOn).mapsToRestrict hgS'.mapsTo)
  let σ:=Φh.trans Φg.symm
  let P:ℂ≃ₜℂ:=σ.sphereCone
  have hagree:EqOn (g∘P) h (sphere 0 1):=by
    intro z hz
    have H:Φg (σ ⟨z,hz⟩)=Φh ⟨z,hz⟩:=Φg.apply_symm_apply _
    have H' := congrArg Subtype.val H
    change g ((σ ⟨z,hz⟩:sphere (0:ℂ) 1):ℂ)=h z at H'
    rw[Function.comp_apply,show P z=(σ ⟨z,hz⟩:sphere (0:ℂ) 1).val from σ.sphereCone_apply_coe ⟨z,hz⟩]
    exact H' 
  obtain ⟨e,heIn,heOut⟩:=TauCeti.exists_homeomorph_of_bijOn_closedBall_compl
    (g.continuous.comp P.continuous).continuousOn
    (hgB'.comp (σ.bijOn_sphereCone_closedBall 1)) hhC hhB hagree
    (E.phi_far.comp (tendsto_mul_left_cobounded (Complex.ofReal_ne_zero.2 hr.ne')))
  have heS:EqOn e h (sphere 0 1):=fun z hz=>
    (heIn (sphere_subset_closedBall hz)).trans (hagree hz)
  have heLarge:∀z:ℂ,1≤‖z‖→e z=h z:=by
    intro z hz
    rcases hz.eq_or_lt with hEq|hlt
    · exact heS (mem_sphere_zero_iff_norm.2 hEq.symm)
    · exact heOut (show z∈(closedBall 0 1)ᶜ from by simpa only[mem_compl_iff,mem_closedBall_zero_iff,not_le] using hlt)
  have heB:e ''closedBall 0 1=S:=by
    rw[heIn.image_eq, (hgB'.comp (σ.bijOn_sphereCone_closedBall 1)).image_eq]
  let χ:=e.symm.trans (Homeomorph.mulLeft₀ ((r₀/R:ℝ):ℂ)
    (Complex.ofReal_ne_zero.2 (div_pos hr hR0).ne'))
  have hχ(z:ℂ)(hz:z∉K)(hz':r₀≤‖θ z‖):χ z=θ z/(R:ℂ):=by
    let w:=θ z/(r₀:ℂ)
    have hw:1≤‖w‖:=by
      dsimp[w];rw[norm_div,norm_real,Real.norm_of_nonneg hr.le]
      exact (one_le_div hr).2 hz'
    have he:e w=z:=by
      rw[heLarge _ hw]
      dsimp[h,w]
      rw[show (r₀:ℂ)*(θ z/(r₀:ℂ))=θ z by field_simp [Complex.ofReal_ne_zero.2 hr.ne'],E.right _ hz]
    change ((r₀/R:ℝ):ℂ)*e.symm z=θ z/(R:ℂ)
    have hSym:e.symm z=w:=by rw[←he,e.symm_apply_apply]
    rw[hSym]
    dsimp[w];push_cast;field_simp [Complex.ofReal_ne_zero.2 hr.ne',Complex.ofReal_ne_zero.2 hR0.ne'] <;> ring
  have hSmall(z:ℂ)(hz:radius K θ z≤r₀):‖χ z‖≤r₀/R:=by
    have hzS:z∈S:=hz
    obtain ⟨w,hw,rfl⟩:=heB.symm ▸ hzS
    change ‖((r₀/R:ℝ):ℂ)*e.symm (e w)‖≤r₀/R
    rw[e.symm_apply_apply,norm_mul,norm_real,Real.norm_of_nonneg (div_pos hr hR0).le]
    exact mul_le_of_le_one_right (div_pos hr hR0).le (mem_closedBall_zero_iff.1 hw)
  refine ⟨χ,hχ,hSmall,?_⟩
  intro ρ hρ
  ext z
  by_cases hz:radius K θ z≤r₀
  · constructor
    · intro _
      change radius K θ z≤R*ρ
      exact hz.trans (by simpa only[mul_comm ρ R] using (div_le_iff₀ hR0).1 hρ)
    · exact fun _=>(hSmall z hz).trans hρ
  · have hz':r₀<radius K θ z:=lt_of_not_ge hz
    have hzK:z∉K:=fun hh=>by rw[radius,if_pos hh] at hz';linarith
    rw[radius,if_neg hzK] at hz'
    change ‖χ z‖≤ρ↔radius K θ z≤R*ρ
    rw[hχ z hzK hz'.le,norm_div,norm_real,Real.norm_of_nonneg hR0.le,radius,if_neg hzK,
      div_le_iff₀ hR0,mul_comm ρ R]

end GeneralMultibrot.ActualNormalizedFilledEnd
