/- Lower semicontinuity of the model Julia frontier without MLC or
continuity of the *whole* filled Julia set. The actual exterior
Böttcher reciprocal and Montel forbid a fixed neighborhood of a
limit Julia point missing every nearby filled set along an ultrafilter. -/
module
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.RayNormalFamily
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualPrimitiveModelFrontierLowerLimit
set_option maxHeartbeats 3500000

theorem actual_model_frontier_near_filled {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){a:ι→ℂ}{y:ℂ}(ha:∀j,a j∈multibrotSet d)
    (hLim:Tendsto a l (𝓝 y)){z:ℂ}(hz:z∈frontier (filledJuliaSet d y))
    {r:ℝ}(hr:0<r):
    ∀ᶠ j in l,∃w∈filledJuliaSet d (a j),w∈ball z r:=by
  by_contra h
  have hMiss:∀ᶠ j in l,ball z r⊆(filledJuliaSet d (a j))ᶜ:=by
    have hh:∀ᶠ j in l,¬∃w∈filledJuliaSet d (a j),w∈ball z r:=by
      apply Filter.Frequently.eventually
      simpa only[Filter.Frequently,not_not] using h
    exact hh.mono fun j hj w hw hK=>hj ⟨w,hK,hw⟩
  let F(j:ι)(w:ℂ):ℂ:=(globalPhi d hd (a j) w)⁻¹
  have hDomain(j:ι)(hj:ball z r⊆(filledJuliaSet d (a j))ᶜ)(w:ℂ)(hw:w∈ball z r):
      (a j,w)∈dynamicalDomain d:=by
    change w∈{v:ℂ|greenPotential d (a j) 0<greenPotential d (a j) v}
    rw[actual_domain_eq_basin d hd (ha j)]
    exact hj hw
  have hNorm(j:ι)(hj:ball z r⊆(filledJuliaSet d (a j))ᶜ)(w:ℂ)(hw:w∈ball z r):
      ‖F j w‖=(Real.exp (greenPotential d (a j) w))⁻¹:=by
    dsimp [F]
    rw [norm_inv,(globalChart d hd).phi_norm (a j,w) (hDomain j hj w hw)]
  have hHol(j:ι)(hj:ball z r⊆(filledJuliaSet d (a j))ᶜ):
      DifferentiableOn ℂ (F j) (ball z r):=by
    apply DifferentiableOn.inv
    · exact (differentiableOn_globalPhi d hd (a j)).mono (fun w hw=>hDomain j hj w hw)
    · intro w hw
      exact norm_ne_zero_iff.1 (by rw[(globalChart d hd).phi_norm (a j,w) (hDomain j hj w hw)];positivity)
  obtain ⟨f,hf,hConv⟩:=GeneralMultibrot.RayNormalFamily.montel (𝒰:=l) (F:=F) isOpen_ball (by
    intro w hw
    obtain ⟨s,hs,hSub⟩:=Metric.isOpen_iff.1 (isOpen_ball:IsOpen (ball z r)) w hw
    refine ⟨s,hs,1,?_⟩
    filter_upwards[hMiss] with j hj
    refine ⟨(hHol j hj).mono hSub,?_⟩
    intro v hv
    rw[hNorm j hj v (hSub hv)]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp_iff.2 (greenPotential_nonneg d hd (a j) v)))
  have hLimNorm(w:ℂ)(hw:w∈ball z r):‖f w‖=(Real.exp (greenPotential d y w))⁻¹:=by
    have hGr:=((continuous_greenPotential d hd).tendsto (y,w)).comp (hLim.prodMk_nhds tendsto_const_nhds)
    have hExp: Tendsto (fun j=>Real.exp (greenPotential d (a j) w)) l
        (𝓝 (Real.exp (greenPotential d y w))):=Real.continuous_exp.continuousAt.tendsto.comp hGr
    have hi:=hExp.inv₀ (Real.exp_pos _).ne'
    exact tendsto_nhds_unique (hConv.tendsto_at hw).norm
      (hi.congr' (hMiss.mono fun j hj=>(hNorm j hj w hw).symm))
  have hzK:z∈filledJuliaSet d y:=
    (isClosed_filledJuliaSet hd y).closure_eq ▸ frontier_subset_closure hz
  have hZ:‖f z‖=1:=by
    rw[hLimNorm z (mem_ball_self hr),greenPotential_zero_of_mem_filled hd hzK,Real.exp_zero,inv_one]
  have hMax:IsMaxOn (norm∘f) (ball z r) z:=by
    intro w hw
    change ‖f w‖≤‖f z‖
    rw[hZ,hLimNorm w hw]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp_iff.2 (greenPotential_nonneg d hd y w))
  have hConst:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball z r).isPreconnected isOpen_ball hf (mem_ball_self hr) hMax
  have hzExt : z ∈ closure (filledJuliaSet d y)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz
    exact hz.2
  obtain ⟨w,hw,hExt⟩:=mem_closure_iff_nhds.1 hzExt (ball z r) (ball_mem_nhds z hr)
  have hPos:0<greenPotential d y w:=lt_of_le_of_ne (greenPotential_nonneg d hd y w)
    (Ne.symm (fun h=>hExt ((mem_filledJuliaSet_iff_green hd).2 h)))
  have hSmall:‖f w‖<1:=by
    rw[hLimNorm w hw]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 hPos)
  exact (ne_of_lt hSmall) (by rw [hConst hw]; change ‖f z‖=1; exact hZ)

/-- Old actual proper-source traps control the entire limit core, even
when a filled interior component appears in a limit. One only needs
frontier lower semicontinuity and the actual old full Jordan target. -/
theorem actual_model_hybrid_limit_inside_full_old_target {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){a:ι→ℂ}{y:ℂ}(ha:∀j,a j∈multibrotSet d)
    (hLim:Tendsto a l (𝓝 y))
    {J:ι→ℂ≃ₜℂ}{J₀:ℂ≃ₜℂ}
    (hInv:∀w:ℂ,Tendsto (fun q:ι × ℂ => (J q.1).symm q.2) (l ×ˢ 𝓝 w) (𝓝 (J₀.symm w)))
    {C Q:Set ℂ}(hC:IsClosed C)(hCQ:C⊆Q)(hQ:TauCeti.IsJordanDomain Q)
    (hBound:∀j,(J j).symm ''filledJuliaSet d (a j)⊆C):
    J₀.symm ''filledJuliaSet d y⊆Q:=by
  let K:=J₀.symm ''filledJuliaSet d y
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd y).image J₀.symm.continuous
  have hFront:frontier K⊆C:=by
    intro z hz
    by_contra hOut
    have hY:J₀ z∈frontier (filledJuliaSet d y):=by
      have he:frontier K=J₀.symm ''frontier (filledJuliaSet d y):=
        (J₀.symm.image_frontier (filledJuliaSet d y)).symm
      rw[he] at hz
      obtain ⟨w,hw,rfl⟩:=hz
      rwa[J₀.apply_symm_apply]
    have hEv:∀ᶠ q:ι × ℂ in l ×ˢ 𝓝 (J₀ z),(J q.1).symm q.2∉C:=by
      change ∀ᶠ q:ι × ℂ in (l:Filter ι) ×ˢ 𝓝 (J₀ z), (J q.1).symm q.2∈Cᶜ
      apply (hInv (J₀ z)).eventually_mem
      rw[J₀.symm_apply_apply]
      exact hC.isOpen_compl.mem_nhds hOut
    obtain ⟨A,hA,B,hB,hAB⟩:=eventually_prod_iff.1 hEv
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hB
    have hNear:=actual_model_frontier_near_filled l hd ha hLim hY hr
    have hFalse:∀ᶠ j in (l:Filter ι),False:=by
      filter_upwards[hA,hNear] with j hj hNearj
      obtain ⟨w,hw,hBall⟩:=hNearj
      exact hAB hj (hR hBall) (hBound j (mem_image_of_mem _ hw))
    exact (inferInstance:NeBot (l:Filter ι)).ne (eventually_false_iff_eq_bot.1 hFalse)
  have hHull:K⊆TauCeti.filledHull (frontier K):=
    TauCeti.subset_filledHull_of_frontier_subset hK.isBounded (Subset.rfl)
  have hQf:IsPreconnected Qᶜ:=bounded_simplyConnected_full hQ.isOpen hQ.isSimplyConnected hQ.isBounded
  exact hHull.trans ((TauCeti.filledHull_mono (hFront.trans hCQ)).trans
    (TauCeti.filledHull_eq_self hQf (fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hQ.isBounded.union hb))).le)
end GeneralMultibrot.ActualPrimitiveModelFrontierLowerLimit
