/- The hyperbolic portion of the compact model corridor requires no
global straightening-continuity hypothesis. Take inverse hybrid
coordinates on the TARGET filled interior: each model basin disk
persists under the moving polynomial itself, so genuine inverse
hybrid charts converge holomorphically there. The actual hyperbolic
Julia null theorem then upgrades the limiting QC chart to hybrid. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicInteriorAttraction
public import GeneralMultibrot.ActualPrimitivePolynomialHyperbolicBoundaryNull
public import GeneralMultibrot.RigidityWeyl
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.RigidityWeyl GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveHyperbolicInteriorAttraction
open GeneralMultibrot.ActualPrimitivePolynomialHyperbolicBoundaryNull
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.LittleCycleDensity (iterate_interior_iff)
namespace GeneralMultibrot.ActualPrimitiveMainCorridorHybridLimit
set_option maxHeartbeats 3800000

theorem actual_corridor_attracting_strict_disk {F:ℂ→ℂ}{a «λ»:ℂ}
    (hF:HasDerivAt F «λ» a)(hFix:F a=a)(hLambdaArg:‖«λ»‖<1):
    ∃r>0,∀s:ℝ,0<s→s≤r→MapsTo F (closedBall a s) (ball a s):=by
  let ε:=(1-‖«λ»‖)/2
  have hε:0<ε:=half_pos (sub_pos.2 hLambdaArg)
  obtain ⟨R,hR,hEst⟩:=Metric.mem_nhds_iff.1 (hF.hasFDerivAt.isLittleO.def hε)
  let r:=R/2
  have hr:0<r:=half_pos hR
  refine ⟨r,hr,?_⟩
  intro s hs hsr z hz
  have hzR:z∈ball a R:=(closedBall_subset_ball (show s<R from hsr.trans_lt (by dsimp[r];linarith))) hz
  have h:=hEst hzR
  change ‖F z-F a-(z-a)*«λ»‖≤ε*‖z-a‖ at h
  rw [mul_comm (z-a) «λ»] at h
  rw[hFix] at h
  have hZ:‖z-a‖≤s:=mem_closedBall_iff_norm.1 hz
  have hN:‖F z-a‖≤(ε+‖«λ»‖)*‖z-a‖:=by
    calc
      _=‖(F z-a-«λ»*(z-a))+«λ»*(z-a)‖:=by rw[sub_add_cancel]
      _≤‖F z-a-«λ»*(z-a)‖+‖«λ»*(z-a)‖:=norm_add_le _ _
      _≤(ε+‖«λ»‖)*‖z-a‖:=by rw[norm_mul];nlinarith
  rw[mem_ball_iff_norm]
  exact hN.trans_lt ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans_lt
    (mul_lt_of_lt_one_left hs (by dsimp[ε];linarith)))

theorem actual_model_main_interior_persists {ι:Type*}{l:Filter ι} [NeBot l]
    {d:ℕ}(hd:2≤d){a:ι→ℂ}{y b:ℂ}(ha:Tendsto a l (𝓝 y))
    (hb:criticalIter d y b=b)(hLambdaArg:‖(d:ℂ)*b^(d-1)‖<1)
    {z:ℂ}(hz:z∈interior (filledJuliaSet d y)):
    ∃r>0,∀ᶠ j in l,ball z r⊆interior (filledJuliaSet d (a j)):=by
  have hp:PeriodicPointOfPeriod d y b 1:=⟨by norm_num,by simpa [orbitPoint] using hb⟩
  have hm:‖cycleMultiplier d y b 1‖<1:=by
    rw[←(hasDerivAt_orbitPoint d y b 1).deriv]
    simpa only[orbitPoint,iterate_one,(hasDerivAt_criticalIter d y b).deriv] using hLambdaArg
  obtain ⟨N,hN⟩:=actual_attracting_all_filled_interior hd hp hm hz
  obtain ⟨R,hR,hStrict⟩:=actual_corridor_attracting_strict_disk
    (hasDerivAt_criticalIter d y b) hb hLambdaArg
  have hJ:∀n w,Tendsto (fun q:ι × ℂ=>(criticalIter d (a q.1))^[n] q.2)
      (l×ˢ𝓝 w) (𝓝 ((criticalIter d y)^[n] w)):=by
    intro n
    induction n with
    | zero=>intro w;simpa using (tendsto_snd:Tendsto (fun q:ι × ℂ=>q.2) (l×ˢ𝓝 w) (𝓝 w))
    | succ n ih=>
      intro w
      have h:=((ih w).pow d).add (ha.comp tendsto_fst)
      simpa only [iterate_succ_apply',criticalIter,Function.comp_apply] using! h
  have hStable:∀ᶠ j in l,MapsTo (criticalIter d (a j)) (closedBall b R) (ball b R):=by
    suffices hall : ∀ᶠ q : ι × ℂ in (l ×ˢ 𝓝ˢ (closedBall b R)),
        criticalIter d (a q.1) q.2 ∈ ball b R from
      hall.curry.mono fun j hj => fun w hw => hj.self_of_nhdsSet w hw
    rw [(isCompact_closedBall b R).prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro w hw
    have h:criticalIter d y w∈ball b R:=hStrict R hR le_rfl hw
    simpa only[iterate_one] using (hJ 1 w).eventually_mem (isOpen_ball.mem_nhds h)
  obtain ⟨k,hk⟩:=(hN.eventually_mem (ball_mem_nhds b hR)).exists
  have hEntry:(criticalIter d y)^[k+N] z∈ball b R:=by
    simpa only[iterate_one,iterate_add_apply] using hk
  obtain ⟨A,hA,B,hB,hAB⟩:=eventually_prod_iff.1
    ((hJ (k+N) z).eventually_mem (isOpen_ball.mem_nhds hEntry))
  obtain ⟨r,hr,hrB⟩:=Metric.mem_nhds_iff.1 hB
  refine ⟨r,hr,?_⟩
  filter_upwards[hA,hStable] with j hj hT w hw
  have hTr:MapsTo (criticalIter d (a j)) (closedBall b R) (closedBall b R):=
    fun x hx=>ball_subset_closedBall (hT hx)
  have hTrap:closedBall b R⊆filledJuliaSet d (a j):=by
    intro x hx
    change Bornology.IsBounded (range fun n:ℕ=>(criticalIter d (a j))^[n] x)
    apply isBounded_iff_forall_norm_le.2
    refine ⟨‖b‖+R,?_⟩
    rintro u ⟨n,rfl⟩
    have hn:=(hTr.iterate n) hx
    calc
      ‖(criticalIter d (a j))^[n] x‖≤‖(criticalIter d (a j))^[n] x-b‖+‖b‖:=by
        simpa only[sub_add_cancel] using norm_add_le ((criticalIter d (a j))^[n] x-b) b
      _≤‖b‖+R:=by linarith[mem_closedBall_iff_norm.1 hn]
  have hEnter:(criticalIter d (a j))^[k+N] w∈ball b R:=hAB hj (hrB hw)
  have hBI:ball b R⊆interior (filledJuliaSet d (a j)):=
    interior_maximal (ball_subset_closedBall.trans hTrap) isOpen_ball
  exact (iterate_interior_iff hd (a j) (k+N) w).1 (hBI hEnter)

/-- Analytic conformality of an actual inverse hybrid on the model
filled interior, from its AE conformality and verified Weyl theorem. -/
theorem actual_inverse_hybrid_analytic_inside
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hJ:IsQCAnalytic J β)
    {K L:Set ℂ}(hMap:J ''K=L)
    (hAE:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z):
    DifferentiableOn ℂ J.symm (interior L):=by
  have hEq:hJ.1.1.homeomorph (⇑J)=J:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ z
  obtain ⟨γ,hI⟩:=hJ.inverse_isQCAnalytic
  rw[hEq] at hI
  have hGood:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J.symm (J z):=by
    filter_upwards[hAE,qc_good_differential hJ] with z hz hgood hK
    have hD:=hz hK
    have hN:deriv J z≠0:=by
      rw[←dz_eq_deriv_of_differentiableAt_complex hD]
      exact hgood.2.2.1
    have hD':HasDerivAt (⇑J) (deriv J z) (J.symm (J z)):=by simpa using hD.hasDerivAt
    exact (hD'.of_local_left_inverse J.symm.continuous.continuousAt hN
      (Eventually.of_forall J.apply_symm_apply)).differentiableAt
  have hInvAE:∀ᵐ z:ℂ,z∈interior L→DifferentiableAt ℂ J.symm z:=by
    filter_upwards[ae_inverse_of_null_image J (qc_image_null hJ) hGood] with z hz hZ
    obtain ⟨w,hw,rfl⟩:=hMap.symm ▸ interior_subset hZ
    simpa only[J.symm_apply_apply] using hz (by simpa only[J.symm_apply_apply] using hw)
  have hWeak:WeakActualGradientOn (⇑J.symm) (interior L):=by
    intro φ hφ hcs hsub v
    exact qc_weakActualGradient hI φ hφ hcs (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex isOpen_interior
    J.symm.continuous.continuousOn hWeak hInvAE

theorem actual_main_corridor_hybrid_limit {ι:Type*}{l:Filter ι}[NeBot l]
    {d:ℕ}(hd:2≤d){a:ι→ℂ}{y b:ℂ}(ha:Tendsto a l (𝓝 y))
    (hb:criticalIter d y b=b)(hLambdaArg:‖(d:ℂ)*b^(d-1)‖<1)
    {J:ι→ℂ≃ₜℂ}{J₀:ℂ≃ₜℂ}{β:ι→BeltramiCoeff}{β₀:BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJ₀:IsQCAnalytic J₀ β₀)
    {K:ι→Set ℂ}(hMap:∀j,J j ''K j=filledJuliaSet d (a j))
    (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    (hInv:∀w:ℂ,Tendsto (fun q:ι × ℂ=>(J q.1).symm q.2) (l×ˢ𝓝 w) (𝓝 (J₀.symm w))):
    ∀ᵐ z:ℂ,z∈J₀.symm ''filledJuliaSet d y→DifferentiableAt ℂ J₀ z:=by
  have hI:∀j,DifferentiableOn ℂ (J j).symm (interior (filledJuliaSet d (a j))):=
    fun j=>actual_inverse_hybrid_analytic_inside (hJ j) (hMap j) (hAE j)
  have hLimitDiff:DifferentiableOn ℂ J₀.symm (interior (filledJuliaSet d y)):=by
    intro w hw
    obtain ⟨r,hr,hR⟩:=actual_model_main_interior_persists hd ha hb hLambdaArg hw
    have hConv:TendstoLocallyUniformlyOn (fun j=>⇑(J j).symm) J₀.symm l (ball w r):=by
      rw[tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have h1:Tendsto (fun q:ι × ℂ=>J₀.symm q.2) (l×ˢ𝓝[ball w r] x) (𝓝 (J₀.symm x)):=
        ((J₀.symm.continuous.continuousAt.tendsto).comp tendsto_snd).mono_left
          (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
      have h2:=(hInv x).mono_left (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s:=ball w r)))
      exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))
    have hDiff:∀ᶠ j in l,DifferentiableOn ℂ (J j).symm (ball w r):=
      hR.mono fun j hj=>(hI j).mono hj
    exact ((hConv.differentiableOn hDiff isOpen_ball).differentiableAt (ball_mem_nhds w hr)).differentiableWithinAt
  have hp:PeriodicPointOfPeriod d y b 1:=⟨by norm_num,by simpa [orbitPoint] using hb⟩
  have hm:‖cycleMultiplier d y b 1‖<1:=by
    rw[←(hasDerivAt_orbitPoint d y b 1).deriv]
    simpa only[orbitPoint,iterate_one,(hasDerivAt_criticalIter d y b).deriv] using hLambdaArg
  have hNull:=actual_polynomial_hyperbolic_boundary_null hd hp hm
  have hEq:hJ₀.1.1.homeomorph (⇑J₀)=J₀:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ z
  obtain ⟨γ,hI₀⟩:=hJ₀.inverse_isQCAnalytic
  rw[hEq] at hI₀
  have hGood:∀ᵐ w:ℂ,w∈filledJuliaSet d y→DifferentiableAt ℂ J₀ (J₀.symm w):=by
    filter_upwards[measure_eq_zero_iff_ae_notMem.1 hNull,qc_good_differential hI₀] with w hw hgood hK
    have hInt:w∈interior (filledJuliaSet d y):=by
      by_contra h
      exact hw ⟨subset_closure hK,h⟩
    have hD:=hLimitDiff.differentiableAt (isOpen_interior.mem_nhds hInt)
    have hN:deriv J₀.symm w≠0:=by
      rw[←dz_eq_deriv_of_differentiableAt_complex hD]
      exact hgood.2.2.1
    have hD':HasDerivAt (⇑J₀.symm) (deriv J₀.symm w) (J₀ (J₀.symm w)):=by simpa using hD.hasDerivAt
    exact (hD'.of_local_left_inverse J₀.continuous.continuousAt hN
      (Eventually.of_forall J₀.symm_apply_apply)).differentiableAt
  filter_upwards[ae_inverse_of_null_image J₀.symm (qc_image_null hI₀) hGood] with z hz hK
  obtain ⟨w,hw,rfl⟩:=hK
  simpa only [Homeomorph.symm_symm,J₀.apply_symm_apply] using hz (by simpa only [Homeomorph.symm_symm,J₀.apply_symm_apply] using hw)
end GeneralMultibrot.ActualPrimitiveMainCorridorHybridLimit
