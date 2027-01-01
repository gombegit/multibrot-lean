/- Private GeneralMultibrot research development.
Actual all-degree inverse shift of based postcritical disk covers and
the Schwarz contraction of the lift of a portrait ray.
-/
module
public import GeneralMultibrot.ActualPostcriticalDiskLift
public import GeneralMultibrot.UnboundedActualBasedReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualPostcriticalDiskLift
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.ActualBasedRayTransfer
set_option maxHeartbeats 800000

/-- Exact inverse shift through any pair of actual marked based disks.
The covers need only avoid the actual postcritical orbit. -/
theorem actual_based_inverse_shift {d : ℕ} (hd : 2≤d) (c : ℂ) (m : ℕ)
    {P Q : ℂ → ℂ} (hP : Univ (centerMarks d c)ᶜ P) (hQ : Univ (centerMarks d c)ᶜ Q)
    (hbase : (criticalIter d c)^[m] (P 0)=Q 0) :
    ∃ R : ℂ → ℂ,DifferentiableOn ℂ R (ball 0 1) ∧ MapsTo R (ball 0 1) (ball 0 1) ∧
      R 0=0 ∧ ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (R u))=Q u := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hAvoid : ∀ s∈ball (0:ℂ) 1,∀ l : ℕ,Q s≠(criticalIter d c)^[l] 0 := by
    intro s hs l he
    exact hQ.maps hs ⟨l,he.symm⟩
  obtain ⟨F,hF,hF0,hFe⟩ := root_disk hd c m hQ.diff hAvoid hbase
  have hFm : MapsTo F (ball 0 1) (centerMarks d c)ᶜ := by
    rintro s hs ⟨i,hi⟩
    apply hAvoid s hs (m+i)
    change (criticalIter d c)^[i] 0=F s at hi
    rw [iterate_add_apply,hi,hFe s hs]
  obtain ⟨R,hR,hRm,hRe,hR0⟩ := hP.lift F hF hFm 0 h0 0 h0 hF0.symm
  exact ⟨R,hR,hRm,hR0,fun u hu=>by rw [hRe u hu,hFe u hu]⟩

theorem depthPoint_continuous {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d) (θ : ℝ) :
    Continuous (dynamicalDepthPoint d hd c θ) := by
  have hpow : Continuous (fun τ : ℝ=>(d:ℝ)^(-τ)) :=
    (Real.continuous_const_rpow (by positivity : (d:ℝ)≠0)).comp continuous_neg
  let e : ℝ → ℂ × ℂ := fun τ=>(c,Complex.exp (stripComplex ((d:ℝ)^(-τ),θ)))
  have he : Continuous e :=
    continuous_const.prodMk (continuous_exp.comp (continuous_stripComplex.comp
      (hpow.prodMk continuous_const)))
  have heD : MapsTo e univ (dynamicalRound d) := by
    intro τ hτ
    change Real.exp (greenPotential d c 0)<‖Complex.exp (stripComplex ((d:ℝ)^(-τ),θ))‖
    rw [Complex.norm_exp,greenPotential_zero_of_mem hd hc]
    apply Real.exp_lt_exp.2
    change 0<(d:ℝ)^(-τ)
    positivity
  exact continuousOn_univ.mp ((globalChart d hd).chi_cont.comp he.continuousOn heD)

theorem local_iterate_inj_of_avoids_marks {d : ℕ} (hd : 2≤d) (c : ℂ) (m : ℕ) {z : ℂ}
    (hz : (criticalIter d c)^[m] z∉centerMarks d c) :
    ∃ V : Set ℂ,IsOpen V ∧ z∈V ∧ InjOn ((criticalIter d c)^[m]) V := by
  have hn : deriv ((criticalIter d c)^[m]) z≠0 :=
    GeneralMultibrot.LittleCycleDynamics.iterate_deriv_ne_zero hd c m (by
      rintro ⟨i,hi,he⟩;exact hz ⟨i,he⟩)
  have H := ((GeneralMultibrot.LittleCycleDynamics.iterate_holo d c m).analyticAt z).hasStrictDerivAt
  obtain ⟨V,hV,hVo,hzV⟩ := _root_.eventually_nhds_iff.mp (H.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  exact ⟨V,hVo,hzV,fun x hx y hy hxy=>by rw [←hV x hx,←hV y hy,hxy]⟩

/-- From one actual depth-ray lift to every inverse phase in a marked
orbit. The Schwarz estimate has the same radius, independent of m. -/
theorem actual_based_ray_transfer {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (m : ℕ) {P Q : ℂ → ℂ} (hP : Univ (centerMarks d c)ᶜ P) (hQ : Univ (centerMarks d c)ᶜ Q)
    (hbase : (criticalIter d c)^[m] (P 0)=Q 0) (θ s : ℝ) {L : ℝ → ℂ}
    (hLc : ContinuousOn L (Ici s)) (hL0 : Tendsto L atTop (𝓝 0))
    (hL : ∀ t∈Ici s,L t∈ball (0:ℂ) 1 ∧ Q (L t)=dynamicalDepthPoint d hd c ((d:ℝ)^m*θ) t)
    (hland : Tendsto (fun t : ℝ=>dynamicalDepthPoint d hd c θ (t+(m:ℝ))) atTop (𝓝 (P 0))) :
    ∃ R : ℂ → ℂ,DifferentiableOn ℂ R (ball 0 1) ∧ R 0=0 ∧
      (∀ u∈ball (0:ℂ) 1,R u∈ball (0:ℂ) 1 ∧ ‖R u‖≤‖u‖) ∧
      ∀ t∈Ici s,P (R (L t))=dynamicalDepthPoint d hd c θ (t+(m:ℝ)) := by
  obtain ⟨R,hR,hRm,hR0,hRe⟩ := actual_based_inverse_shift hd c m hP hQ hbase
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hnorm : ∀ u∈ball (0:ℂ) 1,‖R u‖≤‖u‖ := by
    intro u hu
    apply Complex.norm_le_norm_of_mapsTo_ball hR (fun z hz=>ball_subset_closedBall (hRm hz)) hR0
    simpa using hu
  let p : ℝ → ℂ := fun t=>P (R (L t))
  let q : ℝ → ℂ := fun t=>dynamicalDepthPoint d hd c θ (t+(m:ℝ))
  have hp : ContinuousOn p (Ici s) :=
    hP.diff.continuousOn.comp (hR.continuousOn.comp hLc fun t ht=>(hL t ht).1)
      (fun t ht=>hRm (hL t ht).1)
  have hq : ContinuousOn q (Ici s) :=
    ((depthPoint_continuous hd hc θ).comp (continuous_id.add continuous_const)).continuousOn
  have hRlim : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa only [hR0] using (hR.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) one_pos)).tendsto
  have hpL : Tendsto p atTop (𝓝 (P 0)) :=
    (hP.diff.continuousOn.continuousAt (ball_mem_nhds _ one_pos)).tendsto.comp (hRlim.comp hL0)
  have he : ∀ t∈Ici s,(criticalIter d c)^[m] (p t)=(criticalIter d c)^[m] (q t) := by
    intro t ht
    have hpos : greenPotential d c 0<(d:ℝ)^(-(t+(m:ℝ))) := by
      rw [greenPotential_zero_of_mem hd hc]
      positivity
    change (criticalIter d c)^[m] (P (R (L t)))=(criticalIter d c)^[m] (dynamicalDepthPoint d hd c θ (t+(m:ℝ)))
    rw [hRe _ (hL t ht).1,depthPoint_iterate hd hpos m,add_sub_cancel_right,(hL t ht).2]
  have hlocal : ∀ t∈Ici s,∃ V : Set ℂ,IsOpen V ∧ p t∈V ∧ InjOn ((criticalIter d c)^[m]) V := by
    intro t ht
    apply local_iterate_inj_of_avoids_marks hd c m
    change (criticalIter d c)^[m] (P (R (L t)))∉centerMarks d c
    rw [hRe _ (hL t ht).1]
    exact hQ.maps (hL t ht).1
  obtain ⟨V,hVo,hV,hVi⟩ := local_iterate_inj_of_avoids_marks hd c m (z := P 0)
    (by rw [hbase];exact hQ.maps h0)
  obtain ⟨t₀,ht₀,htp,htq⟩ := ((eventually_ge_atTop s).and
    ((hpL.eventually (hVo.mem_nhds hV)).and (hland.eventually (hVo.mem_nhds hV)))).exists
  have htEq : p t₀=q t₀ := hVi htp htq (he t₀ ht₀)
  exact ⟨R,hR,hR0,fun u hu=>⟨hRm hu,hnorm u hu⟩,
    lift_eq (convex_Ici s).isPreconnected hp hq hlocal he ht₀ htEq⟩

end GeneralMultibrot.ActualBasedRayTransfer
