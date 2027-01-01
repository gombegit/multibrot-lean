/- Assemble the actual side data from the physical chart, ray and mark
identities. There is no arbitrary puncture set, or projected ray. -/
module
public import GeneralMultibrot.ActualHyperbolicPrefixMarks
public import GeneralMultibrot.ActualRootCoordinateStart
public import GeneralMultibrot.DynamicalRays
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteStageCMarkControls
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2400000

lemma actual_width_fromHalfPlane_chi {q:ℝ}(hq:0<q)(hq1:q<1){v:ℂ}(hv:v∈Hp):
    fromHalfPlane (radius q) v=chi q (RootArmMix.cay v):=by
  have ht:=radius_in q hq hq1
  have hW:=width_from_half_maps ht.1.le ht.2 hv
  have hI:(scaleWidth (radius q):ℂ)*v+I≠0:=by
    apply RootArmMix.add_I_ne
    rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_nonneg (scaleWidth_pos ht.1.le ht.2).le hv.le
  have hh:=critical_ratio_fromHalfPlane ht.1.le ht.2 (RootArmMix.add_I_ne hv.le) hI
  have hEq:chi q (fromHalfPlane (radius q) v)=RootArmMix.cay v:=by
    change stageChi q (fromHalfPlane (radius q) v)=RootArmMix.cay v
    rw [stageChi_eq_coord hq]
    exact hh
  rw [←hEq,chi_chi hq hq1.le (mem_ball_zero_iff.1 hW).le]

lemma actual_open_halfplane_alignment {q:ℝ}(hq:0<q)(hq1:q<1){Φ Ψ:ℂ→ℂ}
    (hEq:EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1)){v:ℂ}(hv:v∈Hp):
    Φ v=Ψ (chi q (RootArmMix.cay v)):=by
  have ht:=radius_in q hq hq1
  rw [←actual_width_fromHalfPlane_chi hq hq1 hv,hEq (width_from_half_maps ht.1.le ht.2 hv)]
  change Φ v=Φ (toHalfPlane (radius q) (fromHalfPlane (radius q) v))
  rw [width_to_from ht.1.le ht.2 hv]

theorem actual_root_pre_adapter_scaled {d n k:ℕ}(hd:2≤d)(hk:0<k)
    {c₀:ℂ}(hc₀:c₀∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c₀)
    {q₁ M b:ℝ}(hq₁:0<q₁)(hq₁1:q₁<1)(hM:0<M)(hb:0<b)(hb1:b≤1)
    {c μ:ℝ→ℂ}(hcμ:∀ q∈Ioc 0 q₁,μ q∈ball (0:ℂ) 1∧c q=A.ψ (μ q))
    {ξ:ℂ}(hξ:‖ξ‖=1){Φ Ψ:ℝ→ℂ→ℂ}
    (hChart:∀ q∈Ioc 0 q₁,JordanChart (Ψ q)∧EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1))
    (hΨC:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc 0 q₁×ˢclosedBall 0 1))
    (hΦC:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Icc 0 q₁×ˢHp))
    (hModel:∀ q∈Ioc 0 q₁,Conf (Φ q) (fatouComponent d (c q) 0)∧Φ q I=0∧
      ∀ z∈Hp,(criticalIter d (c q))^[n] (Φ q z)=Φ q (normalizedReturn d ξ (radius q) z))
    (h0:(0:ℂ)∈interior (filledJuliaSet d (c 0)))
    (hRootAvoid:∀ v∈Hp,v≠I→Φ 0 v∉criticalPrefixSet d (c 0) (k*n))
    {w e u x:ℝ→ℂ} (hwC:ContinuousOn w (Icc 0 q₁))
    (hw:∀ q∈Icc (0:ℝ) q₁,0<(w q).re∧‖w q‖≤1-b)
    (hwEq:∀ q∈Ioc 0 q₁,w q=chi q (marks d ξ q k))
    (hStart0:Φ 0 (cinv (w 0))=orbitPoint d (c 0) 0 (k*n))
    (hOld:∀ q∈Ioc (0:ℝ) q₁,∀ j<k,chi q (marks d ξ q j)=0 ∨
      (‖chi q (marks d ξ q j)-1‖≤M*q ∧ ‖chi q (marks d ξ q j)-1‖≤b/8))
    (heC:ContinuousOn e (Ioc 0 q₁))(heN:∀ q∈Ioc (0:ℝ) q₁,‖e q‖=1)
    (heB:∀ q∈Ioc (0:ℝ) q₁,‖e q-1‖≤M*q∧‖e q-1‖≤1/50)
    (hu:∀ q∈Ioc (0:ℝ) q₁,‖u q‖=1∧x q=Ψ q (u q)∧chi q (u q)≠e q)
    {R:ℝ→ℝ→ℂ}(hRC:ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc 0 q₁×ˢIcc 0 1))
    {uRay:ℂ}(hRay:‖uRay‖=1)
    (hCM:∀ q∈Icc 0 q₁,c q∈multibrotSet d)
    {rayHeight:ℝ}(hh:0<rayHeight)
    (hR:∀ q∈Icc 0 q₁,x q∈frontier (fatouComponent d (c q) 0)∧R q 0=x q∧
      ∀ t>0,R q t=rayPt (fun p=>globalChi d hd p.1 p.2) (c q) uRay (rayHeight*t)) :
    Pre R (fun q=>orbitPoint d (c q) 0 (k*n)) (fun q=>criticalPrefixSet d (c q) (k*n))
      q₁ M b Ψ (Φ 0) w e u x:=by
  have hPrefix (q:ℝ)(hq:q∈Ioc 0 q₁): (0:ℂ)∈interior (filledJuliaSet d (c q)) ∧
      (∀ j:ℕ,Ψ q (marks d ξ q j)=orbitPoint d (c q) 0 (j*n)) ∧
      ∀ z∈closedBall (0:ℂ) 1,Ψ q z∈criticalPrefixSet d (c q) (k*n)→
        ‖z‖<1 ∧ ∃ j<k,z=marks d ξ q j:=by
    obtain ⟨hμ,hce⟩:=hcμ q hq
    obtain ⟨hF,hF0,hConj⟩:=hModel q hq
    rw [hce] at hF hConj ⊢
    exact actual_hyperbolic_prefix_chart (k:=k) hd hc₀ A hμ hξ hq.1 (hq.2.trans_lt hq₁1) hF hF0 hConj (hChart q hq).1 (hChart q hq).2
  refine ⟨hq₁,hq₁1,hM,(fun q hq=>(hChart q hq).1),hΨC,hRC,(fun q hq=>(hR q hq).2.1),hb,hb1,
    (fun q hq=>(hu q hq).1),(fun q hq=>(hu q hq).2.1),hwC,(fun q hq=>(hw q hq).1),(fun q hq=>(hw q hq).2),?_,hStart0,
    heC,heN,(fun q hq=>(heB q hq).1),(fun q hq=>(heB q hq).2),(fun q hq=>(hu q hq).2.2),?_,?_,hRootAvoid,?_⟩
  · intro q hq
    have hN:‖marks d ξ q k‖≤1:=((actual_marks_cont (by omega:d>0) hξ k).2 q ⟨hq.1,hq.2.trans_lt hq₁1⟩).le
    rw [hwEq q hq,chi_chi hq.1 (hq.2.trans hq₁1.le) hN]
    exact (hPrefix q hq).2.1 k
  · intro q hq z hz he
    obtain ⟨hn,j,hj,rfl⟩:=(hPrefix q hq).2.2 z hz he
    exact ⟨hn,hOld q hq j hj⟩
  · intro q hq t ht
    have hI:(0:ℂ)∈interior (filledJuliaSet d (c q)):=by
      rcases hq.1.eq_or_lt with h|h
      · have e:q=0:=h.symm
        rwa [e]
      · exact (hPrefix q ⟨h,hq.2⟩).1
    rcases ht.1.eq_or_lt with h|h
    · have hT:t=0:=h.symm
      rw [hT,(hR q hq).2.1]
      exact actual_basin_frontier_avoids_prefix hd hI (hR q hq).1
    · rw [(hR q hq).2.2 t h]
      exact fun hv=>ray_not_mem_filledJulia hd (globalChart d hd) (hCM q hq) hRay (mul_pos hh h)
        (interior_subset (criticalPrefix_interior hd hI hv))
  · refine hΦC.congr ?_
    intro p hp
    rcases hp.1.1.eq_or_lt with h|h
    · have he:p.1=0:=h.symm
      simp [Phq,he]
    · change Phq Ψ (Φ 0) p.1 p.2=Φ p.1 p.2
      unfold Phq
      rw [if_neg (not_le.2 h)]
      exact (actual_open_halfplane_alignment h (hp.1.2.trans_lt hq₁1) (hChart p.1 ⟨h,hp.1.2⟩).2 hp.2).symm

end GeneralMultibrot.ActualMotionQuasisymmetry
