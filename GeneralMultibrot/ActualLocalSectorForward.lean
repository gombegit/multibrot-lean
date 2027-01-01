/-
Private general-degree Multibrot.
Actual orientation-preserving forward sector germ at a noncritical
landing vertex. This identifies how child-piece contacts turn under the
return, without extending the full exterior map across the Julia set.
-/
module
public import GeneralMultibrot.ActualNestedRawStripMarks
public import GeneralMultibrot.ActualTubeSheetSelection

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.LittleCycleDynamics
noncomputable section
namespace GeneralMultibrot.ActualLocalSectorForward
set_option maxHeartbeats 1900000

/-- In a neighborhood of an actual regular landing vertex, an
oriented physical sector goes to the oriented sector between its
distinct image ray phases. It is a germ statement, not a false claim
that a critical sector maps one-to-one globally. -/
theorem local_periodic_sector_forward {d n:ℕ} (hd:2≤d) {c b b':ℂ}
    (hc:c∈multibrotSet d) {A B R:ℝ}
    (hAB:A<B) (hB1:B<A+1)
    (hR:(d:ℝ)^n*A<R) (hR1:R<(d:ℝ)^n*A+1)
    (hPhase:phaseAngle ((d:ℝ)^n*B)=phaseAngle R)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b))
    (hA':Tendsto (fun t=>physicalStrip hd c (t,(d:ℝ)^n*A)) (𝓝[>] 0) (𝓝 b'))
    (hB':Tendsto (fun t=>physicalStrip hd c (t,R)) (𝓝[>] 0) (𝓝 b'))
    (hb:(criticalIter d c)^[n] b=b')
    (hReg:deriv ((criticalIter d c)^[n]) b≠0) :
    let U:=connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    let V:=connectedComponentIn (actualClosedRay hd c ((d:ℝ)^n*A) b'∪actualClosedRay hd c R b')ᶜ
      (physicalStrip hd c (1,((d:ℝ)^n*A+R)/2))
    ∃ r>0,MapsTo ((criticalIter d c)^[n]) (U∩ball b r) V := by
  dsimp only
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let G:=actualClosedRay hd c A b∪actualClosedRay hd c B b
  let G':=actualClosedRay hd c (D*A) b'∪actualClosedRay hd c R b'
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let V:=connectedComponentIn (G')ᶜ (physicalStrip hd c (1,(D*A+R)/2))
  have hD:0<D:=by dsimp [D];positivity
  have hF:Continuous F:=return_continuous d c n
  have hGcont:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id)
  have hs := ((iterate_holo d c n).analyticAt b).hasStrictDerivAt.hasStrictFDerivAt_equiv hReg
  let e:=hs.toOpenPartialHomeomorph F
  have hbE:b∈e.source:=hs.mem_toOpenPartialHomeomorph_source
  obtain ⟨η,hη,hη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hA.eventually (e.open_source.mem_nhds hbE)).and (hB.eventually (e.open_source.mem_nhds hbE)))
  have hb'G:greenPotential d c b'=0:=by
    have e':Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (D*A))) (𝓝[>] 0) (𝓝 b'):=by
      simpa only [physicalStrip_eq_angle_ray] using hA'
    exact greenPotential_zero_of_mem_filled hd ((isClosed_filledJuliaSet hd c).frontier_subset
      (landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle _) e'))
  let N0:=e.source∩{z:ℂ|greenPotential d c (F z)<D*η}
  have hN0o:IsOpen N0:=e.open_source.inter (isOpen_lt (hGcont.comp hF) continuous_const)
  have hbN:b∈N0:=⟨hbE,by change greenPotential d c (F b)<D*η;rw [show F b=b' from hb,hb'G];exact mul_pos hD hη⟩
  have hPre:∀ z∈N0,F z∈G'→z∈G := by
    intro z hz h
    have hEqTarget {θ:ℝ} (hθ:θ=D*A∨θ=R)
        (hLand:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 b'))
        {t:ℝ} (ht:0≤t) (htz:completedRay hd c θ b' t=F z) : z∈G := by
      rcases ht.eq_or_lt with h0|h0
      · subst t
        have hFz:F z=b':=by simpa [completedRay,extendLanding] using htz.symm
        have hzB:z=b:=e.injOn hz.1 hbE (hFz.trans hb.symm)
        exact Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding,hzB]⟩
      let t':=t/D
      have ht'0:0<t':=div_pos h0 hD
      have htG:greenPotential d c (F z)=t:=htz ▸ completedRay_green hd hc hLand t ht
      have ht'η:t'<η:=(div_lt_iff₀ hD).2 (by have h':greenPotential d c (F z)<D*η:=hz.2;rw [htG] at h';simpa [mul_comm] using h')
      have hηAB:=hη' ⟨ht'0,ht'η⟩
      have htz':physicalStrip hd c (t,θ)=F z:=by simpa [completedRay,extendLanding,h0] using htz
      rcases hθ with hθA|hθR
      · rw [hθA] at htz'
        have heF:F (physicalStrip hd c (t',A))=F z:=by
          rw [show F (physicalStrip hd c (t',A))=physicalStrip hd c (D*t',D*A) from
            physicalStrip_iterate hd hc (q:=(t',A)) ht'0 n]
          rw [show D*t'=t by dsimp [t'];field_simp]
          exact htz'
        have hzA:z=physicalStrip hd c (t',A):=e.injOn hz.1 hηAB.1 heF.symm
        exact Or.inl ⟨t',ht'0.le,by simpa [completedRay,extendLanding,ht'0] using hzA.symm⟩
      · rw [hθR] at htz'
        obtain ⟨j,hθturn⟩:=phaseAngle_eq_iff.mp hPhase
        have hEq:physicalStrip hd c (t,D*B)=physicalStrip hd c (t,R):=by
          change physicalStrip hd c (t,(d:ℝ)^n*B)=_
          rw [hθturn,physical_turn]
        have heF:F (physicalStrip hd c (t',B))=F z:=by
          rw [show F (physicalStrip hd c (t',B))=physicalStrip hd c (D*t',D*B) from
            physicalStrip_iterate hd hc (q:=(t',B)) ht'0 n]
          rw [show D*t'=t by dsimp [t'];field_simp,hEq]
          exact htz'
        have hzB:z=physicalStrip hd c (t',B):=e.injOn hz.1 hηAB.2 heF.symm
        exact Or.inr ⟨t',ht'0.le,by simpa [completedRay,extendLanding,ht'0] using hzB.symm⟩
    rcases h with ⟨t,ht,htz⟩|⟨t,ht,htz⟩
    · exact hEqTarget (Or.inl rfl) hA' ht htz
    · exact hEqTarget (Or.inr rfl) hB' ht htz
  have hApproach:=actual_sector_isPreconnectedApproachAt hd hc hAB hB1 hA hB
  obtain ⟨N,hN,hNN,hNc⟩ := TauCeti.isPreconnectedApproachAt_def.mp hApproach _ (hN0o.mem_nhds hbN)
  obtain ⟨r,hr,hrN⟩:=Metric.mem_nhds_iff.mp hN
  let P:=U∩N
  have hPcon:IsPreconnected P:=hNc
  have hPimg:MapsTo F P (G')ᶜ:=fun z hz h=>connectedComponentIn_subset _ _ hz.1 (hPre z (hNN hz.2) h)
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA hB
  obtain ⟨_,_,_,_,hEV,_⟩:=dynamical_ray_pair_two_components hd hc hR hR1 hA' hB'
  obtain ⟨t,ht,htb⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
    (hA.eventually (ball_mem_nhds b hr))).exists
  have hCont:Continuous (fun θ:ℝ=>physicalStrip hd c (t,θ)):=
    continuousOn_univ.1 ((continuousOn_physicalStrip hd hc).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ=>ht))
  have hNear:∀ᶠ θ in 𝓝 A,physicalStrip hd c (t,θ)∈ball b r:=
    (hCont.tendsto A).eventually (isOpen_ball.mem_nhds htb)
  let τ:=min B (R/D)
  have hτ:A<τ:=lt_min hAB ((lt_div_iff₀ hD).2 (by rw [mul_comm];exact hR))
  have hI:∀ᶠ θ in 𝓝[>] A,θ∈Ioo A τ:=Ioo_mem_nhdsGT hτ
  obtain ⟨θ,hθ,hθb⟩:=(hI.and (hNear.filter_mono nhdsWithin_le_nhds)).exists
  let z:=physicalStrip hd c (t,θ)
  have hzP:z∈P:=⟨hEU ⟨(t,θ),⟨ht,⟨hθ.1,hθ.2.trans_le (min_le_left _ _)⟩⟩,rfl⟩,hrN hθb⟩
  have hFzV:F z∈V:=by
    change F (physicalStrip hd c (t,θ))∈V
    rw [show F (physicalStrip hd c (t,θ))=physicalStrip hd c (D*t,D*θ) from
      physicalStrip_iterate hd hc (q:=(t,θ)) ht n]
    have hθR:D*θ<R:=by
      have hh:= (lt_div_iff₀ hD).1 (hθ.2.trans_le (min_le_right _ _))
      simpa [mul_comm] using hh
    exact hEV ⟨(D*t,D*θ),⟨mul_pos hD ht,⟨mul_lt_mul_of_pos_left hθ.1 hD,hθR⟩⟩,rfl⟩
  have hPsub:F '' P⊆V:=by
    have hIm:= (hPcon.image _ hF.continuousOn).subset_connectedComponentIn (mem_image_of_mem F hzP) hPimg.image_subset
    have he:V=connectedComponentIn (G')ᶜ (F z):=connectedComponentIn_eq hFzV
    exact Eq.mpr (congrArg (fun S:Set ℂ=>F '' P⊆S) he) hIm
  exact ⟨r,hr,fun w hw=>hPsub ⟨w,⟨hw.1,hrN hw.2⟩,rfl⟩⟩

end GeneralMultibrot.ActualLocalSectorForward
