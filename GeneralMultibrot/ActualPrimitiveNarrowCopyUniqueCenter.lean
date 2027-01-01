/- Actual uniqueness of the defining-period center of a genuine
primitive narrow copy. This is needed for matched-center surgery:
the original two rays and full period determine the same actual
hyperbolic component, not merely a symbolic combinatorial class. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCopyReturns
public import GeneralMultibrot.ActualNarrowCopyUniqueCenter
public import GeneralMultibrot.ActualPrimitivePortraitCenter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualPrimitiveAllCopyReturns
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.UnboundedActualCenterCapPhysical
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.ActualLittleReturnStraightening GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitivePortraitCenter
namespace GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
set_option maxHeartbeats 2800000

/-- Any actual center of the prescribed period in the literal
primitive narrow-copy locus has the same defining root, hence is
the prescribed actual center. The boundary root case is excluded
by true hyperbolicity. No imported tuning classification. -/
theorem actual_primitive_narrow_copy_center_unique {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r b:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α γ,α∈landingAngles d hd a (orbitPoint d a x j)→
      γ∈landingAngles d hd a (orbitPoint d a x j)→α < γ→γ < α+1→B-A≤γ-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (hPar:r∈parabolicReturnParameters d p)
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    (hb:IsCenter d b p)(hrb:r∈closure (connectedComponentIn (hyperbolicLocus d) b))
    {w:ℂ}(hw:IsCenter d w p)(hCopy:w∈actualNarrowCopy hd E p A B r):w=b:=by
  let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    dsimp [G];rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact ParameterRaysCore.actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have hUo:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hp0:0<p:=by omega
  have hwL:=actual_center_mem_locus hd hw
  have hwH:=hw.hasAttractingCycle hd
  have hwNe:w≠r:=by intro he;exact hyperbolic_not_parabolicReturn hd hwH (show w∈parabolicReturnParameters d p by rwa [he])
  have hwW:w∈U:=(hCopy.2.resolve_left hwNe).1
  obtain ⟨y,hy,hyRep,hyA,hyB,_,R,hyK,_,_⟩:=actual_wake_primitive_narrow_copy_disjoint_returns hd hp E hE
    ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW w hCopy hwNe
  let L:=R.L
  have h0:0∈littleFill L:=R.zero
  obtain ⟨a',χ,ha',hχ0,J,V0,hJc,hJi,hV0o,hK0h,hV0U,hConj,hχ,_,hJo,_⟩:=
    actual_little_return_straightening_open hd hp0 L R.component R.connected R.bounded R.full R.skip h0
  have hJ0:J 0=0:=(hχ ⟨0,h0⟩).symm.trans hχ0
  have hImage:J ''littleFill L=filledJuliaSet d a':=by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      rw [←hχ ⟨v,hv⟩];exact (χ ⟨v,hv⟩).2
    · intro hz
      obtain ⟨v,hv⟩:=χ.surjective ⟨z,hz⟩
      exact ⟨v,v.2,(hχ v).symm.trans (congrArg Subtype.val hv)⟩
  let T:HybridGeom (a:=a') L J V0:=⟨ha',hJ0,hJc,hJi,hJo,hV0o,hK0h,hV0U,hConj,hImage⟩
  have hKfat:littleFill L⊆closure (fatouComponent d w 0):=
    (actual_center_little_fill_in_basin_closure hd hw L h0 T).2
  have hyCl:y∈closure (fatouComponent d w w):=by
    have hh:=image_mono (f:=criticalIter d w) hKfat hyK
    have he:criticalIter d w ''closure (fatouComponent d w 0)=closure (fatouComponent d w w):=by
      have hfw:criticalIter d w 0=w:=by simp [criticalIter,zero_pow (by omega:d≠0)]
      simpa [phaseFatou,hfw] using phase_iterate_closure_image hd hw 0 1
    rwa [he] at hh
  have hyJ:y∈frontier (filledJuliaSet d w):=landing_mem_boundary hd (globalChart d hd) hw.mem_multibrotSet (norm_phaseAngle A) hyA
  have hyFat:y∈frontier (fatouComponent d w w):=by
    rw [frontier,(fatouComponent_isOpen _ _ _).interior_eq]
    refine ⟨hyCl,?_⟩
    intro h
    exact disjoint_left.1 disjoint_interior_frontier (connectedComponentIn_subset _ _ h) hyJ
  obtain ⟨r',hr',hrP,C,Z,hC0,hZ0,hC,hZ,hHyp,hFix,hEnd,hNe,hNorm⟩:=
    actual_center_boundary_mark_radial_path hd hw hp hyFat hy.periodic.2 hyRep
  have h0':(0:ℝ)∈Ico 0 1:=⟨le_rfl,zero_lt_one⟩
  have hCA:A∈landingAngles d hd (C 0) (Z 0):=by rwa [hC0,hZ0]
  have hCB:B∈landingAngles d hd (C 0) (Z 0):=by rwa [hC0,hZ0]
  have hLR:=actual_two_rays_continue_along_hyperbolic_radial_path hd E hE hC hZ hHyp hFix
    (norm_phaseAngle A) (norm_phaseAngle B) hp0 hAP hBP hCA hCB
  let H:=connectedComponentIn (hyperbolicLocus d) w
  have hCImg:IsPreconnected (C '' Ico 0 1):=isPreconnected_Ico.image C hC
  have hCsub:C '' Ico 0 1⊆hyperbolicLocus d:=by rintro _ ⟨t,ht,rfl⟩;exact hHyp t ht
  have hCH(t:ℝ)(ht:t∈Ico 0 1):C t∈H:=by
    have hh:=hCImg.subset_connectedComponentIn (mem_image_of_mem C h0') hCsub (mem_image_of_mem C ht)
    rwa [hC0] at hh
  have hHW:H⊆U:=(actual_hyperbolic_component_inside_wake hd E hwH hPar hrA.2.2 hrB.2.2 hwW).trans sdiff_subset
  have hEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ico 0 1:=Ico_mem_nhdsLT zero_lt_one
  have hrCl:r'∈closure U:=mem_closure_of_tendsto hEnd (hEv.mono fun t ht=>hHW (hCH t ht))
  have hrM:r'∈multibrotSet d:=hyperbolicComponent_closure_subset_multibrot hd w hr'
  have hrNot:r'∉U:=by
    intro hrW
    obtain ⟨δ,hδ,K,hK,hGap⟩:=actual_wake_uniform_repelling_gap hd E hE (norm_phaseAngle A) hp0 hAP hUo hW hrW
    have hev:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),K≤‖cycleMultiplier d (C t) (Z t) p‖:=by
      filter_upwards [hEv,hEnd.eventually (ball_mem_nhds r' hδ)] with t ht hnear
      have hL:=(hLR t ht).1
      have htM:=attracting_mem_multibrotSet hd (hHyp t ht)
      have hL':Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (C t) (phaseAngle A) p)
          (𝓝[>] 0) (𝓝 (Z t)):=by
        apply hL.congr';exact Filter.Eventually.of_forall fun _=>by rw [actualPeriodicRay,dite_eq_left htM]
      exact (hGap (C t) hnear (hNe t ht) (Z t) hL').le
    exact (not_le_of_gt hK) (ge_of_tendsto hNorm hev)
  have hrCut:r'∈G:=(CutTopology.closure_comp hLine.1 _ hrCl).resolve_left hrNot
  have hrEq:r'=r:=by
    have h:r'∈({r}:Set ℂ):=by rw [←hLine.2];exact ⟨hrM,hrCut⟩
    exact h
  have hbL:=actual_center_mem_locus hd hb
  have hComp:=same_period_hyperbolic_closure_intersect_eq hd hwL hbL (hrEq ▸ hr') hrb
  obtain ⟨z,hz,hUn⟩:=hyperbolicComponent_unique_center hd hwL
  have hWz:w=z:=hUn w ⟨mem_connectedComponentIn hwH,hw⟩
  have hBz:b=z:=hUn b ⟨by rw [hComp];exact mem_connectedComponentIn (hb.hasAttractingCycle hd),hb⟩
  exact hWz.trans hBz.symm

end GeneralMultibrot.ActualPrimitiveNarrowCopyUniqueCenter
