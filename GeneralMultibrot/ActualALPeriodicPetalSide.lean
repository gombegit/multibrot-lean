/- A same marked coarse ordinary SIDE retains the same actual
periodic child petal, not merely a common coarse bouquet.
A chosen actual pair of global rays separates its petal from
all other children. The entire real mark-free side has connected
ordinary image avoiding these two actual phase marks. Hence
any other complete noncusp access in that same interval lands
on the SAME physical side. No Julia local connectivity.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalActualRayOrdinarySides
public import GeneralMultibrot.CanonicalActualPairedCutConstruction
public import GeneralMultibrot.ActualALRelativeFlowerPairMaterial
public import GeneralMultibrot.ActualRelativeMarkedChildGeometry
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualALRelativeFlowerPairMaterial
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3800000

/-- Two actual complete noncusp accesses in one free real
ordinary interval cannot land on opposite sides of a true
occupied global ray pair at a designated marked point. -/
theorem actual_AL_same_free_interval_physical_ray_side {d:ℕ}(hd:2≤d){c p:ℂ}
    (hc:c∈multibrotSet d){a b:ℝ}(hab:a<b)(hb1:b<a+1)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p))
    (hb:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p))
    {K M:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)(R:ReflectedOrdinaryEnd θ P h)
    (hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hp:p∈K)(hpM:p∈M)
    (hL:(K∩inside hd c p a b).Nonempty)(hR:(K∩outside hd c p a b).Nonempty)
    {γ η:ℝ→ℂ}(hγ:Continuous γ)(hη:Continuous η)(hγOut:∀t∈Ioc (0:ℝ) 1,γ t∈Kᶜ)
    (hηOut:∀t∈Ioc (0:ℝ) 1,η t∈Kᶜ)
    (hγ0:γ 0∈K∩inside hd c p a b)(hη0:η 0∈K)(hηp:η 0≠p)
    {l u x y:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo l u))
    (hx:x∈Ioo l u)(hy:y∈Ioo l u)
    (hγPhase:Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
    (hηPhase:Tendsto (θ∘η) (𝓝[>] 0) (𝓝 (R.axisPhase y))):
    η 0∈inside hd c p a b:=by
  obtain ⟨Uo,Vo,hUV,hCover,_,_⟩:=dynamical_ray_pair_two_components hd hc hab hb1 ha hb
  let U:=inside hd c p a b
  let V:=outside hd c p a b
  obtain ⟨q₁,q₂,S,T,hq₁,hq₂,hqNe,hqA,hqB,hS,hT,hST,hFull,hComp,hLeft,hRight⟩:=
    actual_finer_ray_marking_full hd hc hab hb1 ha hb E hK hKF hp hL hR
  have hMark(z:ℝ)(hz:R.axisPhase z=q₁∨R.axisPhase z=q₂):z∈actualRealRayMarks hd c M R:=by
    rcases hz with he|he
    · refine ⟨stripExp (0,a),p,by rw[stripExp_norm];simp,hpM,?_,?_⟩
      · simpa [physicalStrip_as_ray] using ha
      · rw [he]
        exact hqA.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [Function.comp_def,completedRay,extendLanding,show 0<t from ht,physicalStrip_as_ray])
    · refine ⟨stripExp (0,b),p,by rw[stripExp_norm];simp,hpM,?_,?_⟩
      · simpa [physicalStrip_as_ray] using hb
      · rw [he]
        exact hqB.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [Function.comp_def,completedRay,extendLanding,show 0<t from ht,physicalStrip_as_ray])
  let J:=R.axisPhase '' Ioo l u
  have hJsub:J⊆sphere (0:ℂ) 1\{q₁,q₂}:=by
    rintro z ⟨w,hw,rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.2 (R.axisPhase_norm w),fun h=>disjoint_left.1 hFree (hMark w h) hw⟩
  have hcAxis:Continuous R.axisPhase:=continuous_exp.comp ((continuous_ofReal.comp R.bc).mul continuous_const)
  have hJconn:IsPreconnected J:=isPreconnected_Ioo.image _ hcAxis.continuousOn
  have hγE:∀ᶠ t in 𝓝[>] (0:ℝ),(θ∘γ) t∈exterior:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact E.theta_maps (hγOut t ⟨ht.1,ht.2.le⟩)
  have hηE:∀ᶠ t in 𝓝[>] (0:ℝ),(θ∘η) t∈exterior:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact E.theta_maps (hηOut t ⟨ht.1,ht.2.le⟩)
  have hγU:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈U:=
    hγ.continuousAt.tendsto.eventually (Uo.mem_nhds hγ0.2) |>.filter_mono nhdsWithin_le_nhds
  have hJS:J⊆S:=(hComp J hJsub hJconn).resolve_right (fun hJT=>by
    have hv:=hRight _ (hJT (mem_image_of_mem R.axisPhase hx)) (θ∘γ) hγPhase hγE
    have hv':∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈V:=by
      filter_upwards [hv,Ioo_mem_nhdsGT one_pos] with t hv ht
      change φ (θ (γ t)) ∈ V at hv
      rw [E.right _ (hγOut t ⟨ht.1,ht.2.le⟩)] at hv
      exact hv
    obtain ⟨t,hu,hv⟩:=(hγU.and hv').exists
    exact disjoint_left.1 hUV hu hv)
  have hηU:∀ᶠ t in 𝓝[>] (0:ℝ),η t∈U:=by
    have hu:=hLeft _ (hJS (mem_image_of_mem R.axisPhase hy)) (θ∘η) hηPhase hηE
    filter_upwards [hu,Ioo_mem_nhdsGT one_pos] with t hu ht
    change φ (θ (η t)) ∈ U at hu
    rw [E.right _ (hηOut t ⟨ht.1,ht.2.le⟩)] at hu
    exact hu
  have hηOff:η 0∉actualClosedRay hd c a p∪actualClosedRay hd c b p:=by
    intro hG
    have hMem:η 0∈filledJuliaSet d c∩(actualClosedRay hd c a p∪actualClosedRay hd c b p):=⟨hKF hη0,hG⟩
    rw [(actual_closed_pair_line hd hc ha hb).2] at hMem
    exact hηp hMem
  have hηUV:η 0∈U∪V:=hCover.symm ▸ hηOff
  exact hηUV.resolve_right (fun hv=>by
    have hv':∀ᶠ t in 𝓝[>] (0:ℝ),η t∈V:=
      hη.continuousAt.tendsto.eventually (Vo.mem_nhds hv) |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨t,hu,hv⟩:=(hηU.and hv').exists
    exact disjoint_left.1 hUV hu hv)

/-- In a genuine relative periodic bouquet, the complete mark-free
coarse side pins a SINGLE actual child petal. -/
theorem actual_AL_same_coarse_side_periodic_child {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom L)
    (hSub:littleFill L⊆littleFill Lold)(hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)(hP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (i:Fin p)(hKF:actualFlower L i⊆filledJuliaSet d c)
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair (actualFlower L i) φ θ)(R:ReflectedOrdinaryEnd θ P h)
    {γ η:ℝ→ℂ}(hγ:Continuous γ)(hη:Continuous η)
    (hγOut:∀t∈Ioc (0:ℝ) 1,γ t∈(actualFlower L i)ᶜ)
    (hηOut:∀t∈Ioc (0:ℝ) 1,η t∈(actualFlower L i)ᶜ)
    (j:Fin q)(hγ0:γ 0∈(criticalIter d c)^[j.val*p+i.val+1] '' littleFill L)
    (hη0:η 0∈actualFlower L i)
    (hγp:γ 0≠(criticalIter d c)^[i.val] y)(hηp:η 0≠(criticalIter d c)^[i.val] y)
    {l u x z:ℝ}(hFree:Disjoint (actualRealRayMarks hd c {(criticalIter d c)^[i.val] y} R) (Ioo l u))
    (hx:x∈Ioo l u)(hz:z∈Ioo l u)
    (hγPhase:Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
    (hηPhase:Tendsto (θ∘η) (𝓝[>] 0) (𝓝 (R.axisPhase z))):
    η 0∈(criticalIter d c)^[j.val*p+i.val+1] '' littleFill L:=by
  let f:=criticalIter d c
  let K:=actualFlower L i
  let b:=f^[i.val] y
  let C:=fun k:Fin q=>f^[k.val*p+i.val+1] '' littleFill L
  obtain ⟨hGeo,⟨u',v',hGap,hInj,hCensus,hSide⟩,_⟩:=
    actual_relative_marked_children_geometry hd hq i.isLt hc hy Lold L O.Ueq O.Vconn O.Vbounded O.zero
      G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hyK ha hP hMin
  have hG:=hGap j
  have hL:Tendsto (fun t=>physicalStrip hd c (t,u' j)) (𝓝[>] 0) (𝓝 b):=by
    simpa only [physicalStrip_eq_angle_ray,b,f,landingAngles,mem_ofPred_eq] using hG.1.1
  have hR:Tendsto (fun t=>physicalStrip hd c (t,v' j)) (𝓝[>] 0) (𝓝 b):=by
    simpa only [physicalStrip_eq_angle_ray,b,f,landingAngles,mem_ofPred_eq] using hG.1.2.1
  have hMat:=actual_relative_flower_every_pair_material hd hq hc hy Lold L O G hSub hyK ha hP hMin i
  have hOcc:=hMat.2 _ _ hG.1.2.2.1 hG.2 hG.1.1 hG.1.2.1
  have hγU:γ 0∈K∩inside hd c b (u' j) (v' j):=⟨mem_iUnion.2 ⟨j,hγ0⟩,hSide j ⟨hγ0,hγp⟩⟩
  have hKc:IsCompact K:=isCompact_iUnion fun k=>(hGeo k).2.2.1
  have hηU:=actual_AL_same_free_interval_physical_ray_side hd hc.1 hG.1.2.2.1 hG.2 hL hR
    E R hKc hKF hMat.1 (show b∈({b}:Set ℂ) from rfl)
    (closure_nonempty_iff.1 ⟨_,hOcc.1⟩) (closure_nonempty_iff.1 ⟨_,hOcc.2⟩)
    hγ hη hγOut hηOut hγU hη0 hηp hFree hx hz hγPhase hηPhase
  obtain ⟨k,hk⟩:=mem_iUnion.1 hη0
  have hηV:=hSide k ⟨hk,hηp⟩
  have he:k=j:=hInj ((actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap k).1 (hGap k).2 hG.1 hG.2
    ⟨η 0,hηV,hηU⟩).1)
  exact he ▸ hk

end GeneralMultibrot.ActualALMeasuredSelection
