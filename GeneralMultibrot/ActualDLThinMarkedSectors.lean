/-
Two old β-preimages lie in distinct true complementary inverse
sectors of the next characteristic pair. This is the degree-d
thin-obstacle two-attachment separation.
-/
module
public import GeneralMultibrot.ActualDLSectorPullbacks
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualRawStripNesting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDLSectorPullbacks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedCharacteristicSectorDiagram GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLThinMarkedSectors
set_option maxHeartbeats 1700000

/-- For a fixed model pair of true distinct old attachment points
mapping to the same β outside the next characteristic sector,
the two exact lifts of the complementary sector are disjoint
and are attached to the critical child at different vertices.
No binary symmetry or equal number of lanes is assumed. -/
theorem actual_two_old_preimages_separate_thin_child {d:ℕ}(hd:2≤d){c a b u v:ℂ}
    (hc:c∈multibrotSet d)(hu:criticalIter d c u=b)(hv:criticalIter d c v=b)(huv:u≠v)
    (hab:a≠c)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)(hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hcS:c∈inside hd c a A B)(hbS:b∉closure (inside hd c a A B))
    {K C:Set ℂ}(hFull:(criticalIter d c)⁻¹'C=K)(haC:a∈C)
    (hCS:C⊆closure (inside hd c a A B)):
    ∃(x y:ℂ)(P Q R U:ℝ),x≠y∧x∈K∧y∈K∧
      P<Q∧Q<P+1∧R<U∧U<R+1∧
      P∈landingAngles d hd c x∧Q∈landingAngles d hd c x∧
      R∈landingAngles d hd c y∧U∈landingAngles d hd c y∧
      u∈inside hd c x P Q∧v∈inside hd c y R U∧
      Disjoint (inside hd c x P Q) (inside hd c y R U)∧
      Disjoint K (inside hd c x P Q)∧Disjoint K (inside hd c y R U)∧
      u∉K∧v∉K:=by
  let f:=criticalIter d c
  let S:=inside hd c a A B
  let T:=inside hd c a B (A+1)
  have hA1:A+1∈landingAngles d hd c a:=by simpa using landingAngles_add_int hA 1
  have hEq:T=(closure S)ᶜ:=opposite_sector_compl_closure hd hc hAB hB1 hA hB
  have hT1:A+1<B+1:=by linarith
  have hcT:c∉T:=fun h=>(hEq ▸ h) (subset_closure hcS)
  have hbT:b∈T:=hEq.symm ▸ hbS
  obtain ⟨x,j,hx,hPx,hQx,huX,hBijX⟩:=actual_sector_pullback_at_point hd hc hB1 hT1 hB hA1 hab hcT
    (show f u∈T from by change criticalIter d c u∈T;rw[hu];exact hbT)
  obtain ⟨y,k,hy,hRy,hUy,hvY,hBijY⟩:=actual_sector_pullback_at_point hd hc hB1 hT1 hB hA1 hab hcT
    (show f v∈T from by change criticalIter d c v∈T;rw[hv];exact hbT)
  change f x=a at hx
  change f y=a at hy
  have hFullf:f⁻¹' C=K:=hFull
  let P:ℝ:=(B+(j:ℝ))/d
  let Q:ℝ:=(A+1+(j:ℝ))/d
  let R:ℝ:=(B+(k:ℝ))/d
  let U:ℝ:=(A+1+(k:ℝ))/d
  let X:=inside hd c x P Q
  let Y:=inside hd c y R U
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hLen:Q-P=U-R:=by dsimp[P,Q,R,U];ring
  have hPQ:P<Q:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hRU:R<U:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hQ1:Q<P+1:=by
    have he:Q-P=(A+1-B)/(d:ℝ):=by dsimp[P,Q];ring
    have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
    have hh:(A+1-B)/(d:ℝ)<1:=(div_lt_one hdR).2 (by linarith)
    linarith
  have hU1:U<R+1:=by linarith
  have hPow(t:ℝ)(l:ℤ):(phaseAngle ((t+(l:ℝ))/d))^d=phaseAngle t:=by
    rw[←phaseAngle_pow,show (d:ℝ)*((t+(l:ℝ))/d)=t+l by field_simp,phaseAngle_add_int]
  have hNE:x≠y:=by
    intro he
    have hx0:x≠0:=fun hh=>hab (by rw[hh] at hx;change criticalIter d c 0=a at hx;rw[criticalIter_zero (by omega:0<d) c] at hx;exact hx.symm)
    have hμ:cycleMultiplier d c x 1≠0:=by
      intro h
      obtain ⟨i,hi,hh⟩:=(cycleMultiplier_eq_zero_iff hd c x 1).1 h
      have hi0:i=0:=by omega
      exact hx0 (by simpa [hi0,orbitPoint] using hh)
    have hR':R∈landingAngles d hd c x:=by rw[he];exact hRy
    have hPr:(phaseAngle P)^d=(phaseAngle R)^d:=(hPow B j).trans (hPow B k).symm
    have hE:=actual_inverse_gap_sheet_at_fixed_unique hd hc hμ hPx hR' hPr hLen
    have hXY:X=Y:=by
      change gapSector hd c x P Q=gapSector hd c y R U
      rw[←he]
      exact hE
    have hvX:v∈X:=hXY.symm ▸ (show v∈Y from hvY)
    exact huv (hBijX.injOn huX hvX (hu.trans hv.symm))
  have hSubY:Y⊆(cut hd c x P Q)ᶜ:=by
    intro z hz hzG
    have hF:=hBijY.mapsTo hz
    have h1:=actual_completed_ray_maps (k:=1) (b:=x) hd hc P
    have h2:=actual_completed_ray_maps (k:=1) (b:=x) hd hc Q
    have hPe:actualClosedRay hd c ((d:ℝ)^1*P) ((f^[1]) x)=actualClosedRay hd c B a:=by
      rw[iterate_one,hx,closedRay_phase_eq,closedRay_phase_eq,pow_one,phaseAngle_pow]
      exact congrArg (fun w=>closedRay (chi d hd) c w a) (hPow B j)
    have hQe:actualClosedRay hd c ((d:ℝ)^1*Q) ((f^[1]) x)=actualClosedRay hd c (A+1) a:=by
      rw[iterate_one,hx,closedRay_phase_eq,closedRay_phase_eq,pow_one,phaseAngle_pow]
      exact congrArg (fun w=>closedRay (chi d hd) c w a) (hPow (A+1) j)
    rw[hPe] at h1
    rw[hQe] at h2
    rcases hzG with h|h
    · exact connectedComponentIn_subset _ _ hF (Or.inl (h1 h))
    · exact connectedComponentIn_subset _ _ hF (Or.inr (h2 h))
  have hDis:Disjoint X Y:=by
    refine disjoint_left.2 ?_
    intro z hz hz'
    have he:X=connectedComponentIn (cut hd c x P Q)ᶜ z:=connectedComponentIn_eq hz
    have hY:Y⊆X:=by rw[he];exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz' hSubY
    exact huv (hBijX.injOn huX (hY hvY) (hu.trans hv.symm))
  have hDisX:Disjoint K X:=by
    refine disjoint_left.2 ?_
    intro z hz hzX
    have hFC:z∈f⁻¹' C:=hFullf.symm ▸ hz
    have he:f z∈T:=hBijX.mapsTo hzX
    rw[hEq] at he
    exact he (hCS hFC)
  have hDisY:Disjoint K Y:=by
    refine disjoint_left.2 ?_
    intro z hz hzY
    have hFC:z∈f⁻¹' C:=hFullf.symm ▸ hz
    have he:f z∈T:=hBijY.mapsTo hzY
    rw[hEq] at he
    exact he (hCS hFC)
  have hxK:x∈K:=hFullf ▸ (show x∈f⁻¹'C from by change f x∈C;rw[hx];exact haC)
  have hyK:y∈K:=hFullf ▸ (show y∈f⁻¹'C from by change f y∈C;rw[hy];exact haC)
  exact ⟨x,y,P,Q,R,U,hNE,hxK,hyK,hPQ,hQ1,hRU,hU1,hPx,hQx,hRy,hUy,huX,hvY,hDis,hDisX,hDisY,
    fun h=>disjoint_left.1 hDisX h huX,fun h=>disjoint_left.1 hDisY h hvY⟩

end GeneralMultibrot.ActualDLThinMarkedSectors
