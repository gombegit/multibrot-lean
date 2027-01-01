/- Complete physical finite-depth cap locality from the sole based-side
seed, actual all-degree phase charts, and true characteristic cap
incidence. The cap/side geometry and all covering pullbacks are checked;
only the uniform source Section 11.2(a) side-seed metric remains input. -/
module
public import GeneralMultibrot.UnboundedActualCapSideSeed
public import GeneralMultibrot.UnboundedActualCapEndpoint
public import GeneralMultibrot.UnboundedSatelliteCapIncidence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapLift GeneralMultibrot.UnboundedActualCapEndpoint
open GeneralMultibrot.UnboundedActualCapSideSeed
open GeneralMultibrot.UnboundedCenterCapBoundary GeneralMultibrot.UnboundedSatelliteCapIncidence
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYNetLoop (Sh S₀)
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualCharacteristicParameterWake (strip_zero_phaseAngle)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualRawStripExactSides
namespace GeneralMultibrot.UnboundedActualCapLocalization
set_option maxHeartbeats 3000000

/-- The actual full boundary of the finite preimage cap lies within
ρ+4 of a true d^h spoke whenever the genuine based-side seed holds
from normalized depth τ and the remaining r returns have rp≥τ. -/
theorem actual_cap_frontier_localization {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {Q A₀:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A₀ H) (hAm:∀ y∈H,‖A₀ y‖<1)
    (hAe:∀ y∈H,Q (A₀ y)=G.H j (exp (-y)))
    {a b τ ρ:ℝ} (hSeed:SideSeed d p hd c G j Q A₀ a b τ ρ)
    (hab:a<b) (hb1:b<a+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>]0) (𝓝 (G.H j 1)))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 (G.H j 1)))
    (hBphase:G.H j '' ball 0 1⊆sectorBelow hd c a b 1 (G.H j 1))
    (hOnly:∀ z∈centerMarks d c,z∈sectorBelow hd c a b 1 (G.H j 1)→z=orbitPoint d c 0 j)
    (hAvoid:Disjoint (frontier (sectorBelow hd c a b 1 (G.H j 1))) (centerMarks d c))
    (h r:ℕ) (hτ:τ≤(r*p:ℕ))
    {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P) :
    let V:=sectorBelow hd c a b 1 (G.H j 1)
    let U:=connectedComponentIn (((criticalIter d c)^[(h+r)*p])⁻¹' V) (orbitPoint d c 0 j)
    ∀ z∈frontier U,∃ w∈Sh (d^h),Near P (ρ+4) z (G.H j w):=by
  dsimp only
  let n:=(h+r)*p
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let q:=G.H j 1
  let a₀:=orbitPoint d c 0 j
  let V:=sectorBelow hd c a b 1 q
  let U:=connectedComponentIn (F⁻¹' V) a₀
  let D:ℝ:=(d:ℝ)^n
  let s:=1/D
  have hD:0<D:=by dsimp [D];positivity
  have hs:0<s:=by dsimp [s];positivity
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc.mem_multibrotSet one_pos hab hb1 hA hB
  have hqFr:q∈frontier V:=by
    have hh:=target_ray_segment hd hc.mem_multibrotSet one_pos hab hb1 hA hB
      (v:=stripExp (0,a)) (Or.inl rfl) (t:=0) ⟨le_rfl,zero_le_one⟩
    simpa [extendLanding] using hh
  have hReg:q∉criticalValueSet d c n:=by
    rintro ⟨i,hi,he⟩
    exact Set.disjoint_left.mp hAvoid hqFr ⟨i,he⟩
  have hVerts:{x:ℂ|x∈closure U∧F x=q}=G.H j '' {ζ:ℂ|ζ^(d^(h+r))=1}:=
    actual_center_cap_vertices hd hc G hj (h+r) hVJ.isOpen hVJ.isBounded
      (ActualRawStripExactSides.jordan_compl_preconnected hVJ) (jordan_traceConnected hVJ) hBphase hOnly hAvoid hqFr
  have hVgreen:∀ z∈closure V,greenPotential d c z≤1:=by
    have hCon:Continuous (fun z:ℂ=>greenPotential d c z):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    have hSub: V⊆{z:ℂ | greenPotential d c z≤1}:=by
      intro z hz
      exact (show greenPotential d c z<1 from hz.2).le
    exact closure_minimal hSub (isClosed_le hCon continuous_const)
  have hZgreen:∀ z∈frontier U,greenPotential d c z≤s:=by
    intro z hz
    have hFz:F z∈frontier V:=actual_component_frontier_maps hd c hVJ.isOpen hz
    have hLe:=hVgreen (F z) hFz.1
    dsimp [F] at hLe
    rw [greenPotential_iterate d hd] at hLe
    dsimp [s,D];rw [le_div_iff₀ hD];nlinarith
  have hLocalSide:∀ (x:ℂ),x∈closure U→F x=q→∀ (θ:ℝ),θ∈landingAngles d hd c x→
      ((phaseAngle θ)^(d^n)=phaseAngle a∨(phaseAngle θ)^(d^n)=phaseAngle b)→
      (∃ w∈Sh (d^h),Near P ρ x (G.H j w))∧
      ∀ t:ℝ,0<t→t≤s→∃ w∈Sh (d^h),Near P ρ (physicalStrip hd c (t,θ)) (G.H j w):=by
    intro x hxCl hxF θ hθ hθAB
    have hxVerts:x∈G.H j '' {ζ:ℂ|ζ^(d^(h+r))=1}:=hVerts ▸ ⟨hxCl,hxF⟩
    obtain ⟨ζ,hζ,rfl⟩:=hxVerts
    obtain ⟨h0,hPos⟩:=actual_preimage_side_localization hd hc G hj hQ hAc hAm hAe hSeed h r hP hζ hθ hθAB
    refine ⟨h0,?_⟩
    intro t ht htS
    have hd1:1<(d:ℝ):=by exact_mod_cast (by omega:1<d)
    have hd0:0<(d:ℝ):=by linarith
    have hlt:Real.logb (d:ℝ) t≤-(n:ℝ):=by
      rw [Real.logb_le_iff_le_rpow hd1 ht]
      rw [Real.rpow_neg hd0.le,Real.rpow_natCast,←one_div]
      exact htS
    let v:ℝ:= -Real.logb (d:ℝ) t - (h*p:ℕ)
    have hvs:τ≤v:=by
      have h1:(n:ℝ)=(h*p:ℕ)+(r*p:ℕ):=by dsimp [n];push_cast;ring
      dsimp [v];linarith
    obtain ⟨w,hw,hn⟩:=hPos v hvs
    have heq:dynamicalDepthPoint d hd c θ (v+(h*p:ℕ))=physicalStrip hd c (t,θ):=by
      change physicalStrip hd c ((d:ℝ)^(-(v+(h*p:ℕ))),θ)=physicalStrip hd c (t,θ)
      congr 1
      dsimp [v];rw [sub_add_cancel,neg_neg,Real.rpow_logb hd0 (ne_of_gt hd1) ht]
    rw [heq] at hn
    exact ⟨w,hw,hn⟩
  obtain ⟨α,β,hR,hDis,hFr⟩:=actual_raw_boundary_pairs hd hc.mem_multibrotSet one_pos hab hb1 hA hB hReg a₀
  intro z hz
  rcases hFr hz with hHigh|hSide
  · have hzG:greenPotential d c z=s:=le_antisymm (hZgreen z hz) hHigh
    obtain ⟨θ,x,hx,hFx,hθ,hθA,hNear⟩:=actual_cap_to_selected_side hd hc hab hb1 hA hB hReg hP hz hzG
    obtain ⟨w,hw,hW⟩:=(hLocalSide x hx hFx θ hθ (Or.inl hθA)).2 s hs le_rfl
    exact ⟨w,hw,(Near.trans hP hNear hW).mono (by linarith)⟩
  · obtain ⟨x,hx⟩:=mem_iUnion.mp hSide
    have hLoc:∀ u:ℂ,‖u‖=1→(u^(d^n)=stripExp (0,a)∨u^(d^n)=stripExp (0,b))→
        Tendsto (rayPt (χ d hd) c u) (𝓝[>]0) (𝓝 x.1)→z∈closedRay (χ d hd) c u x.1→
        ∃ w∈Sh (d^h),Near P (ρ+4) z (G.H j w):=by
      intro u hu huAB hLand hzR
      obtain ⟨θ,hθ⟩:=exists_real_angle hu
      have hθL:θ∈landingAngles d hd c x.1:=by change Tendsto (rayPt (χ d hd) c (phaseAngle θ)) _ _;rw [hθ];exact hLand
      have hθAB:(phaseAngle θ)^(d^n)=phaseAngle a∨(phaseAngle θ)^(d^n)=phaseAngle b:=by
        rw [hθ];simpa only [strip_zero_phaseAngle] using huAB
      obtain ⟨hVertex,hRay⟩:=hLocalSide x.1 x.2.1 x.2.2 θ hθL hθAB
      rcases hzR with hz'|⟨t,ht,rfl⟩
      · obtain ⟨w,hw,hW⟩:=hVertex
        exact ⟨w,hw,(hz'.symm ▸ hW).mono (by linarith)⟩
      · have htS:t≤s:=by
          have h0:=hZgreen _ hz
          rwa [ray_green hd (globalChart d hd) hc.mem_multibrotSet hu ht] at h0
        obtain ⟨w,hw,hW⟩:=hRay t ht htS
        rw [physicalStrip_eq_angle_ray,hθ] at hW
        exact ⟨w,hw,hW.mono (by linarith)⟩
    obtain ⟨haN,hbN,_,haP,hbP,haL,hbL⟩:=hR x
    rcases hx with hx|hx
    · exact hLoc _ haN (Or.inl haP) haL hx
    · exact hLoc _ hbN (Or.inr hbP) hbL hx

end GeneralMultibrot.UnboundedActualCapLocalization
