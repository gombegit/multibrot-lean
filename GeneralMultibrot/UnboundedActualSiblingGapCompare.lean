/- Compare the true characteristic minimum at the actual child center
with the two closest literal rays supplied by an actual parent-side
slow radial portrait. There is no identification of parameter angles
with dynamic angles until the named neutral orbit is verified. -/
module
public import GeneralMultibrot.UnboundedActualNamedNeutralOrbit
public import GeneralMultibrot.UnboundedActualSlowPortraitRays
public import GeneralMultibrot.UnboundedSiblingShortestPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingGapCompare
open UnboundedActualNamedNeutralOrbit UnboundedSiblingAnglesGeneral
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualRayReturnOrder ActualShortestPortraitSector
open ActualDynamicalBoettcher ActualParameterBoettcher ExteriorCovering DynamicalRays ParameterRaysCore
set_option maxHeartbeats 2400000

theorem last_sibling_step {d p q:ℕ} (hd:2≤d)(hp:0<p)(hq:2≤q)(A B:ℤ):
    phaseAngle (gam d p A B q (q-1))=(phaseAngle (gam d p A B q q))^(d^p):=by
  obtain ⟨m,hm⟩:=gam_double hd hp A B q (q-1)
  rw [show q-(q-1)=1 by omega,mul_one] at hm
  rw [←phaseAngle_pow,show ((d^p:ℕ):ℝ)=(d:ℝ)^p by push_cast;rfl,hm,phaseAngle_add_int]

theorem last_sibling_gap_positive {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q){A B:ℤ}(hAB:A<B):
    gam d p A B q q<gam d p A B q (q-1):=by
  have hD:1<(d:ℝ)^p:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hp.ne'
  have hC:0<((B:ℝ)-A)/((d:ℝ)^(p*q)-1):=div_pos (sub_pos.2 (by exact_mod_cast hAB)) (den_pos hd hp (by omega))
  unfold gam
  rw [Nat.sub_self,mul_zero,pow_zero,one_mul,show q-(q-1)=1 by omega,mul_one,←mul_div_assoc']
  have he:=mul_lt_mul_of_pos_right hD hC
  rw [one_mul] at he
  linarith

theorem actual_sibling_gap_compare {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {r b c y:ℂ}(hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q)
    (hc:c∈multibrotSet d)(hy:ExactPeriodicPoint d c y p)
    {α β:ℝ}(hAP:(phaseAngle α)^(d^(p*q))=phaseAngle α)
    (hAR:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hA:α∈landingAngles d hd c y)
    (hMin:∀j:ℕ,∀s t:ℝ,s∈landingAngles d hd c (orbitPoint d c y j)→
        t∈landingAngles d hd c (orbitPoint d c y j)→s<t→t<s+1→β-α≤t-s)
    {A B:ℤ}(hAB:A<B) (hGWidth:gam d p A B q (q-1)<gam d p A B q q+1)
    (hG:∃ z,PeriodicPointOfPeriod d r z (p*q)∧‖cycleMultiplier d r z (p*q)‖=1∧
      Tendsto (DynamicalRays.rayPt (fun t=>globalChi d hd t.1 t.2) r (phaseAngle (gam d p A B q q)))
        (𝓝[>]0) (𝓝 z)):
    β-α≤gam d p A B q (q-1)-gam d p A B q q:=by
  obtain ⟨i,hi,hγ⟩:=actual_neutral_rays_named_orbit hd hq E hE hb hPrim hAP hAR
    (phaseAngle (gam d p A B q q)) (norm_phaseAngle _) hG
  have hγ1:gam d p A B q q∈landingAngles d hd c (orbitPoint d c y i):=by
    have hh:=phase_lands_iterate hd hc hA i
    change Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) c (phaseAngle ((d:ℝ)^i*α))) (𝓝[>]0) (𝓝 (orbitPoint d c y i)) at hh
    rw [show (d:ℝ)^i=((d^i:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,←hγ] at hh
    exact hh
  have hγ2:gam d p A B q (q-1)∈landingAngles d hd c (orbitPoint d c y i):=by
    have hP:orbitPoint d c (orbitPoint d c y i) p=orbitPoint d c y i:=by rw [←orbitPoint_add,add_comm p i,orbitPoint_add,hy.periodic.2]
    have hh:=landingAngles_mul hd hc hP hγ1
    change Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) c (phaseAngle ((d:ℝ)^p*gam d p A B q q))) (𝓝[>]0) (𝓝 (orbitPoint d c y i)) at hh
    rw [show (d:ℝ)^p=((d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,←last_sibling_step hd hb.1 hq A B] at hh
    exact hh
  exact hMin i _ _ hγ1 hγ2 (last_sibling_gap_positive hd hb.1 hq hAB) hGWidth

end GeneralMultibrot.UnboundedActualSiblingGapCompare
