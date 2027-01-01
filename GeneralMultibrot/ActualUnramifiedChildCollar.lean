/- The true unramified inverse component containing an actual child
includes a uniform ordinary collar of the whole child. Extra inverse
points of the same target cannot hide in that collar. -/
module
public import GeneralMultibrot.ActualPhaseARoundReturnPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_unramified_child_collar {d n:ℕ}(hd:2≤d)(c:ℂ)
    {A B:Set ℂ}(hAc:IsPreconnected A)(hB:IsCompact B)(hBn:B.Nonempty)
    {φA θA φB θB:ℂ→ℂ}(EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    (hMap:MapsTo ((criticalIter d c)^[n]) A B)
    {a:ℂ}(ha:a∈A){r R:ℝ}(hr:1<r)(hrR:r<R)
    (hAvoid:∀j:ℕ,0<j → j≤n → (criticalIter d c)^[j] 0∉roundInside B θB R)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let F:=((criticalIter d c)^[n])
    let V:=roundInside B θB R
    let U:=connectedComponentIn (F⁻¹'V) a
    let ε:=Real.exp (-(2*π*roundEnergyBound r L+1))
    InjOn F U∧roundInside A θA (1+ε)⊆U:=by
  intro F V U ε
  let v:=roundPhysicalCut B θB r
  let u:=physicalPulledCut U F v
  have hR:1<R:=hr.trans hrR
  have hF:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c n
  have hFc:=hF.continuous
  have hVo:IsOpen V:=actual_round_inside_open hB EB hR
  have hVb:IsBounded V:= (ordinaryNorm_closed_sublevel_bounded hB EB hBn.choose_spec hR.le).subset
    (fun z hz=>by change z∈roundInside B θB R at hz;rw [ordinaryNorm_roundInside_eq hR] at hz;exact (show ordinaryNorm B θB z<R from hz).le)
  have hVf:IsPreconnected Vᶜ:=actual_round_inside_full EB hR
  have hU:IsOpen U:=(hVo.preimage hFc).connectedComponentIn
  have hUb:IsBounded U:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
  have hUf:IsPreconnected Uᶜ:=actual_return_source_full hd hVo hVb hVf
  have haV:F a∈V:=Or.inl (hMap ha)
  have hAU:A⊆U:=hAc.subset_connectedComponentIn ha (fun z hz=>Or.inl (hMap hz))
  have hInj:InjOn F U:=by
    apply actual_full_noncritical_iterate_inj hd c hVo hVb hVf haV
    intro z hz j hj he
    have hZ:F z∈V:=(connectedComponentIn_subset (F⁻¹' V) a) hz
    have hT:(criticalIter d c)^[n-j] 0∈V:=by
      rw [←he,←iterate_add_apply,show n-j+j=n by omega]
      exact hZ
    exact hAvoid (n-j) (by omega) (by omega) hT
  have hFib:FiberBound F U V 1:=by
    intro w hw
    refine ⟨⟨fun _=>0,?_⟩⟩
    intro x y h
    exact Subtype.ext (hInj x.2.1 y.2.1 (x.2.2.trans y.2.2.symm))
  have hv:=actual_round_physical_cut_contDiff hB EB hr
  have hZero:=physical_round_cut_off_larger hB EB hr hrR
  have hu:ContDiff ℝ 1 u:=physicalPulledCut_contDiff hF hVo a hv hZero
  have hE0:0≤roundEnergyBound r L:=by unfold roundEnergyBound;positivity
  have hEn:=actual_physical_pulled_cut_energy_bound hF hVo a hv hZero hFib hE0
    (actual_round_physical_cut_energy hB EB hr hL0 hL)
  have hNear:∀z∈A,u=ᶠ[𝓝 z] fun _=>1:=by
    intro z hz
    have hh:∀ᶠ w in 𝓝 z,v (F w)=1:=
      hFc.continuousAt.eventually (roundPhysicalCut_one_near EB hr (hMap hz))
    filter_upwards [hU.mem_nhds (hAU hz),hh] with w hw hval
    exact (if_pos hw).trans hval
  have hOut:∀z∉U,u z=0:=by intro z hz;exact if_neg hz
  refine ⟨hInj,?_⟩
  intro z hz
  by_contra hzu
  have H:=actual_generic_exterior_metric_separation hAU hUb hUf hu hNear hOut EA hE0
    (by simpa using hEn) hzu
  rcases hz with hz|hz
  · exact hzu (hAU hz)
  · exact (not_le.2 hz.2) H

end GeneralMultibrot.ActualCircleEnergySeparation
