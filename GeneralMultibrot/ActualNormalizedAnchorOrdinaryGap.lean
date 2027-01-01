/- Transfer the actual physical anchor exclusion to the exact
normalized child exterior coordinate, through a common whole
ordinary collar and one true analytic coordinate. A lower bound on
the physical collar modulus gives a uniform ordinary collar in the
normalized plane; no arbitrary Julia shape comparison. -/
module
public import GeneralMultibrot.ActualFilledChildPeripheralHeight
public import GeneralMultibrot.ActualGenericExteriorMetricCollar
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal
open GeneralMultibrot
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualAnnularEquilibriumEnergy GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_normalized_anchor_ordinary_gap {K V:Set ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nontrivial)
    {φ θ M:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (hVb:IsBounded V)(hMd:DifferentiableOn ℂ M V)(hMi:InjOn M V)
    (hMb:IsBounded (M '' V))
    {R L:ℝ}(hR:1<R)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    (hIn:roundInside K θ R⊆V)
    {φ' θ':ℂ→ℂ}(E':ExteriorPair (M '' K) φ' θ')
    {a:ℂ}(ha:a∈V)(haOff:a∉roundInside K θ R):
    let m:=Real.log R/(2*π)
    1+Real.exp (-(2*π*(16*L^2/m)+1))≤‖θ' (M a)‖:=by
  intro m
  let U:=roundInside K θ R
  let W:=M '' U
  let C:=M '' K
  have hm:0<m:=div_pos (Real.log_pos hR) (by positivity)
  have hKU:K⊆U:=subset_union_left
  have hKV:K⊆V:=hKU.trans hIn
  have hUo:IsOpen U:=actual_round_inside_open hK E hR
  have hUb:IsBounded U:=hVb.subset hIn
  have hUc:IsPreconnected U:=actual_round_inside_preconnected hK hKc hKn.nonempty E hR
  have hUf:IsPreconnected Uᶜ:=actual_round_inside_full E hR
  have hUs:IsSimplyConnected U:=actual_full_target_simplyConnected hUo hUc hUb hUf (hKn.nonempty.mono hKU)
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo (hMd.mono hIn) (hMi.mono hIn)
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    hUo hUs (hMd.mono hIn) (hMi.mono hIn)
  have hWb:IsBounded W:=hMb.subset (image_mono hIn)
  have hOut:IsPreconnected Wᶜ:=bounded_simplyConnected_full hWo hWs hWb
  have hCc:IsCompact C:=hK.image_of_continuousOn (hMd.continuousOn.mono hKV)
  have hCconn:IsPreconnected C:=hKc.image _ (hMd.continuousOn.mono hKV)
  have hCf:IsPreconnected Cᶜ:=by
    have hEq:φ' '' GeneralMultibrot.ExteriorWinding.exterior=Cᶜ:=by
      apply subset_antisymm E'.phi_maps.image_subset
      intro z hz
      exact ⟨θ' z,E'.theta_maps hz,E'.right z hz⟩
    rw [←hEq]
    exact (exterior_preconnected 1 zero_le_one).image _ E'.phi_diff.continuousOn
  have hCn:C.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hKn
    exact ⟨M x,mem_image_of_mem _ hx,M y,mem_image_of_mem _ hy,
      fun H=>hne (hMi (hKV hx) (hKV hy) H)⟩
  have hCW:C⊆W:=image_mono hKU
  -- Use the very same canonical exterior marking for the normalized hole.
  obtain ⟨P,h,Pend,hFib,_⟩:=actual_one_hole_universal_end E' hCc hCn.nonempty hWo hWs hWb hCW
  let B:RingCoordinates W C:=⟨φ',θ',P,h,E',Pend,hFib⟩
  have hFree:M '' (U\K)⊆W\C:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨mem_image_of_mem _ hz.1,?_⟩
    rintro ⟨w,hw,he⟩
    exact hz.2 (hMi (hKV hw) (hIn hz.1) he ▸ hw)
  have hH:m≤B.h:=actual_filled_child_peripheral_height hK hKc hKn.nonempty E hVb hMd hMi hR hIn hMb hFree E' Pend
  obtain ⟨G⟩:=marked_ring_height_exists hWo hCc hCW B
  let u:=smoothCut G
  have hBnd:16*L^2/B.h≤16*L^2/m:=
    div_le_div_of_nonneg_left (by positivity) hm hH
  have hEnergy:(∫⁻z,ENNReal.ofReal (‖CanonicalGauss.W u z‖^2))≤ENNReal.ofReal (16*L^2/m):=
    (actual_annular_cut_energy G hL0 hL).trans (ENNReal.ofReal_le_ofReal hBnd)
  have hNear:∀z∈C,u=ᶠ[𝓝 z] fun _=>1:=by
    intro z hz
    have H:G.u z<1/2:=by rw [G.low z hz];norm_num
    filter_upwards [G.cont.continuousAt.eventually_lt_const H] with w hw
    exact smoothCut_one G hw.le
  have hZero:∀z∉W,u z=0:=fun z hz=>smoothCut_zero G (by rw [G.high z hz];norm_num)
  have haW:M a∉W:=by
    rintro ⟨z,hz,he⟩
    exact haOff (hMi (hIn hz) ha he ▸ hz)
  exact actual_generic_exterior_metric_separation hCW hWb hOut (smoothCut_contDiff G) hNear hZero E'
    (by positivity :0≤16*L^2/m) hEnergy haW

end GeneralMultibrot.ActualNormalizedFilledEnd
