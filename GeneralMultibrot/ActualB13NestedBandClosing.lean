/- The complete physical A-to-B band closes by at most one genuine
deck turn of the actual small-hole ring. This supplies the last
rank cap without confusing arbitrary ambient universal deck
transformations and the peripheral generator. Reconstructed draft. -/
module
public import GeneralMultibrot.ActualB13ContinuedLiftLimit
public import GeneralMultibrot.ActualB13InteriorRingCapTurn
public import GeneralMultibrot.ActualPhysicalRayLoop
public import GeneralMultibrot.ActualPhysicalNestedRingBasedLine
public import GeneralMultibrot.CanonicalActualGapMarkedClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

theorem actual_nested_common_band_closed_deck {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){W K Q:Set ℂ}(hW:IsOpen W)(hK:IsCompact K)
    (hKQ:K⊆Q)(hQW:Q⊆W)(ha:a∈Q\K)
    (A:RingCoordinates W Q)(B:RingCoordinates W K)
    {α β:ℝ}(hαβ:α < β)(hβ1:β < α+1)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 1) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 1,A.P (V z)=physicalStrip hd c (z.2,z.1))
    {U:ℂ→ℂ}(hUd:DifferentiableOn ℂ U (S A.h))(hUm:MapsTo U (S A.h) (S B.h))
    (hUP:∀z∈S A.h,B.P (U z)=A.P z):
    ∃x y:ℂ,x∈S B.h∧y∈S B.h∧B.P x=a∧B.P y=a∧
      Tendsto (fun t:ℝ=>U (V (α,t))) (𝓝[>]0) (𝓝 x)∧
      Tendsto (fun t:ℝ=>U (V (β,t))) (𝓝[>]0) (𝓝 y)∧
      ∃n:ℤ,y=x+n∧|(n:ℝ)|≤1:=by
  let S₀:=Icc α β×ˢIoo (0:ℝ) 1
  let L:=fun z:ℝ×ℝ=>U (V z)
  have hLc:ContinuousOn L S₀:=hUd.continuousOn.comp hVc hVm
  have hLm:MapsTo L S₀ (S B.h):=hUm.comp hVm
  have hLP:∀z∈S₀,B.P (L z)=physicalStrip hd c (z.2,z.1):=fun z hz=>
    (hUP _ (hVm hz)).trans (hVP _ hz)
  have hEnd (θ:ℝ)(hθ:θ∈Icc α β)(hl:θ∈landingAngles d hd c a):
      ∃b∈S B.h,B.P b=a∧Tendsto (fun t:ℝ=>L (θ,t)) (𝓝[>]0) (𝓝 b):=by
    let κ:=completedRay hd c θ a
    have hκL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 a):=by
      simp only[physicalStrip_eq_angle_ray];exact hl
    have hκc:Continuous κ:=completedRay_continuous hd hc hκL
    have hκm:MapsTo κ (Ico 0 1) (W\K):=by
      intro t ht
      rcases ht.1.eq_or_lt with he|he
      · rw[←he]
        simpa[κ,completedRay,extendLanding] using (show a∈W\K from ⟨hQW ha.1,ha.2⟩)
      · have h':t∈Ioo (0:ℝ) 1:=⟨he,ht.2⟩
        rw[show κ t=physicalStrip hd c (t,θ) from by simp[κ,completedRay,extendLanding,he],
          ←hLP (θ,t) ⟨hθ,h'⟩]
        exact B.chart.af.maps (hLm ⟨hθ,h'⟩)
    let g:=fun t:ℝ=>cs B.h (L (θ,t))
    have hT:MapsTo (fun t:ℝ=>(θ,t)) (Ioo 0 1) S₀:=fun t ht=>⟨hθ,ht⟩
    have hgc:ContinuousOn g (Ioo 0 1):=(cs_diff B.chart.af.h_pos).continuousOn.comp
      (hLc.comp (continuous_const.prodMk continuous_id).continuousOn hT) (hLm.comp hT)
    have hgm:MapsTo g (Ioo 0 1) (ball 0 1):=fun t ht=>cs_mem B.chart.af.h_pos (hLm (hT ht))
    have hEq:∀t∈Ioo 0 1,(B.P ∘ ds B.h) (g t)=κ t:=by
      intro t ht
      change B.P (ds B.h (cs B.h (L (θ,t))))=κ t
      rw[ds_cs B.chart.af.h_pos (hLm (hT ht)),hLP _ (hT ht)]
      simp[κ,completedRay,extendLanding,ht.1]
    obtain ⟨v,hv,hvP,hvL⟩:=actual_continued_disk_lift_limit
      (actual_end_disk_cover B.chart.af) (hW.sdiff hK.isClosed) one_pos hκc.continuousOn hκm hgc hgm hEq
    refine ⟨ds B.h v,ds_mem B.chart.af.h_pos hv,?_,?_⟩
    · simpa[κ,completedRay,extendLanding] using hvP
    · refine (((ds_diff B.h).differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt.tendsto.comp hvL).congr' ?_
      filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
      exact ds_cs B.chart.af.h_pos (hLm (hT ht))
  obtain ⟨x,hx,hxP,hxL⟩:=hEnd α (left_mem_Icc.2 hαβ.le) hα
  obtain ⟨y,hy,hyP,hyL⟩:=hEnd β (right_mem_Icc.2 hαβ.le) hβ
  obtain ⟨n,hn⟩:=B.fibers x hx y hy (hxP.trans hyP.symm)
  let q:ℝ→ℝ×ℝ:=fun s=>(actualRayLoopAngle α β s,actualRayLoopPotential s)
  let γ:=L∘q
  have hQ:MapsTo q (Ioo 0 1) S₀:=fun t ht=>
    ⟨actualRayLoopAngle_mem hαβ.le t,actualRayLoopPotential_mem ht⟩
  have hQc:Continuous q:=by unfold q actualRayLoopAngle actualRayLoopPotential;fun_prop
  have hγc:ContinuousOn γ (Ioo 0 1):=hLc.comp hQc.continuousOn hQ
  have hγm:MapsTo γ (Ioo 0 1) (S B.h):=hLm.comp hQ
  have hγ0:Tendsto γ (𝓝[>]0) (𝓝 x):=by
    refine hxL.congr' ?_
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with s hs
    obtain ⟨h1,h2⟩:=actualRayLoop_beg α β hs.2.le
    simp[γ,q,h1,h2]
  have hChange:Tendsto (fun s:ℝ=>1-s) (𝓝[<]1) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hc : ContinuousAt (fun s:ℝ=>1-s) (1:ℝ) :=
        (continuous_const.sub continuous_id : Continuous (fun s:ℝ=>1-s)).continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    · filter_upwards[self_mem_nhdsWithin] with s hs
      exact sub_pos.2 hs
  have hγ1:Tendsto γ (𝓝[<]1) (𝓝 y):=by
    refine (hyL.comp hChange).congr' ?_
    filter_upwards[Ioo_mem_nhdsLT (show (2/3:ℝ) < 1 by norm_num)] with s hs
    obtain ⟨h1,h2⟩:=actualRayLoop_end α β hs.1.le
    simp[γ,q,h1,h2]
  let ζ:=TauCeti.extendIoo (0:ℝ) 1 x y γ
  have hζc:ContinuousOn ζ (Icc 0 1):=TauCeti.continuousOn_Icc_extendIoo hγc hγ0 hγ1
  have hζ0:ζ 0=x:=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hζ1:ζ 1=y:=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hζI:∀t∈Ioo (0:ℝ) 1,ζ t=γ t:=fun _ ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hζm:MapsTo ζ (Icc 0 1) (S B.h):=by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw[←h,hζ0];exact hx
    rcases ht.2.eq_or_lt with h'|h'
    · rw[h',hζ1];exact hy
    · rw[hζI _ ⟨h,h'⟩];exact hγm ⟨h,h'⟩
  have hζP:∀t∈Ioo (0:ℝ) 1,B.P (ζ t)=
      physicalStrip hd c (actualRayLoopPotential t,actualRayLoopAngle α β t):=by
    intro t ht
    rw[hζI _ ht]
    exact hLP _ (hQ ht)
  have hPos (t:ℝ)(ht:t∈Ioo (0:ℝ) 1):B.P (ζ t)≠a:=by
    intro he
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>]0) (𝓝 a):=by
      simp only[physicalStrip_eq_angle_ray];exact hα
    have hG:greenPotential d c a=0:=by
      simpa[completedRay,extendLanding] using completedRay_green hd hc hAL 0 le_rfl
    rw[←he,hζP _ ht,physicalStrip_green hd hc (actualRayLoopPotential_mem ht).1] at hG
    exact (actualRayLoopPotential_mem ht).1.ne' hG
  have hi:InjOn (B.P∘ζ) (Ico 0 1):=by
    intro s hs t ht he
    change B.P (ζ s)=B.P (ζ t) at he
    rcases hs.1.eq_or_lt with h|h <;> rcases ht.1.eq_or_lt with h'|h'
    · rw[←h,←h']
    · rw[←h,hζ0,hxP] at he
      exact (hPos t ⟨h',ht.2⟩ he.symm).elim
    · rw[←h',hζ0,hxP] at he
      exact (hPos s ⟨h,hs.2⟩ he).elim
    · rw[hζP _ ⟨h,hs.2⟩,hζP _ ⟨h',ht.2⟩] at he
      exact actual_physical_ray_loop_injective hd hc hαβ hβ1 ⟨h,hs.2⟩ ⟨h',ht.2⟩ he
  have he:ζ 1=ζ 0+n:=by rw[hζ0,hζ1,hn]
  exact ⟨x,y,hx,hy,hxP,hyP,hxL,hyL,n,hn,actual_simple_interior_deck_turn B.chart.af hζc hζm hi he⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
