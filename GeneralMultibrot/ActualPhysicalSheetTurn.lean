/- A literal physical ray sheet between two real accesses bounds
their logarithmic turn by one in the true filled normalized chart.
The entire shell, low-end approach, and both physical ray germs
are retained. Degree-free Jordan winding gives the estimate. -/
module
public import GeneralMultibrot.ActualPhysicalRayLoop
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
public import GeneralMultibrot.ActualOuterAccessLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_physical_sheet_turn {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {Y K X:Set ℂ}(B:FilledEnd Y K)(ha:a∈K)(haJ:a∈filledJuliaSet d c)
    {b:ℂ}(D:DiskCoordinates B.D b)(Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    {p:ℂ→ℂ}(hp:Univ X p)(hp0:p 0=D.ψ (B.H a))
    {α θ:ℝ}(hα:α<θ)(hθ:θ<α+1)
    {V:ℝ×ℝ→ℂ}(hVd:ContinuousOn V (Icc α θ×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α θ×ˢIoo 0 1) (S Q.h))
    (hVphys:∀u∈Icc α θ×ˢIoo (0:ℝ) 1,B.Q (D.φ (Q.P (V u)))=physicalStrip hd c (u.2,u.1))
    (hLow:Tendsto (fun s:ℝ=>(V (α,s)).im) (𝓝[>] 0) (𝓝 0))
    {κ:ℝ→ℂ}{lam:ℂ→ℂ}(L:OuterAccessLift p Q.P Q.h κ lam)
    (hEnd:Tendsto (fun s:ℝ=>lam (V (θ,s))) (𝓝[>] 0) (𝓝 0))
    {β:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)(hβd:ContinuousOn β (Ioo 0 δ))
    (hβm:MapsTo β (Ioo 0 δ) (ball 0 1))(hβ0:Tendsto β (𝓝[>] 0) (𝓝 0))
    (hβphys:∀s∈Ioo 0 δ,B.Q (D.φ (p (β s)))=physicalStrip hd c (s,α))
    {y₀:ℂ}{N:ℂ→ℂ}(hN:ContinuousOn N (ball 0 1))(hNe:∀u∈ball (0:ℂ) 1,exp (N u)=p u-y₀):
    ∀ᶠ s:ℝ in 𝓝[>] 0,‖N (β s)-N (lam (V (α,s)))‖≤2*π:=by
  let w:=fun s:ℝ=>lam (V (actualRayLoopAngle α θ s,actualRayLoopPotential s))
  have hT:∀s∈Ioo (0:ℝ) 1,(actualRayLoopAngle α θ s,actualRayLoopPotential s)∈Icc α θ×ˢIoo 0 1:=
    fun s hs=>⟨actualRayLoopAngle_mem hα.le s,actualRayLoopPotential_mem hs⟩
  have hphys:∀s∈Ioo (0:ℝ) 1,B.Q (D.φ (p (w s)))=
      physicalStrip hd c (actualRayLoopPotential s,actualRayLoopAngle α θ s):=by
    intro s hs
    change B.Q (D.φ (p (lam (V (actualRayLoopAngle α θ s,actualRayLoopPotential s)))))=_
    rw[L.proj _ (hVm (hT s hs))]
    exact hVphys _ (hT s hs)
  have hwc:ContinuousOn w (Ioo 0 1):=L.holo.continuousOn.comp
    (hVd.comp (by unfold actualRayLoopAngle actualRayLoopPotential;fun_prop) hT) (fun s hs=>hVm (hT s hs))
  have hwm:MapsTo w (Ioo 0 1) (ball 0 1):=fun s hs=>L.maps (hVm (hT s hs))
  have hw1:Tendsto w (𝓝[<] 1) (𝓝 0):=by
    have hsub:Tendsto (fun s:ℝ=>1-s) (𝓝[<] 1) (𝓝[>] 0):=by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · have H: Tendsto (fun s:ℝ=>1-s) (𝓝 1) (𝓝 (1-1)):= (continuous_const.sub continuous_id).tendsto _
        rw[sub_self] at H
        exact H.mono_left nhdsWithin_le_nhds
      · filter_upwards[self_mem_nhdsWithin] with s hs
        exact sub_pos.2 hs
    exact (hEnd.comp hsub).congr' (by
      filter_upwards[Ioo_mem_nhdsLT (show (2/3:ℝ)<1 by norm_num)] with s hs
      simp only[w,Function.comp,(actualRayLoop_end α θ hs.1.le).1,(actualRayLoop_end α θ hs.1.le).2])
  have hwi:InjOn (p ∘ w) (Ioo 0 1):=by
    intro s hs s' hs' he
    apply actual_physical_ray_loop_injective hd hc hα hθ hs hs'
    exact (hphys _ hs).symm.trans ((congrArg (B.Q ∘ D.φ) he).trans (hphys _ hs'))
  have haD:B.H a∈B.D:=B.CD (B.HC ▸ mem_image_of_mem _ ha)
  have hBase:B.Q (D.φ (p 0))=a:=by
    rw[hp0,D.left _ haD]
    exact B.QH (B.KV ha)
  have hNot:∀s∈Ioo (0:ℝ) 1,p (w s)≠p 0:=by
    intro s hs h
    have H:=hphys s hs
    rw[h,hBase] at H
    have G:=greenPotential_zero_of_mem_filled hd haJ
    rw[H,physicalStrip_green hd hc (actualRayLoopPotential_mem hs).1] at G
    exact (actualRayLoopPotential_mem hs).1.ne' G
  let O:=D.ψ '' (B.H '' B.V)
  have hO:IsOpen O:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (B.H.isOpenMap _ B.Vjordan.isOpen) (D.ψd.mono B.HV) (D.ψb.injOn.mono B.HV)
  have hOC:D.ψ '' B.C⊆O:=image_mono (B.HC ▸ image_mono B.KV)
  have hpO:p 0∈O:=hp0 ▸ ⟨B.H a,mem_image_of_mem _ (B.KV ha),rfl⟩
  have hOinj:InjOn (B.Q ∘ D.φ) O:=by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ he
    change B.Q (D.φ (D.ψ (B.H u)))=B.Q (D.φ (D.ψ (B.H v))) at he
    rw[D.left _ (B.HV (mem_image_of_mem _ hu)),D.left _ (B.HV (mem_image_of_mem _ hv))] at he
    have he':u=v:=(B.QH hu).symm.trans (he.trans (B.QH hv))
    rw[he']
  obtain ⟨ε,hε,hLowO⟩:=Q.chart.af.low O (hO.mem_nhdsSet.2 hOC)
  have hβp:Tendsto (fun s=>p (β s)) (𝓝[>] 0) (𝓝 (p 0)):=
    ((hp.diff.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt.tendsto).comp hβ0
  have hEv:∀ᶠ s:ℝ in 𝓝[>] 0,p (β s)=p (w s):=by
    filter_upwards[hβp (hO.mem_nhds hpO),hLow (Iio_mem_nhds hε),Ioo_mem_nhdsGT hδ,
      Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)] with s hβO hL hδs hs
    have hs1:s∈Ioo (0:ℝ) 1:=⟨hs.1,hs.2.trans (by norm_num)⟩
    have hVs:(α,s)∈Icc α θ×ˢIoo (0:ℝ) 1:=⟨left_mem_Icc.2 hα.le,hs1⟩
    have hwEq:w s=lam (V (α,s)):=by simp only[w,(actualRayLoop_beg α θ hs.2.le).1,(actualRayLoop_beg α θ hs.2.le).2]
    have hQp:p (w s)=Q.P (V (α,s)):=by rw[hwEq,L.proj _ (hVm hVs)]
    apply hOinj hβO (hQp ▸ hLowO _ (hVm hVs) hL)
    change B.Q (D.φ (p (β s)))=B.Q (D.φ (p (w s)))
    rw[hβphys _ hδs,hQp,hVphys _ hVs]
  obtain ⟨δ₀,hδ₀,hEq⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hEv
  let δ':=min δ₀ (min δ (1/3))
  have hδ':0<δ':=lt_min hδ₀ (lt_min hδ (by norm_num))
  have hδ'δ:δ'≤δ:=(min_le_right _ _).trans (min_le_left _ _)
  have hδ'3:δ'≤1/3:=(min_le_right _ _).trans (min_le_right _ _)
  filter_upwards[Ioo_mem_nhdsGT hδ'] with s hs
  have H:=actual_simple_access_turn_bound hN hNe hwc hwm hw1 hwi hNot
    (hδ'3.trans (by norm_num)) (hβd.mono (Ioo_subset_Ioo_right hδ'δ))
    (hβm.mono_left (Ioo_subset_Ioo_right hδ'δ)) hβ0
    (fun s hs=>hEq (Ioo_subset_Ioo_right (min_le_left _ _) hs)) hs
  have hW:w s=lam (V (α,s)):=by simp only[w,(actualRayLoop_beg α θ (hs.2.le.trans hδ'3)).1,
    (actualRayLoop_beg α θ (hs.2.le.trans hδ'3)).2]
  rwa[hW] at H

end GeneralMultibrot.ActualNormalizedFilledEnd
