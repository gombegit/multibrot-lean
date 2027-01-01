/- The actual physical access pair at a dividing fixed point of
the period-p return, with genuine external angle multiplication
and exact positive height rescaling. After normalization the
source power equation and earlier inclusion are true on a whole
small physical ray germ. -/
module
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
public import GeneralMultibrot.ActualOuterAccessReturnStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_physical_normalized_access_return {d p:ℕ}(hd:2≤d){c a b:ℂ}
    (hc:c∈multibrotSet d){Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(hK:K'⊆K)
    (J:NestedInclusion A B)(R:MarkedReturn A B ((criticalIter d c)^[p]) d)
    (ha:a∈K')(haF:(criticalIter d c)^[p] a=a)
    (D₁:DiskCoordinates A.D (A.H b))
    (D₂:DiskCoordinates B.D (B.H (((criticalIter d c)^[p]) b)))
    (hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)
    {θ θ':ℝ}(hθ:θ∈landingAngles d hd c a)
    (hθe:phaseAngle ((d:ℝ)^p*θ)=phaseAngle θ'):
    let κ₁:=D₂.ψ∘B.H∘landedPhysicalRay hd c a θ
    let κ₂:=D₂.ψ∘B.H∘landedPhysicalRay hd c a θ'
    let σ:=fun t:ℝ=>t/((d:ℝ)^p)
    let x:=D₁.ψ∘A.H∘landedPhysicalRay hd c a θ∘σ
    let f:=D₂.ψ∘J.G∘D₁.φ
    ∃ε>0,ContinuousOn x (Ico 0 ε)∧x 0=D₁.ψ (A.H a)∧
      Tendsto σ (𝓝[>] 0) (𝓝[>] 0)∧
      ∀t∈Ioo 0 ε,(x t)^d=κ₂ t∧f (x t)=κ₁ (σ t):=by
  intro κ₁ κ₂ σ x f
  let F:=((criticalIter d c)^[p])
  let e:ℝ:=(d:ℝ)^p
  have he:0<e:=by dsimp[e];positivity
  have hσ0:σ 0=0:=by simp[σ]
  have hσc:Continuous σ:=continuous_id.div_const _
  have hσ:Tendsto σ (𝓝[>] 0) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · exact (hσ0 ▸ hσc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards[self_mem_nhdsWithin] with t ht
      exact div_pos (show (0:ℝ)<t from ht) he
  have hF:Continuous F:=return_continuous d c p
  have hL:Tendsto (fun t:ℝ=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 a):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hθ
  have hL':Tendsto (fun t:ℝ=>physicalStrip hd c (σ t,θ)) (𝓝[>] 0) (𝓝 a):=hL.comp hσ
  have hFa:F a∈K':=by change (criticalIter d c)^[p] a∈K';rw[haF];exact ha
  have hGerm:=actual_marked_return_physical_germ A B hF R (hK ha) hFa
  have hJev:∀ᶠ w in 𝓝 a,w∈J.O:=J.openO.mem_nhds (J.KO ha)
  have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,
      physicalStrip hd c (σ t,θ)∈J.O∧
      physicalStrip hd c (σ t,θ)∈A.V∧F (physicalStrip hd c (σ t,θ))∈B.V∧
      R.G (A.H (physicalStrip hd c (σ t,θ)))=B.H (F (physicalStrip hd c (σ t,θ))):=
    hL' (hJev.and hGerm)
  obtain ⟨ε,hε,hLocal⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hEv
  have hσm:MapsTo σ (Ico 0 ε) (Ico 0 (ε/e)):=by
    intro t ht
    exact ⟨div_nonneg ht.1 he.le,(div_lt_div_iff_of_pos_right he).2 ht.2⟩
  have hγc:ContinuousOn (landedPhysicalRay hd c a θ∘σ) (Ico 0 ε):=
    (actual_landed_physical_ray_continuous hd hc hθ (div_pos hε he)).comp hσc.continuousOn hσm
  have hγm:MapsTo (landedPhysicalRay hd c a θ∘σ) (Ico 0 ε) A.V:=by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hpos
    · simpa[hσ0,landedPhysicalRay] using A.KV (hK ha)
    · have hpos':0<σ t:=div_pos hpos he
      simpa only[Function.comp_apply,landedPhysicalRay,if_neg (ne_of_gt hpos')] using
        (hLocal ⟨hpos,ht.2⟩).2.1
  have hAm:MapsTo A.H A.V A.D:=fun z hz=>A.HV (mem_image_of_mem _ hz)
  have hxC:ContinuousOn x (Ico 0 ε):=D₁.ψd.continuousOn.comp
    (A.H.continuous.continuousOn.comp hγc hγm) (hAm.comp hγm)
  refine ⟨ε,hε,hxC,by simp[x,hσ0,landedPhysicalRay],hσ,?_⟩
  intro t ht
  have hpos:0<σ t:=div_pos ht.1 he
  let w:=physicalStrip hd c (σ t,θ)
  have hwJ:w∈J.O:=(hLocal ht).1
  have hwV:w∈A.V:=(hLocal ht).2.1
  have hKD:A.H w∈A.D:=hAm hwV
  have hwF:F w=physicalStrip hd c (t,θ'):=by
    dsimp[w,F]
    rw[physicalStrip_iterate hd hc hpos p]
    have hts:(d:ℝ)^p*σ t=t:=by change e*(t/e)=t;field_simp
    rw[hts,physicalStrip_eq_angle_ray,physicalStrip_eq_angle_ray,hθe]
  have hx:x t=D₁.ψ (A.H w):=by simp[x,w,landedPhysicalRay,ne_of_gt hpos]
  have hκ₁:κ₁ (σ t)=D₂.ψ (B.H w):=by simp[κ₁,w,landedPhysicalRay,ne_of_gt hpos]
  have hκ₂:κ₂ t=D₂.ψ (B.H (F w)):=by simp[κ₂,landedPhysicalRay,ne_of_gt ht.1,hwF]
  have H:=hPow (D₁.ψ (A.H w)) (D₁.ψb.mapsTo hKD)
  rw[D₁.left _ hKD,(hLocal ht).2.2.2] at H
  refine ⟨by rw[hx,hκ₂];exact H.symm,?_⟩
  rw[hx,hκ₁]
  change D₂.ψ (J.G (D₁.φ (D₁.ψ (A.H w))))=D₂.ψ (B.H w)
  rw[D₁.left _ hKD,J.phys _ hwJ]

end GeneralMultibrot.ActualNormalizedFilledEnd
