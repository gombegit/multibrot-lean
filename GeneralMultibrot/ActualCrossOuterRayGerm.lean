/- The actual landed predecessor ray selects the same local inverse
of the physical iterate at the prescribed dividing anchor as the
global based inverse map. Thus the cross-phase map takes the exact
outer access to its true positively rescaled predecessor. -/
module
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
public import GeneralMultibrot.ActualCrossPhaseRayPredecessor
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_normalized_ray_projection_germ {d:ℕ}(hd:2≤d){c a:ℂ}{Y K:Set ℂ}
    (B:FilledEnd Y K)(ha:a∈K){b:ℂ}(D:DiskCoordinates B.D b)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c a):
    ∀ᶠ t:ℝ in 𝓝[>] 0,B.Q (D.φ (D.ψ (B.H (landedPhysicalRay hd c a θ t))))=
      physicalStrip hd c (t,θ):=by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>] 0) (𝓝 a):=by
    simpa only[physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hθ
  filter_upwards[self_mem_nhdsWithin,hL (B.Vjordan.isOpen.mem_nhds (B.KV ha))] with t ht hV
  have ht0:0<t:=ht
  have hD:B.H (physicalStrip hd c (t,θ))∈B.D:=B.HV (mem_image_of_mem _ hV)
  rw[landedPhysicalRay,if_neg ht0.ne',D.left _ hD]
  exact B.QH hV

theorem actual_cross_outer_ray_germ {d t:ℕ}(hd:2≤d){c a₀ a₁:ℂ}(hc:c∈multibrotSet d)
    {Y₀ Y₁ K₀ K₁ X₀ X₁:Set ℂ}(B₀:FilledEnd Y₀ K₀)(B₁:FilledEnd Y₁ K₁)
    (ha₀:a₀∈K₀)(ha₁:a₁∈K₁){b₀ b₁:ℂ}
    (D₀:DiskCoordinates B₀.D b₀)(D₁:DiskCoordinates B₁.D b₁)
    {p₀ p₁ G:ℂ→ℂ}(hp₀:Univ X₀ p₀)(hp₁:Univ X₁ p₁)
    (hX₀:X₀⊆ball (0:ℂ) 1)(hX₁:X₁⊆ball (0:ℂ) 1)
    (hp₀a:p₀ 0=D₀.ψ (B₀.H a₀))
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hFreg:deriv ((criticalIter d c)^[t]) a₀≠0)
    (hRel:∀u∈ball (0:ℂ) 1,((criticalIter d c)^[t]) (B₀.Q (D₀.φ (p₀ (G u))))=
      B₁.Q (D₁.φ (p₁ u)))
    {α θ:ℝ}(hα:α∈landingAngles d hd c a₀)(hθ:θ∈landingAngles d hd c a₁)
    (hAngle:phaseAngle ((d:ℝ)^t*α)=phaseAngle θ)
    {R₀ R₁ l₀ l₁:ℂ→ℂ}{h₀ h₁:ℝ}
    (L₀:OuterAccessLift p₀ R₀ h₀ (D₀.ψ ∘ B₀.H ∘ landedPhysicalRay hd c a₀ α) l₀)
    (L₁:OuterAccessLift p₁ R₁ h₁ (D₁.ψ ∘ B₁.H ∘ landedPhysicalRay hd c a₁ θ) l₁):
    let σ:=fun s:ℝ=>s/((d:ℝ)^t)
    Tendsto σ (𝓝[>] 0) (𝓝[>] 0)∧
      ∃δ>0,∃v:ℝ→ℂ,ContinuousOn v (Ioo 0 δ)∧
        (∀s∈Ioo 0 δ,v s∈S h₁∧p₀ (G (l₁ (v s)))=
          D₀.ψ (B₀.H (landedPhysicalRay hd c a₀ α (σ s))))∧
        Tendsto (fun s=>l₁ (v s)) (𝓝[>] 0) (𝓝 0):=by
  intro σ
  let F:=(criticalIter d c)^[t]
  let e:ℝ:=(d:ℝ)^t
  have he:0<e:=by dsimp[e];positivity
  have hσ0:σ 0=0:=by simp[σ]
  have hσc:Continuous σ:=continuous_id.div_const _
  have hσ:Tendsto σ (𝓝[>] 0) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · exact (hσ0 ▸ hσc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards[self_mem_nhdsWithin] with s hs
      exact div_pos (show 0<s from hs) he
  refine ⟨hσ,?_⟩
  obtain ⟨ε₀,hε₀,u,huC,huM,hu0⟩:=L₀.arc
  obtain ⟨ε₁,hε₁,v,hvC,hvM,hv0⟩:=L₁.arc
  let ρ₀:=B₀.Q ∘ D₀.φ ∘ p₀
  have hρ₀a:ρ₀ 0=a₀:=by
    have haD:B₀.H a₀∈B₀.D:=B₀.CD (B₀.HC ▸ mem_image_of_mem _ ha₀)
    change B₀.Q (D₀.φ (p₀ 0))=a₀
    rw[hp₀a,D₀.left _ haD]
    exact B₀.QH (B₀.KV ha₀)
  obtain ⟨hρd,hρreg⟩:=actual_filled_projection_regular B₀ D₀ hp₀ hX₀
  let T:=F ∘ ρ₀
  have hTd:DifferentiableOn ℂ T (ball 0 1):=(iterate_holo d c t).differentiableOn.comp hρd (mapsTo_univ _ _)
  have hTreg:deriv T 0≠0:=by
    have H:=(((iterate_holo d c t) (ρ₀ 0)).hasDerivAt.comp 0
      ((hρd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt)).deriv
    change deriv T 0=deriv F (ρ₀ 0)*deriv ρ₀ 0 at H
    rw[H,hρ₀a]
    exact mul_ne_zero hFreg (hρreg _ h00)
  have hStrict:HasStrictDerivAt T (deriv T 0) 0:=(hTd.analyticAt (isOpen_ball.mem_nhds h00)).hasStrictDerivAt
  let E:= (hStrict.hasStrictFDerivAt_equiv hTreg).toOpenPartialHomeomorph T
  have hE0:(0:ℂ)∈E.source:=(hStrict.hasStrictFDerivAt_equiv hTreg).mem_toOpenPartialHomeomorph_source
  have hE₀:∀ᶠ s:ℝ in 𝓝[>] 0,l₀ (u (σ s))∈E.source:=(hu0.comp hσ) (E.open_source.mem_nhds hE0)
  have hGv:Tendsto (fun s=>G (l₁ (v s))) (𝓝[>] 0) (𝓝 0):=by
    have H:=((hGd.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt.tendsto).comp hv0
    rwa[hG0] at H
  have hE₁:=hGv (E.open_source.mem_nhds hE0)
  have hProj₀:∀ᶠ s:ℝ in 𝓝[>] 0,B₀.Q (D₀.φ (D₀.ψ (B₀.H (landedPhysicalRay hd c a₀ α (σ s)))))=
      physicalStrip hd c (σ s,α):=hσ (actual_normalized_ray_projection_germ hd B₀ ha₀ D₀ hα)
  have hProj₁:=actual_normalized_ray_projection_germ hd B₁ ha₁ D₁ hθ
  have hEv:∀ᶠ s:ℝ in 𝓝[>] 0,s∈Ioo 0 ε₁∧v s∈S h₁∧
      p₀ (G (l₁ (v s)))=D₀.ψ (B₀.H (landedPhysicalRay hd c a₀ α (σ s))):=by
    filter_upwards[Ioo_mem_nhdsGT hε₁,hσ (Ioo_mem_nhdsGT hε₀),hE₀,hE₁,hProj₀,hProj₁] with s hs₁ hs₀ hE0v hE1v hP0 hP1
    have huS: u (σ s)∈S h₀:=(huM _ hs₀).1
    have hvS: v s∈S h₁:=(hvM _ hs₁).1
    have hEqa:T (l₀ (u (σ s)))=physicalStrip hd c (s,θ):=by
      change F (B₀.Q (D₀.φ (p₀ (l₀ (u (σ s))))))=_
      rw[L₀.proj _ huS,(huM _ hs₀).2]
      change F (B₀.Q (D₀.φ (D₀.ψ (B₀.H (landedPhysicalRay hd c a₀ α (σ s))))))=_
      rw[hP0]
      change ((criticalIter d c)^[t]) (physicalStrip hd c (σ s,α))=_
      rw[physicalStrip_iterate hd hc hs₀.1 t]
      have hts:(d:ℝ)^t*σ s=s:=by change e*(s/e)=s;field_simp
      rw[hts,physicalStrip_eq_angle_ray,physicalStrip_eq_angle_ray,hAngle]
    have hEqb:T (G (l₁ (v s)))=physicalStrip hd c (s,θ):=by
      change ((criticalIter d c)^[t]) (B₀.Q (D₀.φ (p₀ (G (l₁ (v s))))))=_
      rw[hRel _ (L₁.maps hvS),L₁.proj _ hvS,(hvM _ hs₁).2]
      exact hP1
    have hSame:=E.injOn hE1v hE0v (hEqb.trans hEqa.symm)
    change G (l₁ (v s))=l₀ (u (σ s)) at hSame
    refine ⟨hs₁,hvS,?_⟩
    rw[hSame,L₀.proj _ huS,(huM _ hs₀).2]
    rfl
  obtain ⟨δ,hδ,hSmall⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hEv
  have hδle:δ≤ε₁:=by
    by_contra! H
    have hs:(ε₁+δ)/2∈Ioo 0 δ:=⟨by linarith,by linarith⟩
    have h:= (hSmall hs).1.2
    linarith
  exact ⟨δ,hδ,v,hvC.mono (Ioo_subset_Ioo_right hδle),fun s hs=>(hSmall hs).2,hv0⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
