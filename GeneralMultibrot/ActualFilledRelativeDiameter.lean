/- Uniform relative diameter of every actual physical child
when represented in the true normalized filled parent. The
normalization is not a model replacement: it is the actual cap
chart and the genuine embedded half-funnel analytic inverse. -/
module
public import GeneralMultibrot.ActualNormalizedFilledEnd
public import GeneralMultibrot.ActualFilledHalfProjection
public import GeneralMultibrot.ActualPrimitiveFunnelRingHeight
public import GeneralMultibrot.ActualCompactDiskRelativeDiameter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualPrimitiveFunnelRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_filled_relative_diameter {B H y L δ:ℝ}
    (hB:0<B)(hy:0<y)(hL0:0≤L)(hδ:0<δ)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃ ε:ℝ,0<ε∧∀{Y K:Set ℂ}(A:FilledEnd Y K)
      {ι:Type}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
      (S₀:Sys Y F P h)(i:ι)(hP:P i=A.P)(hh:h i=A.h)
      (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
      (hY:Y⊆Kᶜ)(hyh:y<A.h/2)(hW:A.h⁻¹≤B)(hH:A.h≤H)
      {p:ℂ}(hp:p∈K)(D:DiskCoordinates A.D (A.H p))
      {T:Set ℂ}(hT:IsCompact T)(hTK:T⊆K)
      (hDia:δ*Metric.diam K≤Metric.diam T),
      ε≤Metric.diam (D.ψ '' (A.H '' T)):=by
  let r:=1/(1+Real.exp (-(2*π*(16*L^2*y⁻¹)+1)))
  let α:=(1-r)^2/(8*(1+r)^3)
  let β:=(1+r)/(1-r)^3
  let ε:=(α/β)^2*δ*Real.exp (-(2*π*H))
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r<1:=by
    dsimp[r]
    apply (div_lt_iff₀ (by positivity)).2
    simp only [one_mul]
    linarith [Real.exp_pos (-(2*π*(16*L^2*y⁻¹)+1))]
  have hα:0<α:=by dsimp[α];positivity
  have hβ:0<β:=by dsimp[β];positivity
  have hε:0<ε:=by dsimp[ε];positivity
  refine ⟨ε,hε,?_⟩
  intro Y K A ι F P h S₀ i hP hh hK hKc hKf hKn hY hyh hW hH p hp D T hT hTK hDia
  have hpC:A.H p∈A.C:=A.HC ▸ mem_image_of_mem _ hp
  obtain ⟨B₀,hB₀,hCc,hCconn,hCn,hCU,h0⟩:=actual_normalized_filled_end A hKc hKn hpC D
  have hCap:=actual_normalized_filled_cap_size hCc hCconn hCn hCU h0 B₀ hB
    (hB₀.symm ▸ hW) (hB₀.symm ▸ hH) hL0 hL
  let D₀:=A.C∪(A.J∘annularExp) '' verticalStrip y
  let V₀:=K∪A.P '' S y
  obtain ⟨hD₀o,hVJ,hD₀D,hQ,E,hEd,hEb,hEL,hER,hEK⟩:=
    actual_filled_half_projection A S₀ i hP hh hK hKc hKn.nonempty hY hy hyh
  have hKV:K⊆V₀:=subset_union_left
  have hFib:∀z∈S y,∀w∈S y,A.P z=A.P w→∃n:ℤ,w=z+n:=by
    intro z hz w hw he
    apply actual_sys_half_fibers S₀ i
    · rw [hh];exact ⟨hz.1,hz.2.trans hyh⟩
    · rw [hh];exact ⟨hw.1,hw.2.trans hyh⟩
    · simpa [hP] using he
  have hyh':y≤A.h:=(hyh.trans (half_lt_self A.U.af.h_pos)).le
  have hEx:A.P '' S y=V₀\K:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨Or.inr ⟨w,hw,rfl⟩,hY (A.U.af.maps (S_mono hyh' hw))⟩
    · rintro ⟨hz,hn⟩
      rcases hz with hz|hz
      · exact False.elim (hn hz)
      · exact hz
  obtain ⟨R,hRy⟩:=actual_funnel_ring_height hK hKc hKf hKn hY A.ext A.U hy hyh' hVJ hKV hEx hFib
  obtain ⟨C⟩:=actual_disk_coordinates hVJ.isOpen hVJ.isSimplyConnected hVJ.isBounded (hKV hp)
  have hRpos:0<R.h:=R.chart.af.h_pos
  have hRinv:R.h⁻¹≤y⁻¹:=(inv_le_inv₀ hRpos hy).2 hRy
  have hKcut:=actual_filled_cap_inner_radius hVJ.isOpen hVJ.isBounded hK hKc hKV hp R C
    (inv_pos.2 hy) hRinv hL0 hL
  let X:=C.ψ '' K
  let X₁:=C.ψ '' T
  have hXc:IsCompact X:=hK.image_of_continuousOn (C.ψd.continuousOn.mono hKV)
  have hX₁c:IsCompact X₁:=hT.image_of_continuousOn (C.ψd.continuousOn.mono (hTK.trans hKV))
  have hX₁X:X₁⊆X:=image_mono hTK
  have hXr:X⊆closedBall (0:ℂ) r:=by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall_zero_iff.2 (hKcut x hx)
  let g:=D.ψ∘E∘C.φ
  have hg:DifferentiableOn ℂ g (ball (0:ℂ) 1):=
    D.ψd.comp (hEd.comp C.φd C.φb.mapsTo) ((hEb.mapsTo.comp C.φb.mapsTo).mono_right hD₀D)
  have hgi:InjOn g (ball (0:ℂ) 1):=
    D.ψb.injOn.comp (hEb.injOn.comp C.φb.injOn C.φb.mapsTo)
      ((hEb.mapsTo.comp C.φb.mapsTo).mono_right hD₀D)
  have hImageK:C.φ '' X=K:=by
    ext z
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      rw [C.left _ (hKV hw)];exact hw
    · intro hz
      exact ⟨C.ψ z,mem_image_of_mem _ hz,C.left _ (hKV hz)⟩
  have hImageT:C.φ '' X₁=T:=by
    ext z
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      rw [C.left _ (hKV (hTK hw))];exact hw
    · intro hz
      exact ⟨C.ψ z,mem_image_of_mem _ hz,C.left _ (hKV (hTK hz))⟩
  have hEKimage:E '' K=A.C:=by rw [←A.HC];exact image_congr hEK
  have hETimage:E '' T=A.H '' T:=image_congr (hEK.mono hTK)
  have hgK:g '' X=D.ψ '' A.C:=by dsimp[g];rw [image_comp,image_comp,hImageK,hEKimage]
  have hgT:g '' X₁=D.ψ '' (A.H '' T):=by dsimp[g];rw [image_comp,image_comp,hImageT,hETimage]
  have hDia':δ*Metric.diam (C.φ '' X)≤Metric.diam (C.φ '' X₁):=by rwa [hImageK,hImageT]
  have hComp:=actual_disk_relative_diam_transfer hr.le hr1 C.φd C.φb.injOn hg hgi
    hXc hX₁c hX₁X hXr hδ.le hDia'
  rw [hgK,hgT] at hComp
  exact (mul_le_mul_of_nonneg_left hCap.1 (by positivity :0≤(α/β)^2*δ)).trans hComp

end GeneralMultibrot.ActualNormalizedFilledEnd
