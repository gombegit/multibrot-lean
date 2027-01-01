/- Uniform TRUE child ordinary lift through the parent's
preselected marked ring. The inverse is the low component
proved proper and covering; the only additional choice is one
integer input shift, used for the fixed middle near bound. -/
module
public import GeneralMultibrot.ActualB8OrdinaryNearAnchor
public import GeneralMultibrot.ActualNestedEndUniformLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_uniform_calibrated_child_ordinary_access {m H C:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C):
    ∃ε:ℝ,0<ε∧∀θ:ℝ,0<θ→∃C₀:ℝ,0<C₀∧
      ∀{P Q ρ:ℂ→ℂ}{h k:ℝ}(hmh:m≤h)(hhH:h≤H)
      (τ:EndTransport P Q ρ h k)(hτn:∀z∈S h,deriv τ.T z≠0)
      {L:ℂ→ℂ}(hLd:DifferentiableOn ℂ L (S θ))(hLm:MapsTo L (S θ) (S ε))
      (hLp:∀z∈S θ,L (z+1)=L z+1)
      (hLlow:∀a>0,∃b>0,∀z∈S θ,z.im<b→(L z).im<a)
      {g:ℂ→ℂ}(hgd:DifferentiableOn ℂ g (S h))(hgm:MapsTo g (S h) 𝔻)
      {w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)(hwC:dd 0 (g w)≤C),
      ∃F:ℂ→ℂ,∃j:ℤ,DifferentiableOn ℂ F (S θ)∧MapsTo F (S θ) (S h)∧
        (∀z∈S θ,F (z+1)=F z+1)∧
        (∀a>0,∃b>0,∀z∈S θ,z.im<b→(F z).im<a)∧
        (∀z∈S θ,τ.T (F z)=L (z+(j:ℂ)))∧
        dd 0 (g (F ((θ/2:ℝ)*I)))≤C₀:=by
  obtain ⟨η,ε,ζ,a,b,hη,hηm,hε,hζ,hζη,ha,hb,hInv⟩:=actual_uniform_positive_end_inverse hm
  refine ⟨ε,hε,?_⟩
  intro θ hθ
  obtain ⟨C₀,hC₀,hNear⟩:=actual_uniform_shifted_near_ordinary_lift hm hH hθ hC
  refine ⟨C₀,hC₀,?_⟩
  intro P Q ρ h k hmh hhH τ hτn L hLd hLm hLp hLlow g hgd hgm w hw hwi hwC
  obtain ⟨hεk,J,hJd,hJm,hJT,hJp,hJh,_⟩:=hInv hmh τ.d τ.m τ.per (actual_end_transport_uniform_low τ) hτn
  let Λ : ℂ→ℂ := fun z=>J (L z)
  have hΛm:MapsTo Λ (S θ) (S h):=(hJm.comp hLm).mono_right (S_mono (hηm.le.trans hmh))
  have hΛp:∀z∈S θ,Λ (z+1)=Λ z+1:=by
    intro z hz
    change J (L (z+1))=J (L z)+1
    rw[hLp _ hz,hJp _ (hLm hz)]
  obtain ⟨j,hFd,hFm,hFp,hFnear⟩:=hNear hmh hhH (hJd.comp hLd hLm) hΛm hΛp hgd hgm hw hwi hwC
  let F:=fun z:ℂ=>Λ (z+(j:ℂ))
  refine ⟨F,j,hFd,hFm,hFp,?_,?_,hFnear⟩
  · intro u hu
    obtain ⟨δ,hδ,hD⟩:=hLlow (a*u) (mul_pos ha hu)
    refine ⟨δ,hδ,?_⟩
    intro z hz hzδ
    have hzj:z+(j:ℂ)∈S θ:=add_mem hz j
    have hzδ':(z+(j:ℂ)).im<δ:=by simpa using hzδ
    have H₁:=hD _ hzj hzδ'
    have H₂: a*(F z).im≤(L (z+(j:ℂ))).im:=(hJh _ (hLm hzj)).1
    exact lt_of_mul_lt_mul_left (H₂.trans_lt H₁) ha.le
  · intro z hz
    exact hJT _ (hLm (add_mem hz j))

end GeneralMultibrot.ActualPhaseAB10
