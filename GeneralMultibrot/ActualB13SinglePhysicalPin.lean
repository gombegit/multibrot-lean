/- SOURCE ONLY, not kernel checked. A positive-height pin on the
literal returned-beta path suffices. No injectivity of the
global folded projection or arbitrary equality of deck branches.
The B10 provider must RETAIN its selected Gamma_0 low limit and
D_s(zret(beta,s))=zraw(beta,s), intermediate Gamma_i equalities.
This file does not claim the provider already exports them. -/
module
public import GeneralMultibrot.ActualB8CommonCrossDisk
public import GeneralMultibrot.ActualMarkedLittleReturn
public import GeneralMultibrot.ActualRayStripPullback
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000
local notation "𝔻" => ball (0:ℂ) 1

/-- Two physical arcs whose images agree eventually and whose limits
are the same actual regular divider agree at every sufficiently
small positive height. This is local physical injectivity, NOT a
claim of injectivity on an entire dynamical ray or inverse sheet. -/
theorem actual_B13_eventual_physical_pin {a b:ℝ→ℂ}{x:ℂ}
    {F:ℂ→ℂ}(hFd:Differentiable ℂ F)(hReg:deriv F x≠0)
    (ha:Tendsto a (𝓝[>] (0:ℝ)) (𝓝 x))
    (hb:Tendsto b (𝓝[>] (0:ℝ)) (𝓝 x))
    (hEq:∀ᶠ s in 𝓝[>] (0:ℝ), F (a s)=F (b s)):
    ∀ᶠ s in 𝓝[>] (0:ℝ), a s=b s:=by
  have hs:HasStrictDerivAt F (deriv F x) x:=
    (hFd.analyticAt x).hasStrictDerivAt
  obtain ⟨V,hV,hVo,hxV⟩:=_root_.eventually_nhds_iff.1
    (hs.hasStrictFDerivAt_equiv hReg).eventually_left_inverse
  filter_upwards [ha.eventually (hVo.mem_nhds hxV),
    hb.eventually (hVo.mem_nhds hxV),hEq] with s has hbs he
  rw[←hV (a s) has,←hV (b s) hbs,he]

/-- For the actual return of a repelling divider, the shorter
return has nonzero derivative. The full repelling assumption
is used only through the nonzero full-period derivative. -/
theorem actual_B13_short_return_regular {d t N:ℕ}(hd:2≤d)
    {c x:ℂ}(ht:t≤N)
    (hFull:deriv ((criticalIter d c)^[N]) x≠0):
    deriv ((criticalIter d c)^[t]) x≠0:=by
  intro hz
  obtain ⟨j,hj,hzj⟩:=(iterate_deriv_zero_iff hd c x t).1 hz
  apply hFull
  exact (iterate_deriv_zero_iff hd c x N).2
    ⟨j,hj.trans_le ht,hzj⟩

/-- Literal disk-lift uniqueness after the common return. Regularity
of the reference projection on the disk forces regularity of the
return-composed projection along V, by the chain rule. No global
one-hole injectivity is required for this argument. -/
theorem actual_B13_single_pin_disk_square
    {U V Q R:ℂ→ℂ}
    (hUd:DifferentiableOn ℂ U 𝔻)(hUm:MapsTo U 𝔻 𝔻)
    (hVd:DifferentiableOn ℂ V 𝔻)(hVm:MapsTo V 𝔻 𝔻)
    (hQd:DifferentiableOn ℂ Q 𝔻)
    (hRd:DifferentiableOn ℂ R 𝔻)(hRreg:∀z∈𝔻,deriv R z≠0)
    (hU:∀z∈𝔻,Q (U z)=R z)(hV:∀z∈𝔻,Q (V z)=R z)
    {z₀:ℂ}(hz₀:z₀∈𝔻)(hPin:U z₀=V z₀):
    EqOn U V 𝔻:=by
  have hQreg:∀z∈𝔻,deriv Q (V z)≠0:=by
    intro z hz hzero
    have hQ':HasDerivAt Q (deriv Q (V z)) (V z):=
      (hQd.differentiableAt (isOpen_ball.mem_nhds (hVm hz))).hasDerivAt
    have hV':HasDerivAt V (deriv V z) z:=
      (hVd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hEq:Q∘V=ᶠ[𝓝 z] R:=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun w hw=>hV w hw)
    have hD:= (hQ'.comp z hV').congr_of_eventuallyEq hEq.symm
    exact hRreg z hz (by rw[hD.deriv,hzero,zero_mul])
  have hLocal:∀z∈𝔻,∃O:Set ℂ,IsOpen O∧V z∈O∧InjOn Q O:=by
    intro z hz
    have hs:HasStrictDerivAt Q (deriv Q (V z)) (V z):=
      (hQd.analyticAt (isOpen_ball.mem_nhds (hVm hz))).hasStrictDerivAt
    obtain ⟨O,hO,hOo,hzO⟩:=_root_.eventually_nhds_iff.1
      (hs.hasStrictFDerivAt_equiv (hQreg z hz)).eventually_left_inverse
    exact ⟨O,hOo,hzO,fun x hx y hy he=>by rw[←hO x hx,←hO y hy,he]⟩
  have hh:EqOn V U 𝔻:=local_lift_eq (convex_ball (0:ℂ) 1).isPreconnected
    hVd.continuousOn hUd.continuousOn hLocal
    (fun z hz=>(hV z hz).trans (hU z hz).symm) hz₀ hPin.symm
  exact fun z hz=>(hh hz).symm

/-- Adapter for the *same* corrected raw round. The retained B10
data give the two physical low limits (hParentLow and hChildLow):
the former uses the intermediate raw Gamma at reverse q-j,
then the actual i forward shifts; the latter uses the same
Gamma_0 and the child based inverse. hOuter records membership
of the actual chosen child pin in its outer ring. The lift
provider is exactly the arbitrary-pin form of
actual_marked_cross_disk_lift, with the actual filled-end
geometry supplying the outer-ring test. -/
theorem actual_B13_retained_round_from_single_physical_pin
    {F Φ₀ Φk Ψ₀ Ψk J J' Dₛ G₀:ℂ→ℂ}{x:ℂ}{γ:ℝ→ℂ}
    {Outer:Set ℂ}
    (hFd:Differentiable ℂ F)(hReg:deriv F x≠0)
    (hΦ₀d:DifferentiableOn ℂ Φ₀ 𝔻)
    (hΦ₀reg:∀z∈𝔻,deriv Φ₀ z≠0)
    (hΨkd:DifferentiableOn ℂ Ψk 𝔻)
    (hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)
    (hJ'd:DifferentiableOn ℂ J' 𝔻)(hJ'm:MapsTo J' 𝔻 𝔻)
    (hDd:DifferentiableOn ℂ Dₛ 𝔻)(hDm:MapsTo Dₛ 𝔻 𝔻)
    (hG₀d:DifferentiableOn ℂ G₀ 𝔻)(hG₀m:MapsTo G₀ 𝔻 𝔻)
    (hJ:∀z∈𝔻,F (Φk (J z))=Φ₀ z)
    (hJ':∀z∈𝔻,F (Ψk (J' z))=Ψ₀ z)
    (hD:∀z∈𝔻,Φ₀ (Dₛ z)=Φ₀ z)
    (hG₀:∀z∈𝔻,Ψ₀ (G₀ z)=Φ₀ z)
    (hγ:∀ᶠ s in 𝓝[>] (0:ℝ),γ s∈𝔻)
    (hParentLow:Tendsto (fun s=>Φk (J (Dₛ (γ s))))
      (𝓝[>] (0:ℝ)) (𝓝 x))
    (hChildLow:Tendsto (fun s=>Ψk (J' (G₀ (γ s))))
      (𝓝[>] (0:ℝ)) (𝓝 x))
    (hOuter:∀ᶠ s in 𝓝[>] (0:ℝ),J' (G₀ (γ s))∈Outer)
    (hProvider:∀u∈𝔻,∀v∈𝔻,v∈Outer→Φk u=Ψk v→
      ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧
        G u=v∧∀z∈𝔻,Ψk (G z)=Φk z):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧
      (∀z∈𝔻,Ψk (G z)=Φk z)∧
      EqOn (G∘J∘Dₛ) (J'∘G₀) 𝔻:=by
  have he:∀ᶠ s in 𝓝[>] (0:ℝ),
      F (Φk (J (Dₛ (γ s))))=F (Ψk (J' (G₀ (γ s)))):=by
    filter_upwards [hγ] with s hs
    rw[hJ _ (hDm hs),hD _ hs,hJ' _ (hG₀m hs),hG₀ _ hs]
  have hp:=actual_B13_eventual_physical_pin hFd hReg hParentLow hChildLow he
  obtain ⟨s,⟨hs,hOut⟩,hsPin⟩:=((hγ.and hOuter).and hp).exists
  obtain ⟨G,hGd,hGm,hPin,hG⟩:=
    hProvider _ (hJm (hDm hs)) _ (hJ'm (hG₀m hs)) hOut hsPin
  refine ⟨G,hGd,hGm,hG,?_⟩
  apply actual_B13_single_pin_disk_square
    (hGd.comp (hJd.comp hDd hDm) (hJm.comp hDm))
    (hGm.comp (hJm.comp hDm))
    (hJ'd.comp hG₀d hG₀m) (hJ'm.comp hG₀m)
    (hFd.differentiableOn.comp hΨkd (mapsTo_univ _ _))
    hΦ₀d hΦ₀reg
  · intro z hz
    change F (Ψk (G (J (Dₛ z))))=Φ₀ z
    rw[hG _ (hJm (hDm hz)),hJ _ (hDm hz),hD _ hz]
  · intro z hz
    change F (Ψk (J' (G₀ z)))=Φ₀ z
    rw[hJ' _ (hG₀m hz),hG₀ _ hz]
  · exact hs
  · exact hPin

/-- Retain the actual Gamma_0 to obtain the child low limit of
the SAME whole cross G_0 selected through the marked middle pin.
No second cross map is chosen. -/
theorem actual_B13_Gzero_low_from_retained_gamma
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {G₀ B:ℂ→ℂ}{γ:ℝ→ℂ}{zret:ℝ→ℂ}
    (hΓ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S h)
    (hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻)
    (hΓ0:∀ᶠ t in 𝓝[>] (0:ℝ),γ t=L.T (zret t))
    (hG₀:EqOn (G₀ ∘ L.T') B (S h))
    (hLow:Tendsto (fun t=>B (γ t)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>G₀ (zret t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply hLow.congr'
  filter_upwards[hΓ,hret,hΓ0] with t ht hzt he
  have h:=hG₀ ht
  change G₀ (L.T' (γ t))=B (γ t) at h
  rw[he,L.left _ hzt] at h
  exact (congrArg B he).trans h.symm

/-- Positive Green potential of the physical value excludes the
actual filled cap in the same child normalization. Thus the
chosen positive-height common pin satisfies the arbitrary-pin
outer-ring hypothesis, not merely membership of the whole disk. -/
theorem actual_B13_positive_physical_pin_in_outer_ring
    {d:ℕ}(hd:2≤d){c:ℂ}{Y K:Set ℂ}
    (A:FilledEnd Y K){a:ℂ}(D:DiskCoordinates A.D a)
    (hK:K⊆filledJuliaSet d c){v:ℂ}(hv:v∈𝔻)
    (hPos:0<greenPotential d c (A.Q (D.φ v))):
    v∈𝔻\D.ψ '' A.C:=by
  refine ⟨hv,?_⟩
  rintro ⟨w,hw,he⟩
  rw[←he,D.left _ (A.CD hw)] at hPos
  rw[greenPotential_zero_of_mem_filled hd (hK (A.Qcap.mapsTo hw))] at hPos
  exact (lt_irrefl (0:ℝ)) hPos

end GeneralMultibrot.ActualNormalizedFilledEnd
