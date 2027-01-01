/- Literal raw old and new curve projections into the SAME
sewn cap: exact canonical marked lower x and η are used in
the raw spiral contradiction, not reselected ordinary labels. -/
module
public import GeneralMultibrot.ActualDLH4RawZeroCommonSquare
public import GeneralMultibrot.ActualDLH4OrdinaryBand
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLExactMiddleCore (centralDomain_sub central_shift_maps)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_raw_zero_selected_short_contact {ι κ:Type*}
    {Y Y' U K T V B W L:Set ℂ}{N:ι→Filter ℂ}{M':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' M' Q k)(a:Arc P h)(b:Arc Q k)
    (M:MarkedFlower HT b)
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {ρ π₀ π₁:ℂ→ℂ}(Es:EndTransport A.P Ao.P ρ A.h Ao.h)
    (Et:EndTransport D.P Do.P ρ D.h Do.h)
    (Eg:EndTransport (Q b.e) Ao.P π₀ (k b.e) Ao.h)
    (Ep:EndTransport (P a.e) Do.P π₁ (h a.e) Do.h)
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S D.h,Es.T (J z)=ℒ (Et.T z))
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hKT:K⊆T)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {s t:ℝ}(hS:s∈Ioo 0 (M.R.W-2))(ht:0<t)(ht1:t≤1)
    {u x η:ℝ}(hu:M.lower u=s+1)(hx:Es.k x=Eg.k u)(hη:Et.k η=Ep.k (β.path 0).re)
    (hMid:∀r∈Ipar,Eg.T (Jg ((actualProperPath β).extend r))=Eg.T (M.R.Φ (linePt s (r*t)+1)))
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hΓ:∀v∈Ioo (0:I) 1,Γ v∈U\T)
    {r₀:ℝ}(hr₀:r₀∈Ipar)
    (hOldPhys:∀v∈Ipar,ρ (Γ.extend v)=π₀ (Q b.e (M.R.Φ (linePt s (r₀*v*t)+1))))
    (hNewPhys:∀v∈Ipar,ρ (Γ.extend v)=π₁ (P a.e ((actualProperPath β).extend (r₀*v)))) :
    ∃g ξ:ℝ→ℂ,ContinuousOn g (Icc 0 1)∧g 0=(x:ℂ)∧
      (∀v∈Ipar,ξ v∈S D.h∧g v=J (ξ v))∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)):=by
  let χ:ℝ→ℂ:=fun v=>Eg.T (M.R.Φ (linePt s v+1))
  have hRect:∀v∈Ipar,linePt s v+1∈Bx M.R.W:=fun v hv=>
    centralDomain_sub _ (central_shift_maps _ (bx_pt hS hv))
  have hφm:MapsTo (fun v:ℝ=>M.R.Φ (linePt s v+1)) Ipar (S (k b.e)):=fun v hv=>M.R.q.m (hRect _ hv)
  have χc:ContinuousOn χ Ipar:=Eg.d.continuousOn.comp
    (M.R.q.d.continuousOn.comp (by unfold linePt; fun_prop) hRect) hφm
  have χm:MapsTo χ Ipar (S Ao.h):=Eg.m.comp hφm
  obtain ⟨u',hu',hLo⟩:=actual_marked_lower_at_rect_position M
    (show s+1∈Ioo 0 M.R.W from ⟨by linarith [hS.1],by linarith [hS.2]⟩)
  have hEq:u'=u:=M.lowerMono.injective (hu'.trans hu.symm)
  subst u'
  have hΦ:Tendsto (fun v:ℝ=>M.R.Φ (linePt s v+1)) (𝓝[>] (0:ℝ))
      (𝓝[S (k b.e)] (u:ℂ)):=by
    apply hLo.congr
    intro v
    congr 1
    simp [linePt] <;> ring
  have hχ:Tendsto χ (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)):=by
    rw [hx]
    exact (Eg.low _).comp hΦ
  let r:ℝ→ℝ:=fun v=>r₀*v
  have rm:MapsTo r Ipar Ipar:=fun v hv=>⟨mul_pos hr₀.1 hv.1,
    (mul_le_of_le_one_right hr₀.1.le hv.2.le).trans_lt hr₀.2⟩
  have hOld:∀v∈Ipar,ρ (Γ.extend v)=Ao.P (χ (r v*t)):=by
    intro v hv
    change _=Ao.P (Eg.T (M.R.Φ (linePt s (r₀*v*t)+1)))
    rw [Eg.c _ (hφm ⟨mul_pos (rm hv).1 ht,(mul_le_of_le_one_right (rm hv).1.le ht1).trans_lt (rm hv).2⟩)]
    exact hOldPhys _ hv
  obtain ⟨η',g,ξ,hη',gc,h0,hPair,hL⟩:=actual_H4_raw_zero_projected_contact_from_old_trace (Y':=Y') (M:=M')
    HS a b A D RA RD Ao Do Es Et Eg Ep Jd Jm hSq₀ hSq₁ hU hT hK hKT β ht hχ hMid Γ hp hΓ
    (by fun_prop : ContinuousOn r Ipar) rm (actual_positive_scale_lower_nhds hr₀.1)
    hNewPhys Je χc χm hOld ht1
  have he:η'=η:=Et.km.injective (hη'.trans hη.symm)
  exact ⟨g,ξ,gc,h0,hPair,he ▸ hL⟩

end GeneralMultibrot.ActualDLRealAttachment
