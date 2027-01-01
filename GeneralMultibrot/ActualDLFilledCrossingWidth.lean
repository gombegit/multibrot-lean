/-
Actual Step3 different-island crossing estimate directly in the
source peripheral filled annulus. The true source lift starts at
its own compact cap; its terminal physical endpoint belongs to
a different excluded island, hence cannot have any compact
cluster point in the filled source disk. This avoids proving
nontriviality of a projected same-target-hole loop.
-/
module
public import GeneralMultibrot.ActualFilledReturnExactHeight
public import GeneralMultibrot.CanonicalActualGapOrdinaryLift
public import GeneralMultibrot.CanonicalActualGapPhase
public import GeneralMultibrot.ActualDLPhysicalEscapeTail
public import GeneralMultibrot.ActualDLSmoothPullback
public import GeneralMultibrot.ActualDLCoreLiftWidth

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory Bornology unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.AnnularCollarCover (annularExp roundAnnulus annularExp_maps annularExp_deriv)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.ActualAnnularHeightCoordinate
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLSmoothPullback
open GeneralMultibrot.ActualDLCoreLiftWidth (actual_smooth_lift_width_lower)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Smoothness of the chosen actual continuous lift, rather than
a separately selected analytic lift. -/
theorem actual_chosen_AF_lift_smooth {Y:Set ℂ}{P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (A:AF Y N P h){g ζ:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    (ζc:ContinuousOn ζ Ipar)(ζm:MapsTo ζ Ipar (S h))(ζP:∀t∈Ipar,P (ζ t)=g t):
    DifferentiableOn ℝ ζ Ipar:=by
  intro t ht
  have hd:HasStrictDerivAt P (deriv P (ζ t)) (ζ t):=
    (A.diff.analyticAt ((isOpen_S h).mem_nhds (ζm ht))).hasStrictDerivAt
  have hn:=A.deriv_ne _ (ζm ht)
  have hLoc:=hd.to_localInverse hn
  rw [ζP t ht] at hLoc
  have hComp:=(hLoc.hasDerivAt.differentiableAt.restrictScalars ℝ).comp t (gd.differentiableAt (isOpen_Ioo.mem_nhds ht))
  refine (hComp.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hInv:=(hd.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  filter_upwards [(ζc.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.eventually hInv,isOpen_Ioo.mem_nhds ht] with x hx hxI
  rw [ζP x hxI] at hx
  exact hx.symm

/-- Actual peripheral filled chart lift of a path between
different excluded physical islands. -/
theorem actual_filled_crossing_escape_lift {Y K:Set ℂ}(A:FilledEnd Y K)
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hqK:q∉K)(hqY:q∉Y)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈Y):
    ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (A.D\A.C)),
      (∀t∈Ipar,A.Q (g t)=Γ.extend t)∧
      Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ A.C)∧
      ∀D:Set ℂ,IsCompact D→D⊆A.D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉D:=by
  obtain ⟨R⟩:=actual_ordinary_reflected_log A.ext hYK A.U
  obtain ⟨a,ha,hPhase⟩:=actual_completed_gap_start_phase A.ext hK Γ hp (fun t ht=>hYK (hΓ t ht))
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere ha
  have Γm:MapsTo Γ.extend Ipar Y:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht
  obtain ⟨ζ,ζc,ζm,ζP,ζ0⟩:=actual_fine_gap_lift_from_ordinary_mark A.ext hY hYK A.U.af R x
    Γd.continuousOn Γm (hx.symm ▸ hPhase)
  have ζd:=actual_chosen_AF_lift_smooth A.U.af Γd ζc ζm ζP
  let v:ℝ→ℂ:=fun t=>-Complex.I*ζ t
  have vd:DifferentiableOn ℝ v Ipar:=ζd.const_mul _
  have vm:MapsTo v Ipar (verticalStrip A.h):=fun t ht=>rotate_to_vertical (ζm ht)
  let g:=A.J∘annularExp∘v
  have hEd:DifferentiableOn ℝ (annularExp∘v) Ipar:=((show DifferentiableOn ℂ annularExp univ from
    fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt).restrictScalars ℝ).comp vd (mapsTo_univ _ _)
  have hEm:MapsTo (annularExp∘v) Ipar (roundAnnulus A.h):=fun t ht=>annularExp_maps (vm ht)
  have gd:DifferentiableOn ℝ g Ipar:=(A.Jdiff.restrictScalars ℝ).comp hEd hEm
  have gm:MapsTo g Ipar (A.D\A.C):=A.Jbij.mapsTo.comp hEm
  have hEq:∀t∈Ipar,A.Q (g t)=Γ.extend t:=by
    intro t ht
    change A.Q (A.J (annularExp (v t)))=Γ.extend t
    rw [A.Jproj _ (vm ht),show Complex.I*v t=ζ t by dsimp [v];linear_combination (-ζ t)*I_sq,ζP t ht]
  have hStart:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ A.C):=by
    intro O hO
    obtain ⟨ε,hε,hL⟩:=A.low O hO
    have hζ:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=ζ0.mono_right nhdsWithin_le_nhds
    have hIm:∀ᶠ t:ℝ in 𝓝[>] 0,(ζ t).im<ε:=
      (continuous_im.continuousAt.tendsto.comp hζ).eventually (Iio_mem_nhds (by simpa using hε))
    change ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),g t∈O
    filter_upwards [hIm,Ioo_mem_nhdsGT one_pos] with t ht htI
    apply hL _ (vm htI)
    simpa [v,mul_re] using ht
  refine ⟨g,gd,gm,hEq,hStart,?_⟩
  intro D hDc hDD
  by_contra! hNot
  obtain ⟨z,hz,hCl⟩:=hDc.exists_mapClusterPt_of_frequently (l:=𝓝[<] (1:ℝ)) (f:=g) hNot
  have hzD:=hDD hz
  have hProj:=MapClusterPt.continuousAt_comp
    (A.Qdiff.continuousOn.continuousAt (A.Dopen.mem_nhds hzD)) hCl
  have hLim:Tendsto (A.Q∘g) (𝓝[<] (1:ℝ)) (𝓝 q):=by
    have hΓlim:Tendsto Γ.extend (𝓝[<] (1:ℝ)) (𝓝 q):=by
      simpa using (Γ.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    exact hΓlim.congr' ((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono
      fun t ht=>(hEq t ht).symm)
  have hQz:A.Q z=q:=eq_of_nhds_neBot (hProj.clusterPt.mono hLim)
  by_cases h:z∈A.C
  · exact hqK (hQz ▸ A.Qcap.mapsTo h)
  · exact hqY (hQz ▸ A.exterior ⟨hzD,h⟩)

/-- Exact source peripheral width bound for every actual smooth
different-island crossing family. -/
theorem actual_filled_different_island_crossing_width {Y K:Set ℂ}(A:FilledEnd Y K)
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (Γs:Set (Curve Ipar ℂ))
    (hΓs:∀γ∈Γs,∃(p q:ℂ)(Γ:Path p q)(Γd:DifferentiableOn ℝ Γ.extend Ipar),
      p∈K∧q∉K∧q∉Y∧(∀t∈Ioo (0:I) 1,Γ t∈Y)∧γ=smoothCurve Γ.extend Γd.continuousOn):
    width volume Γs≤(ENNReal.ofReal A.h)⁻¹:=by
  obtain ⟨C,hC⟩:=actual_filled_cap_ring_coordinates A hKc hKf hKn
  let G:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
    MapsTo g Ipar A.D∧γ=smoothCurve g gd.continuousOn∧
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ A.C)∧
    ∀D:Set ℂ,IsCompact D→D⊆A.D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉D}
  have hLo:width volume Γs≤width volume G:=by
    apply actual_smooth_lift_width_lower A.Dopen A.Qdiff A.Qregular Γs G
    intro γ hγ
    obtain ⟨p,q,Γ,Γd,hp,hqK,hqY,hΓ,rfl⟩:=hΓs γ hγ
    obtain ⟨g,gd,gm,hEq,hStart,hEscape⟩:=actual_filled_crossing_escape_lift A hY hYK hK Γ hp hqK hqY Γd hΓ
    have gm':MapsTo g Ipar A.D:=gm.mono_right sdiff_subset
    exact ⟨g,gd,gm',⟨g,gd,gm',rfl,hStart,hEscape⟩,smoothCurve_eqOn (fun t ht=>(hEq t ht).symm)⟩
  have hUp:=actual_escaping_family_ring_width A.Dopen A.Dbounded.isCompact_closure A.Ccompact A.CD C G (fun _ h=>h)
  rw [hC] at hUp
  exact hLo.trans hUp

end GeneralMultibrot.ActualDLRealAttachment
