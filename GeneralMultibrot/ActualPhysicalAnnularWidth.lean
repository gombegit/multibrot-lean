/-
All smooth physical crossing paths in a genuine Jordan ring:
exact modulus = reciprocal canonical annular height, with actual
smooth covering lift, and both end limits characterized by the
physical compact boundary neighborhoods, not ideal endpoint data.
-/
module
public import GeneralMultibrot.ActualAnnularHeightCoordinate
public import GeneralMultibrot.ActualAnnularCrossWidthExact

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedLocalBranches (strip_open)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularHeightCoordinate
open GeneralMultibrot.ActualAnnularCrossWidth GeneralMultibrot.ActualAnnularCrossWidthExact
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualPhysicalAnnularWidth
set_option maxHeartbeats 8000000

/-- Actual specified vertical chart (the exact coordinate rotation,
not merely an existentially chosen chart). -/
theorem canonical_vertical_chart {U K:Set ℂ} (C:RingCoordinates U K) (hU:IsOpen U) (hK:IsCompact K):
    AnnularStripCover C.h (U\K) (fun z=>C.P (Complex.I*z))∧
      (∀z∈verticalStrip C.h,∀w∈verticalStrip C.h,C.P (Complex.I*z)=C.P (Complex.I*w)→∃n:ℤ,w=z+(n:ℂ)*Complex.I):=by
  let h:=C.h
  let P:=C.P
  let R:ℂ→ℂ:=fun z=>P (Complex.I*z)
  have hY:IsOpen (U\K):=hU.sdiff hK.isClosed
  let B:=C.chart.af
  have D:DCov (S h) P (U\K):=⟨B.diff,B.maps,B.deriv_ne,
    fun f fd fm a ha b hb he=>B.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  have Dr:DCov (verticalStrip h) (fun z=>Complex.I*z) (S h):=DCov.of_inv
    (strip_open h) (by fun_prop) (by fun_prop) rotate_to_horizontal rotate_to_vertical
    (fun z _=>by linear_combination (-z)*I_sq) (fun z _=>by linear_combination (-z)*I_sq)
  have C':DCov (verticalStrip h) R (U\K):=D.comp (isOpen_S h) (strip_open h) Dr
  have Cp:∀z∈verticalStrip h,R (z+Complex.I)=R z:=fun z hz=>by
    change P (Complex.I*(z+Complex.I))=P (Complex.I*z)
    rw [show Complex.I*(z+Complex.I)=Complex.I*z+(-1:ℤ) by push_cast;linear_combination I_sq]
    exact B.per (rotate_to_horizontal hz) (-1)
  refine ⟨⟨B.h_pos,C'.maps,C'.isCov (strip_open h) hY,C'.diff,C'.der,Cp⟩,?_⟩
  intro z hz w hw he
  obtain ⟨n,hn⟩:=C.fibers _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
  refine ⟨-n,?_⟩
  push_cast
  linear_combination (-Complex.I)*hn+(w-z)*I_sq

/-- A genuine continuous lift of a smooth physical curve through
a noncritical holomorphic cover is smooth, by its actual local
inverse at each point. -/
theorem actual_AF_smooth_access_lift {Y:Set ℂ} (hY:IsOpen Y)
    {P:ℂ→ℂ} {h:ℝ} {N:Filter ℂ} (A:AF Y N P h)
    {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g Ipar) (gm:MapsTo g Ipar Y):
    ∃f:ℝ→ℂ,DifferentiableOn ℝ f Ipar∧MapsTo f Ipar (S h)∧
      ∀t∈Ipar,P (f t)=g t:=by
  obtain ⟨f,fc,fm,hf⟩:=actual_AF_open_access_lift hY A gd.continuousOn gm
  refine ⟨f,?_,fm,hf⟩
  intro t ht
  have hd:HasStrictDerivAt P (deriv P (f t)) (f t):=
    (A.diff.analyticAt ((isOpen_S h).mem_nhds (fm ht))).hasStrictDerivAt
  have hn:=A.deriv_ne _ (fm ht)
  have hLoc:=hd.to_localInverse hn
  rw [hf t ht] at hLoc
  have hComp:=(hLoc.hasDerivAt.differentiableAt.restrictScalars ℝ).comp t (gd.differentiableAt (isOpen_Ioo.mem_nhds ht))
  refine (hComp.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hInv:=(hd.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  filter_upwards [(fc.continuousAt (isOpen_Ioo.mem_nhds ht)).eventually hInv,isOpen_Ioo.mem_nhds ht] with x hx hxI
  rw [hf x hxI] at hx
  exact hx.symm

/-- True lower endpoint filter is characterized by its actual
continuous harmonic coordinate, with no assumption of landing. -/
theorem physical_inner_height_limit_iff {U K:Set ℂ} (hU:IsOpen U)
    (hUc:IsCompact (closure U)) (hKU:K⊆U) {u:ℂ→ℝ} (uc:Continuous u)
    (uK:∀z∈K,u z=0) (uOut:∀z∉U,u z=1) (uY:∀z∈U\K,0<u z∧u z<1)
    {g:ℝ→ℂ} {F:Filter ℝ} (hg:∀ᶠ t in F,g t∈U\K):
    Tendsto (u∘g) F (𝓝 0)↔Tendsto g F (𝓝ˢ K):=by
  constructor
  · intro hu O hO
    change ∀ᶠ t:ℝ in F,g t∈O
    obtain ⟨O',hOo,hKO,hOS⟩:=mem_nhdsSet_iff_exists.mp hO
    let D:=closure U\O'
    have hD:IsCompact D:=hUc.diff hOo
    by_cases hDn:D.Nonempty
    · obtain ⟨z,hz,hMin⟩:=hD.exists_isMinOn hDn uc.continuousOn
      have hmin:0<u z:=by
        by_cases hzU:z∈U
        · exact (uY z ⟨hzU,fun hzK=>hz.2 (hKO hzK)⟩).1
        · rw [uOut z hzU];norm_num
      filter_upwards [hg,hu.eventually_lt_const hmin] with t ht hut
      apply hOS
      by_contra hNot
      exact (not_lt_of_ge (hMin (show g t∈D from ⟨subset_closure ht.1,hNot⟩))) hut
    · filter_upwards [hg] with t ht
      apply hOS
      by_contra hNot
      exact hDn ⟨g t,subset_closure ht.1,hNot⟩
  · intro h
    exact (uc.tendsto_nhdsSet_nhds uK).comp h

/-- The upper physical end is likewise exactly the limit height
one of the specified annular coordinate. -/
theorem physical_outer_height_limit_iff {U K:Set ℂ} (hU:IsOpen U)
    (hUc:IsCompact (closure U)) (hKU:K⊆U) {u:ℂ→ℝ} (uc:Continuous u)
    (uK:∀z∈K,u z=0) (uOut:∀z∉U,u z=1) (uY:∀z∈U\K,0<u z∧u z<1)
    {g:ℝ→ℂ} {F:Filter ℝ} (hg:∀ᶠ t in F,g t∈U\K):
    Tendsto (u∘g) F (𝓝 1)↔Tendsto g F (𝓝ˢ (frontier U)):=by
  constructor
  · intro hu O hO
    change ∀ᶠ t:ℝ in F,g t∈O
    obtain ⟨O',hOo,hFO,hOS⟩:=mem_nhdsSet_iff_exists.mp hO
    let D:=closure U\O'
    have hD:IsCompact D:=hUc.diff hOo
    have hDU:D⊆U:=by
      intro z hz
      by_contra hzU
      exact hz.2 (hFO (show z∈frontier U from by rw [hU.frontier_eq];exact ⟨hz.1,hzU⟩))
    by_cases hDn:D.Nonempty
    · obtain ⟨z,hz,hMax⟩:=hD.exists_isMaxOn hDn uc.continuousOn
      have hmax:u z<1:=by
        by_cases hzK:z∈K
        · rw [uK z hzK];norm_num
        · exact (uY z ⟨hDU hz,hzK⟩).2
      filter_upwards [hg,hu.eventually_const_lt hmax] with t ht hut
      apply hOS
      by_contra hNot
      exact (not_lt_of_ge (hMax (show g t∈D from ⟨subset_closure ht.1,hNot⟩))) hut
    · filter_upwards [hg] with t ht
      apply hOS
      by_contra hNot
      exact hDn ⟨g t,subset_closure ht.1,hNot⟩
  · intro h
    have he:EqOn u (fun _=>1) (frontier U):=fun z hz=>uOut z (show z∈closure U\U from hU.frontier_eq ▸ hz).2
    exact (uc.tendsto_nhdsSet_nhds he).comp h

/-- The physical crossing family, allowing paths approaching a compact
boundary set rather than a specified single accessible endpoint. -/
def physicalCross (U K:Set ℂ):Set (Curve Ipar ℂ):=
  {γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
    MapsTo g Ipar (U\K)∧γ=smoothCurve g gd.continuousOn∧
      Tendsto g (𝓝[>] 0) (𝓝ˢ K)∧Tendsto g (𝓝[<] 1) (𝓝ˢ (frontier U))}

theorem actual_physical_annular_width {U K:Set ℂ} (hU:IsOpen U)
    (hUc:IsCompact (closure U)) (hK:IsCompact K) (hKU:K⊆U)
    (C:RingCoordinates U K):
    width volume (physicalCross U K)=(ENNReal.ofReal C.h)⁻¹:=by
  obtain ⟨A,hFib⟩:=canonical_vertical_chart C hU hK
  obtain ⟨u,uc,uK,uOut,uY,uP,_⟩:=actual_canonical_ring_height_function hU hK hKU C
  let P:=fun z:ℂ=>C.P (Complex.I*z)
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  have hY:IsOpen (U\K):=hU.sdiff hK.isClosed
  have hUph(z:ℂ)(hz:z∈verticalStrip h):u (P z)=z.re/h:=by
    change u (C.P (Complex.I*z))=z.re/h
    rw [uP _ (rotate_to_horizontal hz)]
    simp [mul_im,h]
  have hI0:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar:=Ioo_mem_nhdsGT one_pos
  have hI1:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar:=Ioo_mem_nhdsLT one_pos
  have hEq:physicalCross U K={γ|LiftedCross A γ}:=by
    ext γ;constructor
    · rintro ⟨g,gd,gm,rfl,hg0,hg1⟩
      obtain ⟨ζ,ζd,ζm,ζP⟩:=actual_AF_smooth_access_lift hY C.chart.af gd gm
      let f:ℝ→ℂ:=fun t=>-Complex.I*ζ t
      have fd:DifferentiableOn ℝ f Ipar:=by dsimp [f];fun_prop
      have fm:MapsTo f Ipar (verticalStrip h):=fun t ht=>rotate_to_vertical (ζm ht)
      have hComp:EqOn (P∘f) g Ipar:=fun t ht=>by
        change C.P (Complex.I*(-Complex.I*ζ t))=g t
        rw [show Complex.I*(-Complex.I*ζ t)=ζ t by linear_combination (-(ζ t))*I_sq]
        exact ζP t ht
      have hgU0:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈U\K:=hI0.mono gm
      have hgU1:∀ᶠ t in 𝓝[<] (1:ℝ),g t∈U\K:=hI1.mono gm
      have hu0:=(physical_inner_height_limit_iff hU hUc hKU uc uK uOut uY hgU0).2 hg0
      have hu1:=(physical_outer_height_limit_iff hU hUc hKU uc uK uOut uY hgU1).2 hg1
      have he(t:ℝ)(ht:t∈Ipar):(f t).re=(u∘g) t*h:=by
        have q:=hUph _ (fm ht)
        change (f t).re=u (g t)*h
        rw [←hComp ht]
        change (f t).re=u (P (f t))*h
        rw [q,div_mul_cancel₀ _ hh.ne']
      have h0:Tendsto (fun t=>(f t).re) (𝓝[>] 0) (𝓝 0):=by
        have H: Tendsto (fun t=>(u∘g) t*h) (𝓝[>] 0) (𝓝 (0*h)):=hu0.mul_const h
        simpa only [zero_mul] using H.congr' (hI0.mono fun t ht=>(he t ht).symm)
      have h1:Tendsto (fun t=>(f t).re) (𝓝[<] 1) (𝓝 h):=by
        have H:Tendsto (fun t=>(u∘g) t*h) (𝓝[<] 1) (𝓝 (1*h)):=hu1.mul_const h
        simpa only [one_mul] using H.congr' (hI1.mono fun t ht=>(he t ht).symm)
      refine ⟨f,fd,fm,?_ ,h0,h1⟩
      exact (GeneralMultibrot.CanonicalIdeal.smoothCurve_eqOn hComp).symm
    · rintro ⟨f,fd,fm,rfl,h0,h1⟩
      let g:=P∘f
      have gd:DifferentiableOn ℝ g Ipar:=(A.holo.restrictScalars ℝ).comp fd fm
      have gm:MapsTo g Ipar (U\K):=A.maps.comp fm
      have he(t:ℝ)(ht:t∈Ipar):(u∘g) t=(f t).re/h:=hUph _ (fm ht)
      have hu0:Tendsto (u∘g) (𝓝[>] 0) (𝓝 0):=by
        have H:Tendsto (fun t=>(f t).re/h) (𝓝[>] 0) (𝓝 (0/h)):=h0.div_const h
        simpa only [zero_div] using H.congr' (hI0.mono fun t ht=>(he t ht).symm)
      have hu1:Tendsto (u∘g) (𝓝[<] 1) (𝓝 1):=by
        have H:Tendsto (fun t=>(f t).re/h) (𝓝[<] 1) (𝓝 (h/h)):=h1.div_const h
        simpa only [div_self hh.ne'] using H.congr' (hI1.mono fun t ht=>(he t ht).symm)
      exact ⟨g,gd,gm,rfl,
        (physical_inner_height_limit_iff hU hUc hKU uc uK uOut uY (hI0.mono gm)).1 hu0,
        (physical_outer_height_limit_iff hU hUc hKU uc uK uOut uY (hI1.mono gm)).1 hu1⟩
  rw [hEq,actual_annular_cross_width_exact A hFib]

/-- Exact classical physical ring extremal width, for all genuine
smooth crossing paths approaching the true inner and outer
physical boundary sets. -/
theorem actual_jordan_physical_annular_width {U V:Set ℂ}
    (hU:TauCeti.IsJordanDomain U) (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U):
    width volume (physicalCross U (closure V))=(ENNReal.ofReal (jordanRingHeight hU hV hNest))⁻¹:=
  actual_physical_annular_width hU.isOpen hU.isCompact_closure hV.isCompact_closure hNest
    (Classical.choice (actual_jordan_ring_coordinates_exists hU hV hNest))

end GeneralMultibrot.ActualPhysicalAnnularWidth
