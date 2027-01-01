/- Actual hyperbolic metric covariance under a genuine holomorphic
cover and the finite-multiplicity weighted Euclidean Jacobian law.
These are the physical inputs for Drach Lemma 5. -/
module
public import GeneralMultibrot.ActualJordanPunctureAreaGain
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.SmoothPhysicalOverflow
public import GeneralMultibrot.PhysicalHolomorphicWidth

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPuncturedArea (lam_comp_le)
open GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
namespace GeneralMultibrot.ActualHyperbolicCoverArea
set_option maxHeartbeats 4000000

/-- Infinitesimal equality of true hyperbolic densities on any actual
cover, by lifting all disk test maps, not by assuming hyperbolicity of
a target chart. -/
theorem actual_lam_cover {F:ℂ→ℂ}{X Y:Set ℂ}(hY:IsOpen Y)(C:Cov F X Y)
    (hMap:MapsTo F X Y){z:ℂ}(hz:z∈X):
    lam Y (F z)*‖deriv F z‖=lam X z:=by
  have h1:=lam_comp_le C.isOpen C.diff hMap hz
  have hPos:0<‖deriv F z‖:=norm_pos_iff.2 (C.deriv_ne hz (hMap hz))
  refine le_antisymm h1 ?_
  rw [←div_le_iff₀ hPos]
  refine le_csInf (lam_nonempty hY (hMap hz)) ?_
  rintro _ ⟨g,hg,hgm,hg0,hg',rfl⟩
  obtain ⟨G,hG,hGM,hFG,hG0⟩:=C.lift isOpen_ball (convex_ball _ _) hg hgm
    (mem_ball_self one_pos) hz hg0.symm
  have hDer:deriv g 0=deriv F z*deriv G 0:=by
    have h1:HasDerivAt F (deriv F z) (G 0):=by
      rw [hG0]
      exact (C.diff.differentiableAt (C.isOpen.mem_nhds hz)).hasDerivAt
    have h2:=h1.comp 0 (hG.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have heq:(F∘G)=ᶠ[𝓝 0] g:=by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw using hFG w hw
    exact (h2.congr_of_eventuallyEq heq.symm).deriv
  have hGN:deriv G 0≠0:=fun h=>hg' (by rw [hDer,h,mul_zero])
  have hLe:lam X z≤2/‖deriv G 0‖:=
    csInf_le (lam_bdd _ _) ⟨G,hG,hGM,hG0,hGN,rfl⟩
  refine (div_le_div_of_nonneg_right hLe hPos.le).trans_eq ?_
  rw [hDer,norm_mul]
  field_simp [norm_ne_zero_iff.2 hGN,ne_of_gt hPos]
  <;> ring

/-- The true regular upshot of properness after deleting actual
critical values from an actual iterate restriction. -/
theorem actual_proper_iterate_regular_cover {d n:ℕ}(hd:2≤d)(c:ℂ)
    {U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    (hP:∀K:Set ℂ,IsCompact K→K⊆V→IsCompact (U∩((criticalIter d c)^[n])⁻¹'K))
    (Q:Finset ℂ)(hQ:∀z∈U,deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q):
    let F:=(criticalIter d c)^[n]
    let Y:=V\(Q:Set ℂ)
    let X:=U∩F⁻¹' Y
    Cov F X Y:=by
  let F:=(criticalIter d c)^[n]
  let Y:=V\(Q:Set ℂ)
  let X:=U∩F⁻¹' Y
  have hCont:= (LittleCycleDynamics.iterate_holo d c n).continuous
  have hYo:IsOpen Y:=hV.sdiff Q.finite_toSet.isClosed
  have hXo:IsOpen X:=hU.inter (hYo.preimage hCont)
  have hMap:MapsTo F X Y:=fun z hz=>hz.2
  let f:X→Y:=hMap.restrict
  have hDer:∀z∈X,deriv F z≠0:=fun z hz h=>hz.2.2 (hQ z hz.1 h)
  have hLoc:IsLocalHomeomorph f:=local_homeo_of_nonzero_deriv hXo hYo (LittleCycleDynamics.iterate_holo d c n).differentiableOn hMap hDer
  have hProper:IsProperMap f:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨Continuous.subtype_mk (hCont.comp continuous_subtype_val) _,?_⟩
    intro K hK
    let K':Set ℂ:=((↑):Y→ℂ) '' K
    have hK':IsCompact K':=hK.image continuous_subtype_val
    have hKV:K'⊆V:=by rintro _ ⟨x,hx,rfl⟩;exact x.2.1
    have hp:=hP K' hK' hKV
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):X→ℂ) '' (f ⁻¹' K)=U∩F ⁻¹' K':=by
      ext z;constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.2.1,f x,hx,rfl⟩
      · rintro ⟨hz,y,hy,hF⟩
        have hz':z∈X:=⟨hz,by change F z∈Y;rw [←hF];exact y.2⟩
        refine ⟨⟨z,hz'⟩,?_,rfl⟩
        change f ⟨z,hz'⟩∈K
        rw [show f ⟨z,hz'⟩=y from Subtype.ext hF.symm]
        exact hy
    rwa [he]
  have hFinite:∀y∈(univ:Set Y),(f ⁻¹' {y}).Finite:=by
    intro y hy
    have hcomp:=hProper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hcomp.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun e he=>?_))
    obtain ⟨phi,hphi,h⟩:=hLoc e
    exact ⟨phi,hphi,h.symm⟩
  have hCover:IsCoveringMap f:=by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hFinite
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hLoc).mono (subset_univ _))
  refine ⟨hXo,(LittleCycleDynamics.iterate_holo d c n).differentiableOn,
    IsCoveringMapOn.of_isCoveringMap_subtype hYo (fun z=>hMap z.2) hCover⟩

/-- Pointwise genuine hyperbolic density inequality on the actual
regular restriction. -/
theorem actual_iterate_hyperbolic_upper {d n:ℕ}(hd:2≤d)(c:ℂ)
    {U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    (hP:∀K:Set ℂ,IsCompact K→K⊆V→IsCompact (U∩((criticalIter d c)^[n])⁻¹'K))
    (Q:Finset ℂ)(hQ:∀z∈U,deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q)
    {z:ℂ}(hz:z∈U)(hSafe:(criticalIter d c)^[n] z∈V\(Q:Set ℂ)):
    lam U z≤‖deriv ((criticalIter d c)^[n]) z‖*
      lam (V\(Q:Set ℂ)) ((criticalIter d c)^[n] z):=by
  let F:=(criticalIter d c)^[n]
  let Y:=V\(Q:Set ℂ)
  let X:=U∩F⁻¹' Y
  let C:=actual_proper_iterate_regular_cover hd c hU hV hP Q hQ
  have hzX:z∈X:=⟨hz,hSafe⟩
  have h1:=lam_anti C.isOpen (inter_subset_left : X⊆U) hzX
  have h2:=actual_lam_cover (hV.sdiff Q.finite_toSet.isClosed) C
    (fun x (hx:x∈X)=>hx.2) hzX
  rw [←h2,mul_comm] at h1
  exact h1

/-- Weighted area pushforward for the actual physical holomorphic
immersion, derived from the previously verified sheet-count Jacobian
measure. E is an actual open subset of the noncritical source. -/
theorem actual_weighted_jacobian_upper {E:Set ℂ}(hE:IsOpen E)
    {F:ℂ→ℂ}(hFd:DifferentiableOn ℂ F E)(hCont:Continuous F)
    (hDer:∀z∈E,deriv F z≠0)(L:ℕ)
    (hL:∀w:ℂ,Nonempty ({z:ℂ//z∈E∧F z=w}↪Fin L))
    {g:ℂ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻z in E,ENNReal.ofReal (‖deriv F z‖^2)*g (F z))≤(L:ℝ≥0∞)*(∫⁻w,g w):=by
  let p:E→ℂ:=fun z=>F z
  letI:PolishSpace E:=hE.polishSpace
  have hp:Continuous p:=hCont.comp continuous_subtype_val
  have hl:locallyInjective p:=RectangularTrimming.actual_holomorphic_local_inj hE hFd hDer
  have hFib(w:ℂ):(p⁻¹' {w}).encard≤L:=by
    obtain ⟨j⟩:=hL w
    let i:(p⁻¹' {w})↪Fin L:=
      ⟨fun z=>j ⟨z.val.val,z.val.2,z.2⟩,fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun a:{z:ℂ//z∈E∧F z=w}=>a.val) (j.injective h)))⟩
    change ENat.card (p⁻¹' {w})≤_
    exact (ENat.card_le_card_of_injective i.injective).trans_eq (by simp)
  have hMeasure:=map_localArea_le hp hl volume L hFib
  have hJ:=sheet_area_eq_jacobian hE hFd hp hl
  let ρ:E→ℝ≥0∞:=fun z=>g (p z)
  have hρ:Measurable ρ:=hg.comp hp.measurable
  have hjMeas:Measurable (fun z:E=>jacobianDensity F z):=(jacobianDensity_measurable F).comp measurable_subtype_coe
  have hEq:(∫⁻z in E,ENNReal.ofReal (‖deriv F z‖^2)*g (F z))=
      ∫⁻z:E,ρ z∂localArea hp hl volume:=by
    rw [hJ,lintegral_withDensity_eq_lintegral_mul _ hjMeas hρ]
    change _=∫⁻z:E,jacobianDensity F z*g (F z) ∂volume.comap Subtype.val
    rw [lintegral_subtype_comap hE.measurableSet (fun z:ℂ=>jacobianDensity F z*g (F z))]
    apply setLIntegral_congr_fun hE.measurableSet
    intro z hz
    change ENNReal.ofReal (‖deriv F z‖^2)*g (F z)=‖deriv F z‖ₑ^2*g (F z)
    rw [←ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hEq,←lintegral_map hg hp.measurable]
  refine (lintegral_mono' hMeasure le_rfl).trans_eq ?_
  rw [lintegral_smul_measure]
  rfl

end GeneralMultibrot.ActualHyperbolicCoverArea
