/- Actual Drach-style physical hyperbolic area estimate for a
proper finite-degree iterate restriction. The true critical-value
set Q controls the area cost; the smaller physical subdomain fiber
bound controls the Euclidean Jacobian pushforward. -/
module
public import GeneralMultibrot.ActualHyperbolicCoverArea
public import GeneralMultibrot.ActualProperIterateCriticalCountCore
public import GeneralMultibrot.PrimitiveMarkedContacts

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualDynamicalPunctureArea
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualHyperbolicPunctureCurvature
open GeneralMultibrot.ActualJordanPunctureAreaGain
open GeneralMultibrot.ActualProperIterateCriticalCountCore
open GeneralMultibrot.ActualHyperbolicCoverArea
open GeneralMultibrot.PrimitiveMarkedContacts
set_option maxHeartbeats 3500000

theorem bounded_compl_nontrivial {Y:Set ℂ}(hY:Bornology.IsBounded Y):Yᶜ.Nontrivial:=by
  obtain ⟨R,hR,hB⟩:=hY.subset_ball_lt 0 (0:ℂ)
  refine ⟨(R:ℂ),?_, -(R:ℂ),?_,?_⟩
  · intro h
    have he:=mem_ball_zero_iff.1 (hB h)
    rw [Complex.norm_real,Real.norm_of_nonneg hR.le] at he
    exact (lt_irrefl _) he
  · intro h
    have he:=mem_ball_zero_iff.1 (hB h)
    rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hR.le] at he
    exact (lt_irrefl _) he
  · intro he
    have H:=congrArg Complex.re he
    simp at H
    linarith

/-- The true intrinsic density is continuous on any bounded connected
open physical domain. No boundary behavior is asserted. -/
theorem actual_lam_continuousOn {Y:Set ℂ}(hY:IsOpen Y)(hYb:Bornology.IsBounded Y)
    (hYc:IsConnected Y):ContinuousOn (lam Y) Y:=by
  intro z hz
  have hL(w:ℂ)(hw:w∈Y):0<lam Y w∧DifferentiableAt ℝ (fun t=>Real.log (lam Y t)) w:=by
    have H:=generic_lam_facts hY.isClosed_compl (by simpa using hYc)
      (bounded_compl_nontrivial hYb) (z:=w) (by simpa using hw)
    simpa only [compl_compl] using And.intro H.1 H.2.2.1
  have hC:ContinuousAt (fun t=>Real.exp (Real.log (lam Y t))) z:=
    Real.continuous_exp.continuousAt.comp (hL z hz).2.continuousAt
  have he:(fun t=>Real.exp (Real.log (lam Y t)))=ᶠ[𝓝 z] lam Y:=by
    filter_upwards [hY.mem_nhds hz] with t ht
    exact Real.exp_log (hL t ht).1
  exact (hC.congr he).continuousWithinAt

theorem jordan_puncture_connected {V:Set ℂ}(hV:TauCeti.IsJordanDomain V)
    (Q:Finset ℂ):IsConnected (V\(Q:Set ℂ)):=by
  have hn:(V\(Q:Set ℂ)).Nonempty:=by
    by_contra! H
    obtain ⟨z,hz⟩:=hV.nonempty
    obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.1 hV.isOpen z hz
    have hsub:ball z r⊆(Q:Set ℂ):=by
      intro w hw
      by_contra hn
      have hh:w∈V\(Q:Set ℂ):=⟨hB hw,hn⟩
      rw [H] at hh
      exact hh
    have hh:=measure_mono (μ:=(volume:Measure ℂ)) hsub
    rw [Q.finite_toSet.measure_zero _] at hh
    exact not_le_of_gt (measure_ball_pos volume z hr) hh
  exact ⟨hn,TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (E:=ℂ) (by simp [Complex.rank_real_complex]) hV.isOpen hV.isConnected.isPreconnected
    Q.finite_toSet.isClosed Q.finite_toSet.isDiscrete⟩

/-- Exact area gain after restricting to an arbitrary open physical
subregion and deleting the finitely many actual branch values. -/
theorem actual_dynamic_area_with_values {d n D':ℕ}(hd:2≤d)(c:ℂ)
    {U V A E:Set ℂ}(hU:TauCeti.IsJordanDomain U)(hV:TauCeti.IsJordanDomain V)
    (hA:IsOpen A)(hAU:A⊆U)(hE:IsOpen E)(hEV:E⊆V)
    (hProp:∀K:Set ℂ,IsCompact K→K⊆V→IsCompact (U∩((criticalIter d c)^[n])⁻¹'K))
    (hB:∀y∈E,Nonempty ({z:ℂ//z∈A∧(criticalIter d c)^[n] z=y}↪Fin D'))
    (Q:Finset ℂ)(hQV:(Q:Set ℂ)⊆V)
    (hQ:∀z∈U,deriv ((criticalIter d c)^[n]) z=0→(criticalIter d c)^[n] z∈Q):
    (∫⁻z in A∩((criticalIter d c)^[n])⁻¹'E,ENNReal.ofReal (lam U z^2))≤
      (D':ℝ≥0∞)*((∫⁻y in E,ENNReal.ofReal (lam V y^2))+ENNReal.ofReal (2*Real.pi*(Q.card:ℝ))):=by
  classical
  let F:=(criticalIter d c)^[n]
  let Y:=V\(Q:Set ℂ)
  let E₀:=E\(Q:Set ℂ)
  let X:=A∩F⁻¹'E
  let X₀:=A∩F⁻¹'E₀
  have hF:Continuous F:=(LittleCycleDynamics.iterate_holo d c n).continuous
  have hY:IsOpen Y:=hV.isOpen.sdiff Q.finite_toSet.isClosed
  have hE₀:IsOpen E₀:=hE.sdiff Q.finite_toSet.isClosed
  have hE₀Y:E₀⊆Y:=fun y hy=>⟨hEV hy.1,hy.2⟩
  have hX₀:IsOpen X₀:=hA.inter (hE₀.preimage hF)
  have hFQ:(F⁻¹'(Q:Set ℂ)).Finite:=by
    rw [show F⁻¹'(Q:Set ℂ)=⋃ q∈(Q:Set ℂ),F⁻¹'({q}:Set ℂ) by ext z;simp]
    exact Q.finite_toSet.biUnion (fun q hq=>actual_iterate_finite_fiber hd c n q)
  have hAE:X=ᵐ[(volume:Measure ℂ)] X₀:=by
    have hAvoid:∀ᵐ z ∂(volume:Measure ℂ), z∉F⁻¹'(Q:Set ℂ):=ae_iff.2 (by
      rw [show {a:ℂ|¬a∉F⁻¹'(Q:Set ℂ)}=F⁻¹'(Q:Set ℂ) by ext a;simp only [mem_setOf_eq,not_not]]
      exact hFQ.measure_zero volume)
    filter_upwards [hAvoid] with z hz
    simp [X,X₀,E₀,Set.mem_sdiff,show F z∉(Q:Set ℂ) from hz]
  rw [Measure.restrict_congr_set hAE]
  have hReg(z:ℂ)(hz:z∈X₀):lam U z≤‖deriv F z‖*lam Y (F z):=
    actual_iterate_hyperbolic_upper hd c hU.isOpen hV.isOpen hProp Q hQ (hAU hz.1) (hE₀Y hz.2)
  have hDer:∀z∈X₀,deriv F z≠0:=fun z hz h=>hz.2.2 (hQ z (hAU hz.1) h)
  have hC:ContinuousOn (lam Y) E₀:=(actual_lam_continuousOn hY
    (hV.isBounded.subset sdiff_subset) (jordan_puncture_connected hV Q)).mono hE₀Y
  let g:ℂ→ℝ≥0∞:=E₀.indicator (fun y=>ENNReal.ofReal (lam Y y^2))
  have hg:Measurable g:=by
    have he:g=E₀.piecewise (fun y=>ENNReal.ofReal (lam Y y^2)) (fun _=>0):=by
      funext y
      by_cases hy:y∈E₀ <;> simp [g,hy]
    rw [he]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hC.pow 2)).measurable_piecewise
      continuousOn_const hE₀.measurableSet
  have hL:∀w:ℂ,Nonempty ({z:ℂ//z∈X₀∧F z=w}↪Fin D'):=by
    intro w
    by_cases hw:w∈E
    · obtain ⟨e⟩:=hB w hw
      let j:{z:ℂ//z∈X₀∧F z=w}↪{z:ℂ//z∈A∧F z=w}:=
        ⟨fun z=>⟨z,z.2.1.1,z.2.2⟩,fun x y he=>Subtype.ext (congrArg (fun z:{z:ℂ//z∈A∧F z=w}=>z.val) he)⟩
      exact ⟨j.trans e⟩
    · haveI:IsEmpty {z:ℂ//z∈X₀∧F z=w}:=⟨fun z=>hw (z.2.2 ▸ z.2.1.2.1)⟩
      exact ⟨⟨isEmptyElim,fun z=>isEmptyElim z⟩⟩
  have hG:∫⁻y,g y=∫⁻y in E₀,ENNReal.ofReal (lam Y y^2):=lintegral_indicator hE₀.measurableSet (fun y=>ENNReal.ofReal (lam Y y^2))
  have hCV:ContinuousOn (lam V) E₀:=(actual_lam_continuousOn hV.isOpen hV.isBounded hV.isConnected).mono
    (hE₀Y.trans sdiff_subset)
  have hAEM:AEMeasurable (fun y=>ENNReal.ofReal (lam V y^2)) (volume.restrict E₀):=
    (ENNReal.continuous_ofReal.comp_continuousOn (hCV.pow 2)).aemeasurable hE₀.measurableSet
  have hSplit:(∫⁻y in E₀,ENNReal.ofReal (lam Y y^2))=
      (∫⁻y in E₀,ENNReal.ofReal (lam V y^2))+
      ∫⁻y in E₀,ENNReal.ofReal (jordanGain V Q y):=by
    rw [←lintegral_add_left' hAEM]
    apply setLIntegral_congr_fun hE₀.measurableSet
    intro y hy
    have hM:=lam_anti hY (show Y⊆V from sdiff_subset) (hE₀Y hy)
    have hN:0≤jordanGain V Q y:=sub_nonneg.mpr (pow_le_pow_left₀ (lam_nonneg _ _) hM 2)
    change ENNReal.ofReal (lam Y y^2)=ENNReal.ofReal (lam V y^2)+ENNReal.ofReal (jordanGain V Q y)
    rw [←ENNReal.ofReal_add (sq_nonneg _) hN]
    congr 1
    simp [jordanGain,Y]
  calc
    _≤∫⁻z in X₀,ENNReal.ofReal (‖deriv F z‖^2)*g (F z):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hX₀.measurableSet] with z hz
      change ENNReal.ofReal (lam U z^2)≤ENNReal.ofReal (‖deriv F z‖^2)*
        E₀.indicator (fun y=>ENNReal.ofReal (lam Y y^2)) (F z)
      have hFE:F z∈E₀:=hz.2
      rw [indicator_of_mem hFE,←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (lam_nonneg _ _) (hReg z hz) 2)
    _≤(D':ℝ≥0∞)*∫⁻y,g y:=actual_weighted_jacobian_upper hX₀
      (LittleCycleDynamics.iterate_holo d c n).differentiableOn hF hDer D' hL hg
    _=(D':ℝ≥0∞)*((∫⁻y in E₀,ENNReal.ofReal (lam V y^2))+
        ∫⁻y in E₀,ENNReal.ofReal (jordanGain V Q y)):=by rw [hG,hSplit]
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add
      (lintegral_mono_set (show E₀⊆E from sdiff_subset))
      (actual_jordan_subset_area_gain hV Q hQV hE₀Y)) bot_le

/-- Physical hyperbolic area estimate with an iterate-independent
critical-value cost, using the actual finite outer restriction degree. -/
theorem actual_dynamic_area {d n D D':ℕ}(hd:2≤d)(c:ℂ)
    {U V A E:Set ℂ}(hU:TauCeti.IsJordanDomain U)(hV:TauCeti.IsJordanDomain V)
    (hA:IsOpen A)(hAU:A⊆U)(hE:IsOpen E)(hEV:E⊆V)
    (hMap:((criticalIter d c)^[n]) '' U=V)
    (hProp:∀K:Set ℂ,IsCompact K→K⊆V→IsCompact (U∩((criticalIter d c)^[n])⁻¹'K))
    (hD:∀y∈V,Nonempty ({z:ℂ//z∈U∧(criticalIter d c)^[n] z=y}↪Fin D))
    (hB:∀y∈E,Nonempty ({z:ℂ//z∈A∧(criticalIter d c)^[n] z=y}↪Fin D')):
    (∫⁻z in A∩((criticalIter d c)^[n])⁻¹'E,ENNReal.ofReal (lam U z^2))≤
      (D':ℝ≥0∞)*((∫⁻y in E,ENNReal.ofReal (lam V y^2))+ENNReal.ofReal (2*Real.pi*(D:ℝ))):=by
  obtain ⟨Q,hCD,hQsub,hQ⟩:=actual_proper_iterate_critical_values hd c hU hV hMap hProp hD
  refine (actual_dynamic_area_with_values hd c hU hV hA hAU hE hEV hProp hB Q hQsub hQ).trans ?_
  have hR:(Q.card:ℝ)≤D:=by exact_mod_cast hCD
  gcongr

end GeneralMultibrot.ActualDynamicalPunctureArea
