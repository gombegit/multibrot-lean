/-
Actual escaping wave leaf. From the compact larger obstacle to the
genuine outer boundary, the literal terminal affine smooth subcurve
after the LAST contact is an actual annular crossing. This includes
approach to the compact obstacle with no physical point landing.
-/
module
public import GeneralMultibrot.ActualPhysicalAnnularWidth
public import GeneralMultibrot.ActualAffineSmoothSubcurve
public import GeneralMultibrot.ActualDLWaveArcAssembly

@[expose] public section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The true final physical subcurve avoids the larger compact
obstacle and has its actual inner/outer end filters. -/
theorem actual_escape_terminal_physical_crossing {U K:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hK:IsCompact K)(hKU:K⊆U)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U)
    (h0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ K))
    (hEsc:∀C:Set ℂ,IsCompact C→C⊆U→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C):
    ∃γ∈physicalCross U K,Subcurve (smoothCurve g gd.continuousOn) γ:=by
  have h1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝ˢ (frontier U)):=by
    intro O hO
    obtain ⟨V,hVo,hFV,hVO⟩:=mem_nhdsSet_iff_exists.mp hO
    let C:=closure U\V
    have hCc:IsCompact C:=hUc.diff hVo
    have hCU:C⊆U:=by
      intro z hz
      by_contra hn
      exact hz.2 (hFV (by rw [hU.frontier_eq];exact ⟨hz.1,hn⟩))
    change ∀ᶠ t:ℝ in 𝓝[<] 1,g t∈O
    filter_upwards [hEsc C hCc hCU,Ioo_mem_nhdsLT one_pos] with t ht htI
    exact hVO (by
      by_contra hn
      exact ht ⟨subset_closure (gm htI),hn⟩)
  have hKavoid:=hEsc K hK hKU
  obtain ⟨v,hv,hNo⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp hKavoid
  have hs:∃s∈Ico (0:ℝ) 1,(s=0∨g s∈K)∧∀t∈Ioo s 1,g t∉K:=by
    by_cases hn:∃t∈Ipar,g t∈K
    · obtain ⟨a,ha,haK⟩:=hn
      let r:=max a v
      have hr:r<1:=max_lt ha.2 hv
      have har:a≤r:=le_max_left _ _
      let C:=Icc a r∩g⁻¹'K
      have hCd:Icc a r⊆Ipar:=fun t ht=>⟨ha.1.trans_le ht.1,ht.2.trans_lt hr⟩
      have hCc:IsCompact C:=isCompact_Icc.of_isClosed_subset
        ((gd.continuousOn.mono hCd).preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed) inter_subset_left
      obtain ⟨s,hs,hMax⟩:=hCc.exists_isGreatest ⟨a,⟨le_rfl,har⟩,haK⟩
      refine ⟨s,⟨ha.1.le.trans hs.1.1,hs.1.2.trans_lt hr⟩,Or.inr hs.2,?_⟩
      intro t ht htK
      by_cases htr:t≤r
      · exact not_lt_of_ge (hMax ⟨⟨hs.1.1.trans ht.1.le,htr⟩,htK⟩) ht.1
      · exact hNo ⟨(le_max_right _ _).trans_lt (lt_of_not_ge htr),ht.2⟩ htK
    · push_neg at hn
      exact ⟨0,⟨le_rfl,one_pos⟩,Or.inl rfl,hn⟩
  obtain ⟨s,hs,hsK,hNo⟩:=hs
  let l:ℝ→ℝ:=fun t=>s+t*(1-s)
  have lc:Continuous l:=by dsimp [l];fun_prop
  have lm:MapsTo l Ipar (Ioo s 1):=by
    intro t ht
    change s<s+t*(1-s)∧s+t*(1-s)<1
    exact ⟨lt_add_of_pos_right _ (mul_pos ht.1 (sub_pos.mpr hs.2)),by
      have he:=mul_lt_of_lt_one_left (sub_pos.mpr hs.2) ht.2;linarith⟩
  have lm':MapsTo l Ipar Ipar:=fun t ht=>⟨hs.1.trans_lt (lm ht).1,(lm ht).2⟩
  obtain ⟨ld,hSub⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
    gd (sub_ne_zero.mpr hs.2.ne') lm'
  let Γ:=smoothCurve (g∘l) ld.continuousOn
  refine ⟨Γ,⟨g∘l,ld,fun t ht=>⟨gm (lm' ht),hNo _ (lm ht)⟩,rfl,?_ ,?_⟩,hSub⟩
  · rcases hsK with hs0|hsK
    · simpa [l,hs0,Function.comp_def] using h0
    · by_cases hs0:s=0
      · simpa [l,hs0,Function.comp_def] using h0
      · have hsI:s∈Ipar:=⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩
        have hL:Tendsto l (𝓝[>] (0:ℝ)) (𝓝 s):=by
          have he:=lc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
          simpa [l] using he
        exact ((gd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hsI)).tendsto.comp hL).mono_right (nhds_le_nhdsSet hsK)
  · apply h1.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he:=lc.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      simpa [l] using he
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact (lm ht).2

/-- Uniform width of the entire true escaping family is controlled
by the genuine larger-obstacle ring height, via actual subcurves. -/
theorem actual_escaping_family_ring_width {U K:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hK:IsCompact K)(hKU:K⊆U)
    (A:RingCoordinates U K)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
      MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn∧
      Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ K)∧
      ∀C:Set ℂ,IsCompact C→C⊆U→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C):
    width volume Γ≤(ENNReal.ofReal A.h)⁻¹:=by
  refine (actual_subcurve_family_mono (Δ:=physicalCross U K) ?_).trans
    (actual_physical_annular_width hU hUc hK hKU A).le
  intro γ hγ
  obtain ⟨g,gd,gm,rfl,h0,hEsc⟩:=hΓ γ hγ
  exact actual_escape_terminal_physical_crossing hU hUc hK hKU gd gm h0 hEsc

end GeneralMultibrot.ActualDLRealAttachment
