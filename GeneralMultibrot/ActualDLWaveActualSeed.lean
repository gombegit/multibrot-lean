/-
Actual DL wave core seed. Full analytic quadrilateral forward
boundary limits, true target AF low collars and the embedded
physical inverse collar of the immersion together give every
core leaf an actual uniform initial lift and true compact start.
No independent leaf lift is assumed.
-/
module
public import GeneralMultibrot.ActualDLOrderedStripFull
public import GeneralMultibrot.CanonicalActualJointOpenLift
public import GeneralMultibrot.ActualDLMaximalLiftCurves
public import GeneralMultibrot.CanonicalActualPartialLiftDomain
public import GeneralMultibrot.ActualDLInitialCollar
public import GeneralMultibrot.ActualDLMaximalWaveFamily
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualDLWaveLiftAdapter

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S bx_pt)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLWaveLiftAdapter
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Every true target wave core boundary point has a full within
rectangle approach to the actual physical compact obstacle. -/
theorem actual_wave_core_full_physical_ends {V T:Set ℂ}(A:RingCoordinates V T)
    {u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}(H:FullWaveRect A.h u v K Q q X Y)
    {x:ℝ}(hx:x∈Ioo 0 (K-4)):
    Tendsto (baseCoreChart A.P q) (𝓝[Bx (K-4)] (x:ℂ)) (𝓝ˢ T)∧
      Tendsto (baseCoreChart A.P q) (𝓝[Bx (K-4)] ((x:ℂ)+I)) (𝓝ˢ T):=by
  have hX:x+4∈Ioo 0 K:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hm:MapsTo (fun z:ℂ=>z+4) (Bx (K-4)) (Bx K):=fun z hz=>
    ⟨⟨by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.1],
      by simp only [add_re,show (4:ℂ).re=(4:ℝ) by norm_num];linarith [hz.1.2]⟩,by simpa using hz.2⟩
  have hAF(a:ℝ):Tendsto A.P (𝓝[S A.h] (a:ℂ)) (𝓝ˢ T):=by
    intro O hO
    obtain ⟨δ,hδ,hL⟩:=A.chart.af.low O hO
    change ∀ᶠ z in 𝓝[S A.h] (a:ℂ),A.P z∈O
    filter_upwards [(continuous_im.tendsto (a:ℂ)).mono_left nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds (by simpa using hδ : (a:ℂ).im<δ)),
      self_mem_nhdsWithin] with z hz hzS using hL z hzS hz
  have hShift₀:Tendsto (fun z:ℂ=>z+4) (𝓝[Bx (K-4)] (x:ℂ)) (𝓝[Bx K] ((x+4:ℝ):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono hm⟩
    have hC:Continuous (fun z:ℂ=>z+4):=by fun_prop
    simpa only [Complex.ofReal_add,Complex.ofReal_ofNat] using
      (hC.continuousAt (x:=(x:ℂ))).tendsto.mono_left (show 𝓝[Bx (K-4)] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
  have hShift₁:Tendsto (fun z:ℂ=>z+4) (𝓝[Bx (K-4)] ((x:ℂ)+I)) (𝓝[Bx K] (((x+4:ℝ):ℂ)+I)) :=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono hm⟩
    have hC:Continuous (fun z:ℂ=>z+4):=by fun_prop
    simpa [add_assoc,add_comm,add_left_comm] using
      (hC.continuousAt (x:=((x:ℂ)+I))).tendsto.mono_left
        (show 𝓝[Bx (K-4)] ((x:ℂ)+I)≤𝓝 ((x:ℂ)+I) from nhdsWithin_le_nhds)
  have hL₀:Tendsto q (𝓝[Bx K] ((x+4:ℝ):ℂ)) (𝓝[S A.h] (X (x+4):ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨H.lowForward _ hX,eventually_mem_nhdsWithin.mono H.base.rect.qm⟩
  have hL₁:Tendsto q (𝓝[Bx K] (((x+4:ℝ):ℂ)+I)) (𝓝[S A.h] (Y (x+4):ℂ)):=
    tendsto_nhdsWithin_iff.mpr ⟨H.highForward _ hX,eventually_mem_nhdsWithin.mono H.base.rect.qm⟩
  exact ⟨(hAF _).comp (hL₀.comp hShift₀),(hAF _).comp (hL₁.comp hShift₁)⟩

/-- Exact actual uniformly marked inverse-collar seed for EVERY
core leaf coordinate; its lower and upper target end filters are
simultaneously true. -/
theorem actual_wave_inverse_collar_seed {U V S₀ T O:Set ℂ}
    (A:RingCoordinates V T)
    {u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}(H:FullWaveRect A.h u v K Q q X Y)
    (hK:4<K){f:ℂ→ℂ}(hU:IsOpen U)(fd:DifferentiableOn ℂ f U)(fn:∀z∈U,deriv f z≠0)
    (hO:IsOpen O)(hOU:O⊆U)(hi:InjOn f O)(hSO:S₀⊆O)(hST:f '' S₀=T):
    ∃ B:MarkedInitialLift (K-4) (baseCoreChart A.P q) f U,
      B.L=Bx (K-4)∩(baseCoreChart A.P q)⁻¹'(f '' O)∧
      B.seed=(invFunOn f O)∘baseCoreChart A.P q∧
      (∀x∈Ioo 0 (K-4),∃ ε>0,∃s∈Ioo (0:ℝ) 1,
        ∀x'∈ball x ε,∀t∈Ioc 0 s,linePt x' t∈B.L)∧
      (∀x∈Ioo 0 (K-4),
        Tendsto (targetLeaf (baseCoreChart A.P q) x) (𝓝[>] (0:ℝ)) (𝓝ˢ T)∧
        Tendsto (targetLeaf (baseCoreChart A.P q) x) (𝓝[<] (1:ℝ)) (𝓝ˢ T)):=by
  obtain ⟨B,hBL,hBS⟩:=actual_marked_initial_lift_from_collar hU
    (baseCoreChart_diff H.base A.chart.af.diff) fd fn hO hOU hi
  have hFopen:IsOpen (f '' O):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hO (fd.mono hOU) hi
  have hTF:T⊆f '' O:=hST ▸ image_mono hSO
  refine ⟨B,hBL,hBS,?_ ,?_⟩
  · intro x hx
    have hL:∀ᶠ z in 𝓝[Bx (K-4)] (x:ℂ),baseCoreChart A.P q z∈f '' O:=
      (actual_wave_core_full_physical_ends A H hx).1.eventually (hFopen.mem_nhdsSet.mpr hTF)
    obtain ⟨W,hW,hWsub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hL
    obtain ⟨δ,hδ,hδW⟩:=Metric.mem_nhds_iff.mp hW
    let ε:=min δ (min x (K-4-x))/4
    let s:=min δ 1/4
    have hε:0<ε:=by dsimp [ε];exact div_pos (lt_min hδ (lt_min hx.1 (sub_pos.mpr hx.2))) (by norm_num)
    have hs:0<s:=by dsimp [s];positivity
    have hs1:s<1:=by dsimp [s];linarith [min_le_right δ (1:ℝ)]
    refine ⟨ε,hε,s,⟨hs,hs1⟩,fun y hy t ht=>?_⟩
    have hyε:|y-x|<ε:=by simpa [Real.dist_eq] using hy
    have hεx:ε≤x/4:=by dsimp [ε];linarith [(min_le_left x (K-4-x)),min_le_right δ (min x (K-4-x))]
    have hεK:ε≤(K-4-x)/4:=by dsimp [ε];linarith [(min_le_right x (K-4-x)),min_le_right δ (min x (K-4-x))]
    have hyI:y∈Ioo 0 (K-4):=by have hy' := abs_lt.mp hyε;constructor <;> linarith [hx.1,hx.2]
    have hzB:linePt y t∈Bx (K-4):=by
      change (linePt y t).re∈Ioo 0 (K-4)∧(linePt y t).im∈Ioo 0 1
      simpa only [linePt_re,linePt_im] using And.intro hyI ⟨ht.1,ht.2.trans_lt hs1⟩
    have hzδ:linePt y t∈ball (x:ℂ) δ:=by
      apply mem_ball.mpr
      rw [dist_eq_norm]
      have hT:linePt y t-(x:ℂ)=((y-x:ℝ):ℂ)+(t:ℂ)*I:=by simp [linePt];push_cast;ring
      rw [hT]
      have hNorm:=norm_add_le (((y-x:ℝ):ℂ)) ((t:ℂ)*I)
      rw [norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg ht.1.le] at hNorm
      have he:ε≤δ/4:=by dsimp [ε];linarith [min_le_left δ (min x (K-4-x))]
      have hsd:s≤δ/4:=by dsimp [s];linarith [min_le_left δ (1:ℝ)]
      linarith [ht.2,hδ]
    rw [hBL]
    exact ⟨hzB,hWsub ⟨hδW hzδ,hzB⟩⟩
  · intro x hx
    obtain ⟨hL,hR⟩:=actual_wave_core_full_physical_ends A H hx
    have hB₀:Tendsto (linePt x) (𝓝[>] (0:ℝ)) (𝓝[Bx (K-4)] (x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [linePt] using (linePt_continuous x).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      · exact (show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>CanonicalQuadCore.bx_pt hx ht)
    have hB₁:Tendsto (linePt x) (𝓝[<] (1:ℝ)) (𝓝[Bx (K-4)] ((x:ℂ)+I)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [linePt] using (linePt_continuous x).continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      · exact (show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>CanonicalQuadCore.bx_pt hx ht)
    exact ⟨hL.comp hB₀,hR.comp hB₁⟩

end GeneralMultibrot.ActualDLRealAttachment
