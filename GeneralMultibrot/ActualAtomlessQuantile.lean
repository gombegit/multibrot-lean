/- Exact buffer quantiles for any finite atomless measure on a
coordinate interval. This handles arbitrary measurable route classes
and genuine measurable circle reparametrizations, with no interval
assumption on the selected paths. -/
module
public import GeneralMultibrot.ActualMeasuredAnnularLeaves

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Metric
open scoped ENNReal
namespace GeneralMultibrot.ActualAtomlessQuantile
set_option maxHeartbeats 7000000

/-- Real cumulative mass of a finite atomless measure on the line is
continuous. The local proof uses a shrinking true physical closed-ball
intersection exactly equal to a singleton of zero measure. -/
theorem finite_atomless_distribution_continuous (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]:
    Continuous (fun t:ℝ=>μ.real (Iic t)):=by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.continuousAt_iff.2
  intro ε hε
  let δ(n:ℕ):ℝ:=1/(n+1:ℝ)
  let D(n:ℕ):Set ℝ:=closedBall x (δ n)
  have hδ(n:ℕ):0<δ n:=by dsimp [δ];positivity
  have hAnti:Antitone D:=by
    intro n m hnm
    apply closedBall_subset_closedBall
    exact one_div_le_one_div_of_le (by positivity:0<(n:ℝ)+1) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hInter:(⋂n:ℕ,D n)={x}:=by
    ext y;constructor
    · intro hy
      by_contra hne
      have hne':y≠x:=hne
      have hd:0<dist y x:=dist_pos.mpr hne'
      obtain ⟨n,hn⟩:=exists_nat_gt (1/dist y x)
      have hN:0<(n:ℝ)+1:=by positivity
      have hgt:1<dist y x*((n:ℝ)+1):=by
        have H:1< (n:ℝ)*dist y x:=(div_lt_iff₀ hd).1 hn
        nlinarith
      have hD:dist y x≤δ n:=mem_iInter.1 hy n
      have H:(dist y x)*((n:ℝ)+1)≤1:=(le_div_iff₀ hN).1 hD
      linarith
    · rintro rfl
      exact mem_iInter.2 fun n=>mem_closedBall_self (hδ n).le
  have hLim:Tendsto (fun n=>μ (D n)) atTop (𝓝 0):=by
    have H:=tendsto_measure_iInter_atTop (μ:=μ) (s:=D) (fun _=>isClosed_closedBall.measurableSet.nullMeasurableSet) hAnti ⟨0,measure_ne_top μ _⟩
    rw [hInter,measure_singleton] at H;exact H
  obtain ⟨n,hn⟩:=(hLim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  have hDsmall:μ.real (D n)<ε:=by
    change (μ (D n)).toReal<ε
    have H: (μ (D n)).toReal<(ENNReal.ofReal ε).toReal:=(ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hn
    simpa [ENNReal.toReal_ofReal hε.le] using H
  refine ⟨δ n,hδ n,?_⟩
  intro y hy
  have hxy:|y-x|<δ n:=by simpa only [Real.dist_eq] using hy
  have h1:Iic y⊆Iic x∪D n:=by
    intro z hz
    rcases le_or_gt z x with h|h
    · exact Or.inl h
    · refine Or.inr (show dist z x≤δ n from ?_)
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h)]
      have H:=abs_lt.1 hxy
      linarith [show z≤y from hz]
  have h2:Iic x⊆Iic y∪D n:=by
    intro z hz
    rcases le_or_gt z y with h|h
    · exact Or.inl h
    · refine Or.inr (show dist z x≤δ n from ?_)
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show z≤x from hz))]
      have H:=abs_lt.1 hxy
      linarith
  have hA:μ.real (Iic y)≤μ.real (Iic x)+μ.real (D n):=(measureReal_mono h1).trans (measureReal_union_le _ _)
  have hB:μ.real (Iic x)≤μ.real (Iic y)+μ.real (D n):=(measureReal_mono h2).trans (measureReal_union_le _ _)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith,by linarith⟩

/-- Exact mass of an open interval between two cumulative levels for
atomless finite measures; endpoint masses vanish. -/
theorem atomless_open_interval_mass (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a b:ℝ} (hab:a≤b):μ.real (Ioo a b)=μ.real (Iic b)-μ.real (Iic a):=by
  have hEq:Iic b\Iic a=Ioc a b:=by ext t;simp [and_comm]
  have he:(Ioo a b: Set ℝ)=ᵐ[μ]Ioc a b:=Ioo_ae_eq_Ioc' (measure_singleton b)
  rw [show μ.real (Ioo a b)=μ.real (Ioc a b) from congrArg ENNReal.toReal (measure_congr he),←hEq]
  exact measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic

/-- Four ordered quantile levels with exactly prescribed two end
buffers and narrow positive slack sets. This guarantees actual leaves
for comparison and core sides even when the transverse set is ragged. -/
theorem atomless_four_quantiles (μ:Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h0:μ (Iic 0)=0) (h1:μ (Iic 1)=μ univ) {b e:ℝ} (hb:0<b) (he:0<e)
    (hMass:2*b+2*e<μ.real univ):
    ∃a a' z' z:ℝ,0≤a∧a<a'∧a'<z'∧z'<z∧z≤1∧
      μ.real (Iio a)=b∧μ.real (Ioi z)=b∧
      μ.real (Ioo a a')=e∧μ.real (Ioo z' z)=e∧
      μ.real (Ioo a' z')=μ.real univ-2*b-2*e:=by
  let F:ℝ→ℝ:=fun t=>μ.real (Iic t)
  have hF:Continuous F:=finite_atomless_distribution_continuous μ
  have hFL:F 0=0:=by unfold F;change (μ (Iic 0)).toReal=0;rw [h0,ENNReal.toReal_zero]
  have hFU:F 1=μ.real univ:=by unfold F;change (μ (Iic 1)).toReal=(μ univ).toReal;rw [h1]
  have hMono:Monotone F:=fun a b hab=>measureReal_mono (Iic_subset_Iic.2 hab)
  have hLevel(s:ℝ)(hs:0≤s)(hst:s≤μ.real univ):∃t∈Icc (0:ℝ) 1,F t=s:=
    intermediate_value_Icc zero_le_one hF.continuousOn (show s∈Icc (F 0) (F 1) by rw [hFL,hFU];exact ⟨hs,hst⟩)
  obtain ⟨a,ha,hFa⟩:=hLevel b hb.le (by linarith)
  obtain ⟨a',ha',hFa'⟩:=hLevel (b+e) (by linarith) (by linarith)
  obtain ⟨z',hz',hFz'⟩:=hLevel (μ.real univ-b-e) (by linarith) (by linarith)
  obtain ⟨z,hz,hFz⟩:=hLevel (μ.real univ-b) (by linarith) (by linarith)
  have haa:a<a':=by by_contra! h;linarith [hMono h]
  have haz:a'<z':=by by_contra! h;linarith [hMono h]
  have hzz:z'<z:=by by_contra! h;linarith [hMono h]
  have hLa:μ.real (Iio a)=b:=by
    rw [show μ.real (Iio a)=μ.real (Iic a) from congrArg ENNReal.toReal (measure_congr (Iio_ae_eq_Iic' (measure_singleton a)))];exact hFa
  have hRz:μ.real (Ioi z)=b:=by
    rw [show Ioi z=(univ:Set ℝ)\Iic z by ext t;simp,measureReal_sdiff (subset_univ _) measurableSet_Iic]
    change μ.real univ-F z=b;linarith
  refine ⟨a,a',z',z,ha.1,haa,haz,hzz,hz.2,hLa,hRz,?_ ,?_ ,?_⟩
  · rw [atomless_open_interval_mass μ haa.le];change F a'-F a=e;linarith
  · rw [atomless_open_interval_mass μ hzz.le];change F z-F z'=e;linarith
  · rw [atomless_open_interval_mass μ haz.le];change F z'-F a'=μ.real univ-2*b-2*e;linarith

/-- Arbitrary measurable coordinate reparametrization of a measurable
transverse selection. If the coordinate is injective on the selection,
its pushforward mass is finite and atomless, even across a seam. -/
theorem actual_coordinate_buffer_quantiles (S:Set ℝ) (hS:S⊆Ioo 0 1) (hSm:MeasurableSet S)
    (q:ℝ→ℝ) (hq:Measurable q) (hqI:InjOn q S) (hqMap:MapsTo q S (Ico (0:ℝ) 1))
    {b e:ℝ} (hb:0<b) (he:0<e) (hMass:2*b+2*e<volume.real S):
    ∃a a' z' z:ℝ,0≤a∧a<a'∧a'<z'∧z'<z∧z≤1∧
      volume.real (S∩q ⁻¹' Iio a)=b∧volume.real (S∩q ⁻¹' Ioi z)=b∧
      volume.real (S∩q ⁻¹' Ioo a a')=e∧volume.real (S∩q ⁻¹' Ioo z' z)=e∧
      volume.real (S∩q ⁻¹' Ioo a' z')=volume.real S-2*b-2*e:=by
  let ν:=volume.restrict S
  have hFin:volume S≠∞:=ne_top_of_le_ne_top (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top) (measure_mono hS)
  letI:IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr hFin
  let μ:=Measure.map q ν
  letI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hFormula(T:Set ℝ)(hT:MeasurableSet T):μ T=volume (S∩q ⁻¹' T):=by
    rw [show μ=Measure.map q ν from rfl,Measure.map_apply hq hT,show ν=volume.restrict S from rfl,Measure.restrict_apply (hT.preimage hq),inter_comm]
  letI:NullSingletonClass μ:=by
    constructor
    intro x
    rw [hFormula _ (measurableSet_singleton x)]
    apply Set.Subsingleton.measure_zero
    intro y hy z hz
    exact hqI hy.1 hz.1 (hy.2.trans hz.2.symm)
  have h0:μ (Iic 0)=0:=by
    rw [hFormula _ measurableSet_Iic]
    have hSub:S∩q ⁻¹' Iic 0⊆S∩q ⁻¹' ({0}:Set ℝ):=by
      rintro x ⟨hx,hx'⟩
      exact ⟨hx,le_antisymm hx' (hqMap hx).1⟩
    exact measure_mono_null hSub (by rw [←hFormula _ (measurableSet_singleton 0)];exact measure_singleton 0)
  have hU:μ univ=volume S:=by rw [hFormula _ MeasurableSet.univ,preimage_univ,inter_univ]
  have h1:μ (Iic 1)=μ univ:=by
    rw [hFormula _ measurableSet_Iic,hU,inter_eq_left.mpr]
    exact fun x hx=>(hqMap hx).2.le
  have hR(T:Set ℝ)(hT:MeasurableSet T):μ.real T=volume.real (S∩q ⁻¹' T):=congrArg ENNReal.toReal (hFormula T hT)
  have hUR:μ.real univ=volume.real S:=congrArg ENNReal.toReal hU
  obtain ⟨a,a',z',z,ha,haa,haz,hzz,hz,hL,hRz,hLA,hRZ,hC⟩:=atomless_four_quantiles μ h0 h1 hb he (by rwa [hUR])
  exact ⟨a,a',z',z,ha,haa,haz,hzz,hz,(hR _ measurableSet_Iio).symm.trans hL,(hR _ measurableSet_Ioi).symm.trans hRz,
    (hR _ measurableSet_Ioo).symm.trans hLA,(hR _ measurableSet_Ioo).symm.trans hRZ,(hR _ measurableSet_Ioo).symm.trans (hUR ▸ hC)⟩

end GeneralMultibrot.ActualAtomlessQuantile
