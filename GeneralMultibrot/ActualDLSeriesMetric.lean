/-
Private general-degree Multibrot. Actual overlapping-support DL
series metric, using the literal embedded holomorphic coordinate.
Adapted arithmetic from Kurik MLC/WvK.lean at pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
No disjointness between the earlier inserted arcs and the main
rectangle is required.
-/
module
public import GeneralMultibrot.CanonicalActualPulledFlatMetric
public import GeneralMultibrot.ActualSmoothSubsegmentLength

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalIdeal (vol_Bx')
noncomputable section
namespace GeneralMultibrot.ActualDLSeriesMetric
set_option maxHeartbeats 2600000

abbrev Ipar:=Ioo (0:ℝ) 1

/-- Complete embedded physical rectangle with its inverse map.
Both coordinate maps are genuine holomorphic maps of the stated
open domains and satisfy both inverse identities. -/
structure PhysicalRect (K:ℝ)(U:Set ℂ)(Q q:ℂ→ℂ):Prop where
  pos:0<K
  op:IsOpen U
  Qd:DifferentiableOn ℂ Q U
  qd:DifferentiableOn ℂ q (Bx K)
  Qm:MapsTo Q U (Bx K)
  qm:MapsTo q (Bx K) U
  inv:∀z∈U,q (Q z)=z
  right:∀w∈Bx K,Q (q w)=w

variable {K:ℝ}{U:Set ℂ}{Q q:ℂ→ℂ}

lemma PhysicalRect.Qi (H:PhysicalRect K U Q q):InjOn Q U:=by
  intro x hx y hy he
  rw [←H.inv x hx,he,H.inv y hy]

lemma PhysicalRect.Qcov (H:PhysicalRect K U Q q):Q '' U=Bx K:=by
  refine subset_antisymm H.Qm.image_subset ?_
  intro z hz
  exact ⟨q z,H.qm hz,H.right z hz⟩

/-- Inner compact coordinate rectangle. -/
def Rin (K η:ℝ):Set ℂ:=Icc η (K-η) ×ℂ Icc η (1-η)

lemma Rin_closed (K η:ℝ):IsClosed (Rin K η):=isClosed_Icc.reProdIm isClosed_Icc
lemma Rin_compact (K η:ℝ):IsCompact (Rin K η):=isCompact_Icc.reProdIm isCompact_Icc
lemma Rin_sub {K η:ℝ}(hη:0<η):Rin K η⊆Bx K:=fun z hz=>
  ⟨⟨hη.trans_le hz.1.1,by linarith [hz.1.2]⟩,hη.trans_le hz.2.1,by linarith [hz.2.2]⟩

def inner (U:Set ℂ)(Q:ℂ→ℂ)(K η:ℝ):Set ℂ:=U∩Q⁻¹'Rin K η

def rectMetric (U:Set ℂ)(Q:ℂ→ℂ)(K:ℝ):ℂ→ℝ≥0∞:=pulledFlatMetric U (Bx K) Q

lemma inner_eq (H:PhysicalRect K U Q q){η:ℝ}(hη:0<η):
    inner U Q K η=q '' Rin K η:=by
  ext z;constructor
  · intro hz
    exact ⟨Q z,hz.2,H.inv z hz.1⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨H.qm (Rin_sub hη hw),by rw [mem_preimage,H.right w (Rin_sub hη hw)];exact hw⟩

lemma inner_compact (H:PhysicalRect K U Q q){η:ℝ}(hη:0<η):
    IsCompact (inner U Q K η):=by
  rw [inner_eq H hη]
  exact (Rin_compact K η).image_of_continuousOn (H.qd.continuousOn.mono (Rin_sub hη))

lemma rectMetric_meas (H:PhysicalRect K U Q q):Measurable (rectMetric U Q K):=
    pulledFlatMetric_measurable H.op (isOpen_Bx K) H.Qd

lemma rectMetric_on (H:PhysicalRect K U Q q){w:ℂ}(hw:w∈U):
    rectMetric U Q K w=‖deriv Q w‖ₑ:=by
  simp [rectMetric,pulledFlatMetric,pulledFlatSupport,hw,H.Qm hw]

lemma rectMetric_off {w:ℂ}(hw:w∉U):
    rectMetric U Q K w=0:=by simp [rectMetric,pulledFlatMetric,pulledFlatSupport,hw]

lemma rectMetric_energy (H:PhysicalRect K U Q q):
    (∫⁻z,(rectMetric U Q K z)^2)=ENNReal.ofReal K:=by
  rw [rectMetric,actual_pulled_flat_area H.op (isOpen_Bx K) H.Qd H.Qi (by rw [H.Qcov])]
  rw [Bx,vol_Bx'];simp

/-- True area of the coordinate boundary layer. -/
theorem actual_boundary_layer_area {K η:ℝ}(hK:1≤K)(hη:0<η)(hη':η≤1/2):
    volume (Bx K\Rin K η)≤ENNReal.ofReal (4*η*K):=by
  let T:=Ioo η (K-η) ×ℂ Ioo η (1-η)
  have hT:T⊆Bx K:=fun z hz=>Rin_sub hη ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hTR:T⊆Rin K η:=fun z hz=>⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hTm:MeasurableSet T:=(isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hv:volume T=ENNReal.ofReal ((K-2*η)*(1-2*η)):=by
    dsimp [T]
    rw [vol_Bx',←ENNReal.ofReal_mul (by linarith:0≤K-η-η)]
    congr 1;ring
  have hB:volume (Bx K)=ENNReal.ofReal K:=by rw [Bx,vol_Bx'];simp
  refine (measure_mono (sdiff_subset_sdiff_right hTR)).trans ?_
  rw [measure_sdiff hT hTm.nullMeasurableSet (by rw [hv];exact ENNReal.ofReal_ne_top),hB,hv,
    ←ENNReal.ofReal_sub _ (mul_nonneg (by linarith) (by linarith))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg η])

/-- Actual pullback energy of the physical boundary layer,
excluding the true compact inner rectangle. -/
theorem actual_physical_boundary_layer_energy (H:PhysicalRect K U Q q)
    {η:ℝ}(hK:1≤K)(hη:0<η)(hη':η≤1/2):
    (∫⁻z,(inner U Q K η)ᶜ.indicator (fun w=>(rectMetric U Q K w)^2) z)≤
      ENNReal.ofReal (4*η*K):=by
  let Z:=Bx K\Rin K η
  have hZ:IsOpen Z:=(isOpen_Bx K).sdiff (Rin_closed K η)
  have hCov:Z⊆Q '' U:=by rw [H.Qcov];exact sdiff_subset
  have he:(fun z=>(inner U Q K η)ᶜ.indicator (fun w=>(rectMetric U Q K w)^2) z)=
      fun z=>(pulledFlatMetric U Z Q z)^2:=by
    funext z
    by_cases hz:z∈U
    · by_cases hR:Q z∈Rin K η
      · simp [inner,hz,hR,pulledFlatMetric,pulledFlatSupport,Z]
      · simp [inner,hz,hR,pulledFlatMetric,pulledFlatSupport,Z,rectMetric,H.Qm hz]
    · simp [inner,hz,pulledFlatMetric,pulledFlatSupport,Z,rectMetric]
  rw [he,actual_pulled_flat_area H.op hZ H.Qd H.Qi hCov]
  exact actual_boundary_layer_area hK hη hη'

/-- Young's inequality with a free real coefficient, including
infinite densities in the genuine Borel metric. -/
lemma young_metric {m σ:ℝ≥0∞}{η t:ℝ}(hη:0<η)(ht:0<t):
    (m+ENNReal.ofReal η*σ)^2≤m^2+ENNReal.ofReal (η*t)*m^2+
      ENNReal.ofReal (η/t+η^2)*σ^2:=by
  have h1:0<η/t+η^2:=by positivity
  rcases eq_or_ne m ⊤ with rfl|hm
  · simp
  rcases eq_or_ne σ ⊤ with rfl|hσ
  · rw [ENNReal.top_pow two_ne_zero,ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1).ne',add_top];exact le_top
  lift m to NNReal using hm
  lift σ to NNReal using hσ
  rw [←ENNReal.ofReal_coe_nnreal (p:=m),←ENNReal.ofReal_coe_nnreal (p:=σ)]
  obtain ⟨x,hx⟩:∃x:ℝ,x=m:=⟨_,rfl⟩
  obtain ⟨z,hz⟩:∃z:ℝ,z=σ:=⟨_,rfl⟩
  have a1:0≤x:=hx ▸ m.2
  have a2:0≤z:=hz ▸ σ.2
  rw [←hx,←hz]
  rw [←ENNReal.ofReal_mul hη.le,←ENNReal.ofReal_add a1 (by positivity),←ENNReal.ofReal_pow (by positivity),
    ←ENNReal.ofReal_pow a1,←ENNReal.ofReal_pow a2,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul h1.le,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2:0≤η*(t*x-z)^2/t:=by positivity
  have h3:η*(t*x-z)^2/t=η*t*x^2-2*η*x*z+η/t*z^2:=by field_simp;ring
  rw [h3] at h2
  nlinarith

/-- Test the true rectangle metric with the earlier admissible
metric, but remove the earlier metric from the inner core. -/
def seriesMetric (U:Set ℂ)(Q:ℂ→ℂ)(K η:ℝ)(σ:ℂ→ℝ≥0∞):ℂ→ℝ≥0∞:=
  fun z=>rectMetric U Q K z+ENNReal.ofReal η*(inner U Q K η)ᶜ.indicator σ z

lemma seriesMetric_meas (H:PhysicalRect K U Q q){η:ℝ}(hη:0<η)
    {σ:ℂ→ℝ≥0∞}(hσ:Measurable σ):Measurable (seriesMetric U Q K η σ):=
  (rectMetric_meas H).add ((hσ.indicator (inner_compact H hη).isClosed.measurableSet.compl).const_mul _)

/-- Actual mixed-metric energy with no disjoint-support hypothesis. -/
theorem actual_series_metric_energy (H:PhysicalRect K U Q q)(hK:1≤K)
    {η t:ℝ}(hη:0<η)(hη':η≤1/2)(ht:0<t){σ:ℂ→ℝ≥0∞}(hσ:Measurable σ):
    (∫⁻z,(seriesMetric U Q K η σ z)^2)≤ENNReal.ofReal K+
      ENNReal.ofReal (η*t)*ENNReal.ofReal (4*η*K)+
      ENNReal.ofReal (η/t+η^2)*(∫⁻z,σ z^2):=by
  let m:=rectMetric U Q K
  let G:=inner U Q K η
  have hm:Measurable m:=rectMetric_meas H
  have hG:MeasurableSet G:=(inner_compact H hη).isClosed.measurableSet
  have hp:∀z,(seriesMetric U Q K η σ z)^2≤m z^2+
      ENNReal.ofReal (η*t)*Gᶜ.indicator (fun w=>m w^2) z+
      ENNReal.ofReal (η/t+η^2)*σ z^2:=by
    intro z
    change (m z+ENNReal.ofReal η*Gᶜ.indicator σ z)^2≤m z^2+ENNReal.ofReal (η*t)*Gᶜ.indicator (fun w=>m w^2) z+ENNReal.ofReal (η/t+η^2)*σ z^2
    by_cases hz:z∈G
    · have hn:z∉Gᶜ:=by simpa using hz
      rw [indicator_of_notMem hn,indicator_of_notMem hn,mul_zero,mul_zero,add_zero,add_zero]
      exact le_self_add
    · have hz':z∈Gᶜ:=hz
      rw [indicator_of_mem hz',indicator_of_mem hz']
      exact young_metric hη ht
  refine (lintegral_mono hp).trans ?_
  have h1:=hm.pow_const (2:ℕ)
  have h2:Measurable (Gᶜ.indicator (fun z=>m z^2)):=h1.indicator hG.compl
  have h3:Measurable (fun z=>m z^2+ENNReal.ofReal (η*t)*Gᶜ.indicator (fun w=>m w^2) z):=h1.add (h2.const_mul _)
  rw [lintegral_add_left h3,lintegral_add_left h1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add (add_le_add (rectMetric_energy H).le (mul_le_mul_right
    (actual_physical_boundary_layer_energy H hK hη hη') _)) le_rfl

/-- Scalar consequence of the exact physical metric inequalities. -/
lemma actual_series_scalar {K δ A:ℝ}(hK:1≤K)(hδ:0<δ)(hδ':δ<1/4)(hA:0≤A)
    (H:∀η t:ℝ,0<η→η≤1/2→0<t→(1-δ)*K*(1+η)^2≤K+η*t*(4*η*K)+(η/t+η^2)*A):
    K/(100*δ)≤A:=by
  have hK0:0<K:=by linarith
  obtain ⟨C,rfl⟩:∃C,A=C*K:=⟨A/K,by field_simp⟩
  have hC:0≤C:=nonneg_of_mul_nonneg_left hA hK0
  have H':∀η t:ℝ,0<η→η≤1/2→0<t→(1-δ)*(1+η)^2≤1+4*η^2*t+(η/t+η^2)*C:=fun η t h1 h2 h3=>by
    refine le_of_mul_le_mul_right ?_ hK0
    linarith [H η t h1 h2 h3]
  rw [div_le_iff₀ (by positivity)]
  suffices h:1≤C*(100*δ) by nlinarith
  rcases lt_or_ge C (1/32) with h|h
  · have:=H' (1/2) (1/8) (by norm_num) le_rfl (by norm_num)
    norm_num at this;nlinarith
  · have hC0:0<C:=by linarith
    have h1:=H' (1/(64*C)) (4*C) (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith) (by positivity)
    set η:=1/(64*C) with hη
    have e1:η*C=1/64:=by rw [hη];field_simp
    have hη0:0<η:=by positivity
    have hη2:η≤1/2:=by rw [hη,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
    have e2:4*η^2*(4*C)=η/4:=by linear_combination 16*η*e1
    have e3:(η/(4*C)+η^2)*C=η/4+η/64:=by
      have:η/(4*C)*C=η/4:=by field_simp
      linear_combination this+η*e1
    rw [e2,e3] at h1
    have h2:η*(95/64)≤δ*(9/4):=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hη2), mul_nonneg (mul_nonneg hδ.le hη0.le) (sub_nonneg.mpr hη2)]
    have h3:=mul_le_mul_of_nonneg_left (show η≤δ*(9/4)*(64/95) by linarith) hC
    nlinarith [mul_pos hC0 hδ]

end GeneralMultibrot.ActualDLSeriesMetric
