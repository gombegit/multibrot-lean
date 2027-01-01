/-
Private general-degree Multibrot AL5.3(a). The actual periodic annular
metric supported over the true gap complement of all selected ideal
intervals, with exact conformal Jacobian energy. Its area is bounded
by peripheral width minus the selected class ideal widths plus two
per interval. This is the physical test metric, not merely a bound on
an abstract 'gap family'. Source gap area port is separately credited.
-/
module
public import GeneralMultibrot.CanonicalPeriodicGapArea
public import GeneralMultibrot.PrimitiveActualEndMetric

@[expose] public section
open Set Topology Filter Metric Complex Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveActualEndMetric
noncomputable section
namespace GeneralMultibrot.CanonicalActualGapMetric
set_option maxHeartbeats 1600000

/-- Periodicity of a metric neighborhood of the complement of all
integer translates of pairwise disjoint ideal intervals. -/
theorem actual_gap_neighborhood_per {κ:Type*}[Fintype κ]{lo hi:κ→ℝ}
    (hlt:∀i,lo i<hi i)(hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n)))
    (H:ℝ)(x:ℝ)(n:ℤ):infDist (x+n) (Cm lo hi)≤H↔infDist x (Cm lo hi)≤H:=by
  have hp:∀x:ℝ,∀n:ℤ,infDist x (Cm lo hi)≤H→infDist (x+n) (Cm lo hi)≤H:=by
    intro x n hx
    refine le_of_forall_pos_lt_add fun ε hε=>?_
    obtain ⟨v,hv,h⟩:=(infDist_lt_iff (Cm_nonempty hlt hDis)).1 (hx.trans_lt (lt_add_of_pos_right H hε))
    exact (infDist_le_dist_of_mem (Cm_per n hv)).trans_lt (by rwa [dist_add_right])
  exact ⟨fun h=>by simpa using hp (x+n) (-n) h, hp x n⟩

/-- Exact genuine physical metric with normalized strip height one,
true circumference 1/h, and actual complement C of the ideal base
intervals after scaling by h. -/
theorem actual_gap_metric_energy {κ:Type*}[Fintype κ]{lo hi:κ→ℝ}
    (hlt:∀i,lo i<hi i)(hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n)))
    {h:ℝ}(hh:0<h):
    let C:=(·/h) '' Cm lo hi
    let H:Set ℝ:={x|infDist x C≤1}
    let a:=1/h
    Measurable (density a H)∧
      (∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1)∧
      (∫⁻w,(density a H w)^2)≤ENNReal.ofReal (1/h-(∑i,(hi i-lo i))/h+2*Fintype.card κ):=by
  let C:=(·/h) '' Cm lo hi
  let H:Set ℝ:={x|infDist x C≤1}
  let a:=1/h
  have ha:0<a:=one_div_pos.mpr hh
  have hH:MeasurableSet H:=(isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hScale(x:ℝ):infDist (x/h) C≤1↔infDist x (Cm lo hi)≤h:=by
    rw [show infDist (x/h) C=infDist x (Cm lo hi)/h from infDist_div hh x _]
    rw [div_le_iff₀ hh,one_mul]
  refine ⟨density_meas ha hH,?_,?_⟩
  · intro x n
    have h₁:x=(h*x)/h:=by field_simp
    have h₂:x+a*(n:ℝ)=(h*x+n)/h:=by dsimp [a];field_simp
    calc
      infDist (x+a*(n:ℝ)) C≤1 ↔ infDist ((h*x+n)/h) C≤1 := by rw [h₂]
      _ ↔ infDist (h*x+n) (Cm lo hi)≤h := hScale _
      _ ↔ infDist (h*x) (Cm lo hi)≤h := actual_gap_neighborhood_per hlt hDis h (h*x) n
      _ ↔ infDist ((h*x)/h) C≤1 := (hScale _).symm
      _ ↔ infDist x C≤1 := by rw [←h₁]
  · rw [density_energy ha hH]
    let V:Set ℝ:=Ico 0 1∩{x|infDist x (Cm lo hi)≤h}
    have he:(fun x:ℝ=>h*x) ⁻¹'V=Ico 0 a∩H:=by
      ext x
      change ((0≤h*x∧h*x<1)∧infDist (h*x) (Cm lo hi)≤h)↔((0≤x∧x<a)∧infDist x C≤1)
      have hx:x=(h*x)/h:=by field_simp
      have hleft:0≤h*x↔0≤x:=mul_nonneg_iff_of_pos_left hh
      have hright:h*x<1↔x<a:=by dsimp [a];rw [lt_div_iff₀ hh,mul_comm x h]
      rw [hleft,hright,←hScale (h*x),←hx]
    have hVol:=Real.volume_preimage_mul_left hh.ne' V
    rw [he,abs_of_pos (inv_pos.mpr hh)] at hVol
    rw [hVol]
    have hArea:=gap_area hlt hDis hh
    refine (mul_le_mul_right hArea _).trans ?_
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    <;> ring_nf <;> try exact le_rfl


/-- Every actual positive-height normalized smooth strip path from
lower to upper ideal side, whose true far coordinate misses every
selected canonical ideal interval modulo period, has unit physical
annular length in the single explicit residual metric. No separate
chosen test-metric existence hypothesis is needed. -/
theorem actual_gap_metric_test {κ:Type*}[Fintype κ]{lo hi:κ→ℝ}
    (hlt:∀i,lo i<hi i)(hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n)))
    {h:ℝ}(hh:0<h){x y x' y':ℝ→ℝ}
    (hx:∀t∈Ioo (0:ℝ) 1,HasDerivAt x (x' t) t)(hy:∀t∈Ioo (0:ℝ) 1,HasDerivAt y (y' t) t)
    (hxc:ContinuousOn x' (Ioo 0 1))(hyc:ContinuousOn y' (Ioo 0 1))
    (hStrip:∀t∈Ioo (0:ℝ) 1,y t∈Ioo 0 1)
    (h0:Tendsto y (𝓝[>] 0) (𝓝 0))(h1:Tendsto y (𝓝[<] 1) (𝓝 1))
    {v:ℝ}(hv:v∈Cm lo hi)(h2:Tendsto x (𝓝[<] 1) (𝓝 (v/h))):
    let C:=(·/h) '' Cm lo hi
    let H:Set ℝ:={x|infDist x C≤1}
    let a:=1/h
    1≤∫⁻ t in Ioo (0:ℝ) 1,
      density a H (expA a ((y t:ℂ)+x t*I))*
        ‖(coeff a*expA a ((y t:ℂ)+x t*I))*((y' t:ℂ)+x' t*I)‖ₑ:=by
  let C:=(·/h) '' Cm lo hi
  have hvC:v/h∈C:=mem_image_of_mem _ hv
  have hT:Tendsto (fun t=>infDist (x t) C) (𝓝[<] 1) (𝓝 0):=by
    have hc:infDist (v/h) C=0:=infDist_zero_of_mem hvC
    simpa [hc,Function.comp_def] using (continuous_infDist_pt C).continuousAt.tendsto.comp h2
  have hData:=actual_gap_metric_energy hlt hDis hh
  exact density_end_length (one_div_pos.mpr hh) hData.2.1 hx hy hxc hyc hStrip h0 h1 hT

end GeneralMultibrot.CanonicalActualGapMetric
