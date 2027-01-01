/- Actual area/length upper height bound for a genuine embedded
annular band. Its physical loop length can be measured only inside
one fixed ball; nothing is assumed about the distant pockets. -/
module
public import GeneralMultibrot.ActualStripBandLengthArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot
open GeneralMultibrot.ActualStripBandLengthArea GeneralMultibrot.ActualFiniteStripBandLifts
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 1500000

theorem actual_embedded_ring_height_bound {a b R L:ℝ}(hab:a<b)(hR:0<R)(hL:0<L)
    {P:ℂ→ℂ}(hP:DifferentiableOn ℂ P (extendedBand a b))
    (hInj:InjOn P (fundamentalBand a b))(p:ℂ)
    (hLength:∀y∈Ioo a b,ENNReal.ofReal L≤∫⁻x in Ico (0:ℝ) 1,
      (ball p R).indicator (fun _=>(1:ℝ≥0∞)) (P ((x:ℂ)+(y:ℂ)*I))*
        ‖deriv P ((x:ℂ)+(y:ℂ)*I)‖ₑ):
    L^2*(b-a)≤π*R^2:=by
  let ρ:ℂ→ℝ≥0∞:=(ball p R).indicator (fun _=>1)
  have hρ:Measurable ρ:=measurable_const.indicator measurableSet_ball
  let φ:Fin 1→ℂ→ℂ:=fun _=>P
  have hDis:Pairwise (fun i j:Fin 1=>Disjoint (φ i '' fundamentalBand a b) (φ j '' fundamentalBand a b)):=by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim _ _))
  have H:=actual_strip_band_area_lower hab (fun _:Fin 1=>hP) (fun _:Fin 1=>hInj) hDis hρ
    (L:=ENNReal.ofReal L) (by intro y hy;simpa [φ,ρ,Fin.sum_univ_one] using hLength y hy)
  have hArea:(∫⁻z in ⋃i,φ i '' fundamentalBand a b,(ρ z)^2)≤volume (ball p R):=by
    calc
      _≤∫⁻ z,(ρ z)^2:=lintegral_mono' Measure.restrict_le_self le_rfl
      _=volume (ball p R):=by
        have he:(fun z:ℂ=>(ρ z)^2)=(ball p R).indicator (fun _=>(1:ℝ≥0∞)):=by
          funext z
          by_cases hz:z∈ball p R <;> simp [ρ,hz]
        rw [he,lintegral_indicator measurableSet_ball,lintegral_one,Measure.restrict_apply_univ]
  have H':(ENNReal.ofReal L*ENNReal.ofReal (b-a))^2≤
      ((1:ℝ≥0∞)*ENNReal.ofReal (b-a))*volume (ball p R):=by
    calc
      _≤((1:ℝ≥0∞)*ENNReal.ofReal (b-a))*(∫⁻ z in ⋃i,φ i '' fundamentalBand a b,(ρ z)^2):=by
        simpa only [Nat.cast_one] using H
      _≤_:=mul_le_mul_right hArea _
  change (ENNReal.ofReal L*ENNReal.ofReal (b-a))^2≤
    ((1:ℝ≥0∞)*ENNReal.ofReal (b-a))*volume (ball p R) at H'
  rw [one_mul] at H'
  have hRhs:0≤π*R^2:=by positivity
  have he:volume (ball p R)=ENNReal.ofReal (π*R^2):=by
    rw [Complex.volume_ball,ENNReal.ofReal_mul Real.pi_nonneg,ENNReal.ofReal_pow hR.le,
      ←ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,mul_comm]
  rw [he] at H' 
  -- use finite nonnegative real arithmetic for the actual area estimate
  have H'' :(L*(b-a))^2≤(b-a)*(π*R^2):=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul hL.le,
      ENNReal.ofReal_mul (sub_nonneg.2 hab.le)]
    exact H'
  have hCancel: L^2*(b-a)*(b-a)≤(π*R^2)*(b-a):=by convert H'' using 1 <;> ring
  exact (mul_le_mul_iff_left₀ (sub_pos.2 hab)).1 hCancel

end GeneralMultibrot.ActualCircleEnergySeparation
