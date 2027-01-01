/-
Private general-degree Multibrot. Point capacity zero for the
ACTUAL canonical measured holomorphic leaves, not a boundary
access-count axiom. Finite dyadic physical annular test metrics
have area O(m), while each genuine leaf landing at the point
and reaching a fixed positive radius has length at least m.
The verified length-area inequality forces null transverse mass;
countably many radius classes cover all such landing leaves.
-/
module
public import GeneralMultibrot.CanonicalActualPointBandCrossings
public import GeneralMultibrot.PrimitiveFlagMetric

@[expose] public section
open Set Filter Topology Metric Function Complex MeasureTheory unitInterval
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow
set_option maxHeartbeats 3000000

def pointRadius (j:ℕ):ℝ := (1/2:ℝ)^j
def pointBand (p:ℂ) (j:ℕ):Set ℂ :=
  {z|pointRadius (j+1)<dist z p∧dist z p<pointRadius j}
def pointBandMetric (p:ℂ) (j:ℕ):ℂ→ℝ≥0∞ :=
  (pointBand p j).indicator (fun _=>ENNReal.ofReal (2/pointRadius j))

lemma pointRadius_pos (j:ℕ):0<pointRadius j:=by unfold pointRadius;positivity
lemma pointRadius_succ (j:ℕ):pointRadius (j+1)=pointRadius j/2:=by
  unfold pointRadius;rw [pow_succ];ring
lemma pointRadius_strictAnti : StrictAnti pointRadius := by
  apply strictAnti_nat_of_succ_lt
  intro j;rw [pointRadius_succ];exact half_lt_self (pointRadius_pos j)

theorem pointBand_open (p:ℂ)(j:ℕ):IsOpen (pointBand p j):=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

theorem pointBandMetric_meas (p:ℂ)(j:ℕ):Measurable (pointBandMetric p j):=
  measurable_const.indicator (pointBand_open p j).measurableSet

theorem pointBand_disjoint (p:ℂ){i j:ℕ}(hij:i≠j):Disjoint (pointBand p i) (pointBand p j) := by
  wlog hlt:i<j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  rw [disjoint_left]
  intro w hi hj
  have hR:pointRadius j≤pointRadius (i+1):=pointRadius_strictAnti.antitone (by omega)
  exact (not_lt_of_ge hR) (hi.1.trans hj.2)

/-- Each actual dyadic physical annular metric has a common finite
area upper bound, independent of the band number and physical point. -/
theorem actual_pointBandMetric_area (p:ℂ)(j:ℕ):
    (∫⁻ z,(pointBandMetric p j z)^2)≤ENNReal.ofReal (4*Real.pi) := by
  let a:=ENNReal.ofReal (2/pointRadius j)
  have hSq : (fun z=>(pointBandMetric p j z)^2)=(pointBand p j).indicator (fun _=>a^2) := by
    funext z;by_cases hz:z∈pointBand p j <;> simp [pointBandMetric,a,hz]
  rw [hSq,lintegral_indicator_const (pointBand_open p j).measurableSet]
  calc
    _≤a^2*volume (ball p (pointRadius j)) := by gcongr;exact fun z hz=>hz.2
    _=ENNReal.ofReal (4*Real.pi) := by
      dsimp [a]
      have hr0:0<pointRadius j:=pointRadius_pos j
      have hPi:(NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi:=by rw [ENNReal.ofReal, ← NNReal.coe_real_pi, Real.toNNReal_coe]
      rw [←ENNReal.ofReal_pow (div_nonneg (by norm_num) hr0.le),Complex.volume_ball,hPi,
        ←ENNReal.ofReal_pow hr0.le,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [(pointRadius_pos j).ne']
      ring

variable {Λ:Type*}[MeasurableSpace Λ] {μ:Measure Λ} (F:Flow μ (volume:Measure ℂ) 1)

/-- A true actual physical flow leaf with its genuine original
vertical derivative speed has length at least one in each
crossed physical band. -/
theorem actual_flow_pointBand_piece {B x:ℝ} {q:ℂ→ℂ}
    (hq:DifferentiableOn ℂ q (Bx B))(hx:x∈Ioo 0 B)
    {p u z:ℂ}(γ:Path u z)(hEnd:u=p∨z=p)(ell:Λ)
    (hγ:∀t∈Ioo (0:I) 1,γ t=q ((x:ℂ)+(t:ℝ)*Complex.I))
    (hPos:∀t∈Ioo (0:ℝ) 1,F.pos (ell,t)=q ((x:ℂ)+t*Complex.I))
    (hSpeed:∀t∈Ioo (0:ℝ) 1,‖deriv q ((x:ℂ)+t*Complex.I)‖ₑ≤F.speed (ell,t))
    (j:ℕ){v:I}(hv:v∈Ioo (0:I) 1)(hvR:pointRadius j≤dist (γ v) p):
    ∃ J:Set ℝ,MeasurableSet J∧J⊆Ioo 0 1∧
      (∀t∈J,F.pos (ell,t)∈pointBand p j)∧
      1≤F.len (pointBandMetric p j) ell J := by
  obtain ⟨a,b,ha,hab,hb,hBand,hLen⟩:=actual_vertical_annular_band_length hq hx γ hEnd hγ
    (pointRadius_pos (j+1)) (pointRadius_strictAnti (Nat.lt_succ_self j)) hv hvR
  let J:=Ioo a b
  have hJ:MeasurableSet J:=measurableSet_Ioo
  have hSub:J⊆Ioo 0 1:=fun t ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
  have hPhys(t:ℝ)(ht:t∈J):F.pos (ell,t)∈pointBand p j:=by rw [hPos t (hSub ht)];exact hBand t ht
  let v₀:=ENNReal.ofReal (2/pointRadius j)
  have hD:Measurable (fun t:ℝ=>‖deriv q ((x:ℂ)+t*Complex.I)‖ₑ):=
    ((measurable_deriv q).eNorm.comp (by fun_prop))
  have hOne:1=v₀*ENNReal.ofReal (pointRadius j-pointRadius (j+1)) := by
    dsimp [v₀]
    rw [←ENNReal.ofReal_mul (div_nonneg (by norm_num) (pointRadius_pos j).le),←ENNReal.ofReal_one]
    congr 1
    rw [pointRadius_succ]
    field_simp [(pointRadius_pos j).ne']
    ring
  refine ⟨J,hJ,hSub,hPhys,?_⟩
  calc
    1=v₀*ENNReal.ofReal (pointRadius j-pointRadius (j+1)):=hOne
    _≤v₀*∫⁻ t in J,‖deriv q ((x:ℂ)+t*Complex.I)‖ₑ:=by gcongr
    _=∫⁻ t in J,v₀*‖deriv q ((x:ℂ)+t*Complex.I)‖ₑ:= (lintegral_const_mul _ hD).symm
    _≤F.len (pointBandMetric p j) ell J:=by
      unfold Flow.len
      apply setLIntegral_mono' hJ
      intro t ht
      rw [pointBandMetric,indicator_of_mem (hPhys t ht)]
      gcongr
      exact hSpeed t (hSub ht)

/-- Point capacity zero for the actual finite-transverse-measure
unit-distortion physical holomorphic flow. Every leaf in E has
an actual completed physical path arriving from p and some
positive-time point different from p. Their physical positions
and speeds are exactly the true vertical chart data supplied by
the verified canonical measured leaf construction. -/
theorem actual_point_endpoint_mass_zero [IsFiniteMeasure μ]
    (E:Set Λ) (p:ℂ)
    (hLeaf:∀ell∈E,∃ (B x:ℝ)(q:ℂ→ℂ),
      DifferentiableOn ℂ q (Bx B)∧x∈Ioo 0 B∧
      ∃u z:ℂ,∃γ:Path u z,
        (u=p∨z=p)∧(∀t∈Ioo (0:I) 1,γ t=q ((x:ℂ)+(t:ℝ)*Complex.I))∧
        (∀t∈Ioo (0:ℝ) 1,F.pos (ell,t)=q ((x:ℂ)+t*Complex.I))∧
        (∀t∈Ioo (0:ℝ) 1,‖deriv q ((x:ℂ)+t*Complex.I)‖ₑ≤F.speed (ell,t))∧
        ∃t∈Ioo (0:ℝ) 1,F.pos (ell,t)≠p) :
    μ E=0 := by
  classical
  let E₀:ℕ→Set Λ:=fun j=>{ell|ell∈E∧∃t∈Ioo (0:ℝ) 1,pointRadius j≤dist (F.pos (ell,t)) p}
  have hCover:E⊆⋃j,E₀ j:=by
    intro ell he
    obtain ⟨B,x,q,hq,hx,u,z,γ,hEnd,hγ,hP,hS,t,ht,ht'⟩:=hLeaf ell he
    have hPos:0<dist (F.pos (ell,t)) p:=dist_pos.mpr ht'
    have hLim:Tendsto pointRadius atTop (𝓝 0):=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨j,hj⟩:=(hLim.eventually (gt_mem_nhds hPos)).exists
    exact mem_iUnion.mpr ⟨j,he,t,ht,hj.le⟩
  refine measure_mono_null hCover (measure_iUnion_null ?_)
  intro j
  have hBound (m:ℕ):(m:ℝ≥0∞)^2*μ (E₀ j)≤ENNReal.ofReal ((m:ℝ)*(4*Real.pi)) := by
    let ρ:Fin m→ℂ→ℝ≥0∞:=fun i=>pointBandMetric p (j+i.val)
    obtain ⟨R,hR,hArea,hDom⟩:=GeneralMultibrot.PrimitiveFlagMetric.exists_sup_metric
      (A:=volume) Finset.univ ρ
      (fun i _=>pointBandMetric_meas p (j+i.val)) (fun _=>4*Real.pi)
      (fun _ _=>by positivity) (fun i _=>actual_pointBandMetric_area p (j+i.val))
    have hLength(ell:Λ)(he:ell∈E₀ j):(m:ℝ≥0∞)≤F.len R ell (Ioo 0 1) := by
      obtain ⟨B,x,q,hq,hx,u,z,γ,hEnd,hγ,hP,hS,_⟩:=hLeaf ell he.1
      obtain ⟨t,ht,htR⟩:=he.2
      let v:I:=⟨t,ht.1.le,ht.2.le⟩
      have hv:v∈Ioo (0:I) 1:=ht
      have hΓ : ∀ i:Fin m,pointRadius (j+i.val)≤dist (γ v) p:=by
        intro i;rw [hγ v hv,←hP t ht]
        exact (pointRadius_strictAnti.antitone (by omega)).trans htR
      choose J hJ hSub hBand hLen using fun i:Fin m=>actual_flow_pointBand_piece F hq hx γ hEnd ell hγ hP hS
        (j+i.val) hv (hΓ i)
      have hDis:Pairwise fun i k:Fin m=>Disjoint (J i) (J k):=by
        intro i k hik
        rw [disjoint_left]
        intro t hi hk
        exact disjoint_left.mp (pointBand_disjoint p (show j+i.val≠j+k.val from by
          intro h;apply hik;apply Fin.ext;omega)) (hBand i t hi) (hBand k t hk)
      calc
        (m:ℝ≥0∞)=∑ _i:Fin m,1:=by simp
        _≤∑ i:Fin m,F.len R ell (J i):=Finset.sum_le_sum fun i _=>
          (hLen i).trans (F.len_mono (hDom i (Finset.mem_univ _)))
        _≤_:=F.sum_len_le Finset.univ (fun i _=>hJ i) (fun i _ k _ hik=>hDis hik)
          (fun i _=>hSub i)
    have h:=F.length_area hR hLength
    simp only [one_mul] at h
    refine h.trans ?_
    rw [show (∑ _i:Fin m,4*Real.pi)=(m:ℝ)*(4*Real.pi) by simp [nsmul_eq_mul]]
      at hArea
    exact hArea
  by_contra hE
  have hFin:μ (E₀ j)≠⊤:=measure_ne_top _ _
  have hPos:0<(μ (E₀ j)).toReal:=ENNReal.toReal_pos hE hFin
  obtain ⟨m,hm⟩:=exists_nat_gt (4*Real.pi/(μ (E₀ j)).toReal)
  have hm0:0<(m:ℝ):=(by positivity:0≤4*Real.pi/(μ (E₀ j)).toReal).trans_lt hm
  have he:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound m)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at he
  have hle:(m:ℝ)*(μ (E₀ j)).toReal≤4*Real.pi:=by
    apply le_of_mul_le_mul_left ?_ hm0
    nlinarith [he]
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hPos).mp hm)

end GeneralMultibrot.CanonicalIdeal
