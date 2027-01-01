/-
Private general-degree Multibrot. Point-end capacity zero for the
actual smooth physical projected arc families of DL side estimates.
Uses finite annular energy, true arbitrary smooth band length,
and W3 without finite degree loss.
-/
module
public import GeneralMultibrot.ActualDLPointBandLength
public import GeneralMultibrot.ActualDLSmoothMetricPush

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLSmoothMetricPush
open GeneralMultibrot.ActualDLPointBandLength
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal (pointRadius pointBand pointBandMetric pointRadius_pos pointRadius_strictAnti
  pointBandMetric_meas pointBand_disjoint actual_pointBandMetric_area)
noncomputable section
namespace GeneralMultibrot.ActualDLPointWidth
set_option maxHeartbeats 2400000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- All actual smooth physical paths whose chosen strip lifts have
a specified real endpoint p and their other actual lower endpoint
a positive fixed distance away form a zero-width family. -/
theorem actual_physical_point_width_zero {h:ℝ}{P:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    {p r:ℝ}(hr:0<r)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h)),
      γ=smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      ∃y:ℝ,r≤|y-p|∧
        ((Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (p:ℂ))∧Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)))∨
        (Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ))∧Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (p:ℂ))))):
    width volume Γ=0:=by
  have hRad:Tendsto pointRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩:=(hRad.eventually (gt_mem_nhds hr)).exists
  have hBound(m:ℕ)(hm:0<m):width volume Γ≤ENNReal.ofReal (16*Real.pi/(m:ℝ)):=by
    let σ:Fin m→ℂ→ℝ≥0∞:=fun i=>pointBandMetric (p:ℂ) (N+i.val)
    obtain ⟨R,hR,hArea,hDom⟩:=GeneralMultibrot.PrimitiveFlagMetric.exists_sup_metric
      (A:=volume) Finset.univ σ (fun i _=>pointBandMetric_meas _ _) (fun _=>4*Real.pi)
      (fun _ _=>by positivity) (fun i _=>actual_pointBandMetric_area _ _)
    have hSum(z:ℂ):(∑i:Fin m,σ i z)≤R z:=by
      classical
      by_cases h:∃i:Fin m,z∈pointBand (p:ℂ) (N+i.val)
      · obtain ⟨i,hi⟩:=h
        rw [Finset.sum_eq_single i]
        · exact hDom i (Finset.mem_univ _) z
        · intro k hk hki
          have hn:z∉pointBand (p:ℂ) (N+k.val):=by
            intro hz
            exact disjoint_left.mp (pointBand_disjoint (p:ℂ) (show N+i.val≠N+k.val by
              intro he;apply hki.symm;apply Fin.ext;omega)) hi hz
          simp [σ,pointBandMetric,hn]
        · simp
      · push_neg at h
        have he:∀i:Fin m,σ i z=0:=fun i=>by simp [σ,pointBandMetric,h i]
        simp [he]
    have hmR:0<(m:ℝ):=by exact_mod_cast hm
    let a:=ENNReal.ofReal (2/(m:ℝ))
    let ρ:ℂ→ℝ≥0∞:=fun z=>a*R z
    have hρ:Measurable ρ:=hR.const_mul _
    refine (actual_smooth_metric_overflow (isOpen_S h) Pd Pn hρ Γ ?_).trans ?_
    · intro γ hγ
      obtain ⟨g,gd,gm,he,y,hy,hEnds⟩:=hΓ γ hγ
      refine ⟨g,gd,gm,he,?_⟩
      have hY:pointRadius N<dist (y:ℂ) (p:ℂ):=by rw [Complex.dist_eq,←ofReal_sub,norm_real,Real.norm_eq_abs];exact hN.trans_le hy
      have hx{l:Filter ℝ}[NeBot l](hl:∀ᶠ t in l,t∈Ipar)
          (ht:Tendsto g l (𝓝 (y:ℂ))):∃w∈Ipar,pointRadius N≤dist (g w) (p:ℂ):=by
        have h:∀ᶠ t in l,pointRadius N<dist (g t) (p:ℂ):=
          ((continuous_id.dist continuous_const).continuousAt.tendsto.comp ht).eventually (Ioi_mem_nhds hY)
        obtain ⟨w,hw,hw'⟩:=(hl.and h).exists
        exact ⟨w,hw,hw'.le⟩
      have hLen(i:Fin m):(1:ℝ≥0∞)/2≤length (smoothCurve g gd.continuousOn) (σ i):=by
        rcases hEnds with ⟨h0,h1⟩|⟨h0,h1⟩
        · obtain ⟨w,hw,hwR⟩:=hx (show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar from Ioo_mem_nhdsLT one_pos) h1
          apply actual_smooth_point_band gd h0 h1 (Or.inl rfl) (N+i.val) hw
          exact (pointRadius_strictAnti.antitone (by omega)).trans hwR
        · obtain ⟨w,hw,hwR⟩:=hx (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos) h0
          apply actual_smooth_point_band gd h0 h1 (Or.inr rfl) (N+i.val) hw
          exact (pointRadius_strictAnti.antitone (by omega)).trans hwR
      let c:=smoothCurve g gd.continuousOn
      have hL:(m:ℝ≥0∞)/2≤length c R:=by
        calc
          _=∑_i:Fin m,((1:ℝ≥0∞)/2):=by simp [div_eq_mul_inv,nsmul_eq_mul]
          _≤∑i:Fin m,length c (σ i):=Finset.sum_le_sum fun i _=>hLen i
          _≤length c R:=by
            unfold length
            rw [←lintegral_finsetSum' _ fun i _=>((pointBandMetric_meas (p:ℂ) (N+i.val)).comp c.path.continuous.measurable).aemeasurable]
            exact lintegral_mono fun t=>hSum (c.path t)
      change 1≤length c ρ
      unfold length ρ
      rw [lintegral_const_mul' _ _ (by simp [a])]
      change 1≤a*length c R
      refine (le_of_eq ?_).trans (mul_le_mul_right hL _)
      dsimp [a]
      rw [←ENNReal.ofReal_natCast m,←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ)),
        ←ENNReal.ofReal_mul (by positivity)]
      have he:(2/(m:ℝ))*((m:ℝ)/2)=1:=by field_simp
      rw [he,ENNReal.ofReal_one]
    · have hA:(∫⁻z,R z^2)≤ENNReal.ofReal ((m:ℝ)*(4*Real.pi)):=by
        simpa [nsmul_eq_mul] using hArea
      change (∫⁻z,(a*R z)^2)≤_
      simp only [mul_pow]
      rw [lintegral_const_mul' _ _ (by simp [a])]
      refine (mul_le_mul_right hA _).trans_eq ?_
      dsimp [a]
      rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1;field_simp;ring
  apply le_antisymm ?_ zero_le
  by_contra! hPos
  have hFin:width volume Γ≠⊤:=(ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBound 1 one_pos))
  have hRpos:0<(width volume Γ).toReal:=ENNReal.toReal_pos hPos.ne' hFin
  obtain ⟨m,hm⟩:=exists_nat_gt (16*Real.pi/(width volume Γ).toReal)
  have hm0:0<m:=by
    have hp:0≤16*Real.pi/(width volume Γ).toReal:=by positivity
    exact_mod_cast hp.trans_lt hm
  have hB:=hBound m hm0
  rw [←ENNReal.ofReal_toReal hFin,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hB
  have hp:0<(m:ℝ):=by exact_mod_cast hm0
  exact (not_lt_of_ge ((le_div_iff₀ hRpos).mpr (by simpa [mul_comm] using (le_div_iff₀ hp).mp hB))) hm

end GeneralMultibrot.ActualDLPointWidth
