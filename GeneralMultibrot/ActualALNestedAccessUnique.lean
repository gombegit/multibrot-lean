/- Theorem for bounded univalent holomorphic exterior collars, without requiring the map to be the inverse Riemann coordinate of any continuum. The actual short-crosscut argument therefore applies to nested arbitrary full continua (not assuming LC). -/
module
public import GeneralMultibrot.CanonicalAccessInverseUniqueness
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar

@[expose] public section
open Set Filter Topology MeasureTheory Metric Complex Function Bornology
open scoped Real ENNReal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualALNestedAccessUnique
theorem actual_holomorphic_exterior_landing_unique {φ : ℂ→ℂ}
    (hDiff:DifferentiableOn ℂ φ exterior)(hInj:InjOn φ exterior)
    (hBound:∃M:ℝ,∀w∈exterior,‖w‖<2→‖φ w‖≤M)
    {q u v : ℂ} (hq : ‖q‖=1) {γ η : ℝ→ℂ}
    (hγ : ContinuousOn γ (Ioi 0)) (hη : ContinuousOn η (Ioi 0))
    (hγe : ∀ t>0,γ t∈exterior) (hηe : ∀ t>0,η t∈exterior)
    (hγq : Tendsto γ (𝓝[>] 0) (𝓝 q)) (hηq : Tendsto η (𝓝[>] 0) (𝓝 q))
    (hγu : Tendsto (φ∘γ) (𝓝[>] 0) (𝓝 u)) (hηv : Tendsto (φ∘η) (𝓝[>] 0) (𝓝 v)) :
    u=v := by
  let O : Set ℂ := ball 0 1∩{z:ℂ|1/2<‖z‖}
  let f := fun z : ℂ=>φ z⁻¹
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hinv : MapsTo Inv.inv O exterior := by
    intro z hz
    have hn := mem_ball_zero_iff.mp hz.1
    change 1<‖z⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (by linarith [show 1/2<‖z‖ from hz.2] : 0<‖z‖)).mpr hn
  have hf : DifferentiableOn ℂ f O := hDiff.comp
    (differentiableOn_id.inv fun z hz=>norm_pos_iff.mp (by linarith [show 1/2<‖z‖ from hz.2] : 0<‖z‖)) hinv
  have hfi : InjOn f O := fun x hx y hy he=>inv_injective (hInj (hinv hx) (hinv hy) he)
  obtain ⟨M,hM⟩ := hBound
  have hfb : IsBounded (f '' O) := isBounded_closedBall.subset fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    have hn : ‖w⁻¹‖<2 := by
      have hwN : (1/2:ℝ)<‖w‖ := hw.2
      rw [norm_inv]
      have he := (inv_lt_inv₀ (by linarith : 0<‖w‖) (by norm_num : 0<(1/2:ℝ))).2 hwN
      norm_num at he ⊢
      exact he
    exact mem_closedBall_zero_iff.mpr (hM _ (hinv hw) hn)
  have hfin := TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
    (fun z hz=>hf.differentiableAt (hO.mem_nhds hz)) hO.measurableSet.nullMeasurableSet hfi hfb
  have hqi : ‖q⁻¹‖=1 := by rw [norm_inv,hq,inv_one]
  have hcut : ∀ r∈Ioo (0:ℝ) (1/2),ball (0:ℂ) 1∩sphere q⁻¹ r⊆O := by
    intro r hr w hw
    refine ⟨hw.1,?_⟩
    have he := norm_sub_norm_le q⁻¹ w
    have he' := mem_sphere.mp hw.2
    rw [dist_comm,dist_eq_norm] at he'
    rw [hqi,he'] at he
    change 1/2<‖w‖
    linarith [hr.2]
  let γ' := fun t=> (γ t)⁻¹
  let η' := fun t=> (η t)⁻¹
  have nzγ : ∀ t>0,γ t≠0 := fun t ht=>norm_pos_iff.mp (one_pos.trans (hγe t ht))
  have nzη : ∀ t>0,η t≠0 := fun t ht=>norm_pos_iff.mp (one_pos.trans (hηe t ht))
  have hγ' : ContinuousOn γ' (Ioi 0) := hγ.inv₀ nzγ
  have hη' : ContinuousOn η' (Ioi 0) := hη.inv₀ nzη
  have hγ'd : ∀ t>0,γ' t∈ball (0:ℂ) 1 := fun t ht=>by
    rw [mem_ball_zero_iff,show γ' t=(γ t)⁻¹ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ (hγe t ht)
  have hη'd : ∀ t>0,η' t∈ball (0:ℂ) 1 := fun t ht=>by
    rw [mem_ball_zero_iff,show η' t=(η t)⁻¹ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ (hηe t ht)
  have qnz : q≠0 := norm_pos_iff.mp (hq.symm ▸ one_pos)
  have hγ'q : Tendsto γ' (𝓝[>] 0) (𝓝 q⁻¹) := hγq.inv₀ qnz
  have hη'q : Tendsto η' (𝓝[>] 0) (𝓝 q⁻¹) := hηq.inv₀ qnz
  have hγ'u : Tendsto (f∘γ') (𝓝[>] 0) (𝓝 u) := by simpa [f,γ',Function.comp_def] using hγu
  have hη'v : Tendsto (f∘η') (𝓝[>] 0) (𝓝 v) := by simpa [f,η',Function.comp_def] using hηv
  exact unique_landing_in_disk_collar hO hf hfin hqi (by norm_num) hcut hγ' hη' hγ'd hη'd hγ'q hη'q hγ'u hη'v


theorem actual_nested_continuum_access_unique {K L:Set ℂ}{φ θ ψ ξ:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hLK:L⊆K)
    {q u v:ℂ}(hq:‖q‖=1){γ η:ℝ→ℂ}
    (hγ:ContinuousOn γ (Ioi 0))(hη:ContinuousOn η (Ioi 0))
    (hγe:∀t>0,γ t∈exterior)(hηe:∀t>0,η t∈exterior)
    (hγq:Tendsto γ (𝓝[>] 0) (𝓝 q))(hηq:Tendsto η (𝓝[>] 0) (𝓝 q))
    (hγu:Tendsto ((ξ∘φ)∘γ) (𝓝[>] 0) (𝓝 u))
    (hηv:Tendsto ((ξ∘φ)∘η) (𝓝[>] 0) (𝓝 v)):u=v:=by
  have hMaps:MapsTo φ exterior Lᶜ:=fun z hz he=>A.phi_maps hz (hLK he)
  have hInj:InjOn ξ Lᶜ:=fun x hx y hy he=>by rw[←B.right x hx,he,B.right y hy]
  obtain ⟨M,hM⟩:=A.phi_bdd 2
  obtain ⟨N,hN⟩:=B.theta_bdd (M+1)
  exact actual_holomorphic_exterior_landing_unique (B.theta_diff.comp A.phi_diff hMaps)
    (hInj.comp A.phi_inj hMaps) ⟨N,fun z hz hzN=>hN _ (hMaps hz) (lt_of_le_of_lt (hM z hz hzN) (by linarith))⟩
    hq hγ hη hγe hηe hγq hηq hγu hηv

end GeneralMultibrot.ActualALNestedAccessUnique
