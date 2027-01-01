/-
Private general-degree Multibrot. Actual fine ordinary circular
crosscut around a genuine fan cusp mark, mapped into the actual old
ordinary fan-avoidance cap.  The short-circle finite Dirichlet
argument uses a true physical cusp-ray approach, not an assumption
of local connectivity or full boundary extension. This supplies the
physical small crossing from periodic adjacent side to fan adjacent
side in AL6.3.
-/
module
public import GeneralMultibrot.CanonicalAccessInverseUniqueness
public import GeneralMultibrot.CanonicalActualDynamicalFan

@[expose] public section
open Set Filter Topology MeasureTheory Metric Complex Function Bornology
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- Any prescribed sufficiently small neighborhood radius at the
fine unit-circle mark contains a genuine interior circular
crosscut whose entire actual physical image lies in the true
coarse fan-cap avoidance domain. The coarse chart composite has
finite actual circle-image length at the selected crosscut. -/
theorem actual_fan_hop_short_crosscut {K A : Set ℂ} {φ θ ψ ξ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair A ψ ξ) (hKA : K⊆A)
    {q Q : ℂ} (hq : ‖q‖=1) (hQ : ‖Q‖=1)
    {α : ℝ→ℂ} (hα : ContinuousOn α (Ioi 0)) (hαE : ∀ t>0,α t∈exterior)
    (hαQ : Tendsto α (𝓝[>] (0:ℝ)) (𝓝 Q))
    (hαq : Tendsto (θ∘ψ∘α) (𝓝[>] (0:ℝ)) (𝓝 q))
    {D : Set ℂ} {δ : ℝ} (hδ : 0<δ)
    (hD : φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D)
    {R : ℝ} (hR : 0<R) :
    ∃ r∈Ioo 0 R,r<1/2 ∧
      TauCeti.circleImageLength (fun z=>θ (ψ z⁻¹))
        (ball (0:ℂ) 1∩{z:ℂ|1/2<‖z‖}) Q⁻¹ r<ENNReal.ofReal (δ/2) ∧
      ∀ z∈ball (0:ℂ) 1∩sphere Q⁻¹ r,ψ z⁻¹∈D := by
  let O : Set ℂ := ball 0 1∩{z:ℂ|1/2<‖z‖}
  let f : ℂ→ℂ := fun z=>θ (ψ z⁻¹)
  have hO : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hinv : MapsTo Inv.inv O exterior := by
    intro z hz
    have hn := mem_ball_zero_iff.mp hz.1
    change 1<‖z⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (by linarith [show 1/2<‖z‖ from hz.2] : 0<‖z‖)).mpr hn
  have hψ : MapsTo (fun z=>ψ z⁻¹) O Kᶜ := fun z hz he=>E'.phi_maps (hinv hz) (hKA he)
  have hd : DifferentiableOn ℂ f O := E.theta_diff.comp
    (E'.phi_diff.comp (differentiableOn_id.inv fun z hz=>norm_pos_iff.mp
      (by linarith [show 1/2<‖z‖ from hz.2] : 0<‖z‖)) hinv) hψ
  have hθi : InjOn θ Kᶜ := fun x hx y hy he=>by rw [←E.right _ hx,he,E.right _ hy]
  have hi : InjOn f O := by
    intro z hz w hw he
    exact inv_injective (E'.phi_inj (hinv hz) (hinv hw) (hθi (hψ hz) (hψ hw) he))
  obtain ⟨M,hM⟩ := E'.phi_bdd 2
  obtain ⟨L,hL⟩ := E.theta_bdd (M+1)
  have hb : IsBounded (f '' O) := isBounded_closedBall.subset fun w hw=>by
    obtain ⟨z,hz,rfl⟩ := hw
    have hn : ‖z⁻¹‖<2 := by
      have hzN : 1/2<‖z‖ := hz.2
      rw [norm_inv]
      have he := (inv_lt_inv₀ (by linarith : 0<‖z‖) (by norm_num : 0<(1/2:ℝ))).2 hzN
      norm_num at he ⊢
      exact he
    exact mem_closedBall_zero_iff.mpr (hL _ (hψ hz) (lt_of_le_of_lt (hM _ (hinv hz) hn) (by linarith)))
  have hfin := TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
    (fun z hz=>hd.differentiableAt (hO.mem_nhds hz)) hO.measurableSet.nullMeasurableSet hi hb
  let β : ℝ→ℂ := fun t=>(α t)⁻¹
  have hαne : ∀ t>0,α t≠0 := fun t ht=>norm_pos_iff.mp (one_pos.trans (hαE _ ht))
  have hβc : ContinuousOn β (Ioi 0) := hα.inv₀ hαne
  have hβD : ∀ t>0,β t∈ball (0:ℂ) 1 := fun t ht=>by
    rw [mem_ball_zero_iff,show β t=(α t)⁻¹ from rfl,norm_inv]
    exact inv_lt_one_of_one_lt₀ (hαE _ ht)
  have hQne : Q≠0 := norm_pos_iff.mp (hQ.symm ▸ one_pos)
  have hβQ : Tendsto β (𝓝[>] (0:ℝ)) (𝓝 Q⁻¹) := hαQ.inv₀ hQne
  have hβq : Tendsto (f∘β) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    simpa [f,β,Function.comp_def] using hαq
  obtain ⟨T,hT,hTsmall⟩ : ∃ T>0,∀ t∈Ioc 0 T,dist (f (β t)) q<δ/2 := by
    obtain ⟨ε,hε,hεq⟩ := Metric.tendsto_nhdsWithin_nhds.mp hβq (δ/2) (half_pos hδ)
    let T := ε/2
    refine ⟨T,half_pos hε,fun t ht=>hεq ht.1 ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  have hQi : ‖Q⁻¹‖=1 := by rw [norm_inv,hQ,inv_one]
  have hne : β T≠Q⁻¹ := fun he=>by
    have hh := mem_ball_zero_iff.mp (hβD T hT)
    rw [he,hQi] at hh
    exact (lt_irrefl _) hh
  let B := min R (min (1/2) (dist (β T) Q⁻¹))
  have hB : 0<B := lt_min hR (lt_min (by norm_num) (dist_pos.mpr hne))
  obtain ⟨r,hr,hshort⟩ := TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top f Q⁻¹ hfin
    (c:=ENNReal.ofReal (δ/2)) (by simpa using half_pos hδ) hB
  have hrR : r<R := hr.2.trans_le (min_le_left _ _)
  have hrHalf : r<1/2 := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrβ : r<dist (β T) Q⁻¹ := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcut : ball (0:ℂ) 1∩sphere Q⁻¹ r⊆O := by
    intro z hz
    refine ⟨hz.1,?_⟩
    have h := norm_sub_norm_le Q⁻¹ z
    have he := mem_sphere.mp hz.2
    rw [dist_comm,dist_eq_norm] at he
    rw [hQi,he] at h
    change 1/2<‖z‖
    linarith
  obtain ⟨s,hs,hsr⟩ := approach_hits_all_small_circles hβc hβQ hT hne hr.1 hrβ
  have hs' : β s∈ball (0:ℂ) 1∩sphere Q⁻¹ r := ⟨hβD _ hs.1,hsr⟩
  refine ⟨r,⟨hr.1,hrR⟩,hrHalf,hshort,?_⟩
  intro z hz
  have hChord := local_crosscut_chord hO hd hr.1 hcut hz hs'
  have hdist : dist (f z) (f (β s))<δ/2 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp (hChord.trans_lt hshort)
  have hNear : f z∈ball q δ := mem_ball.mpr (by linarith [dist_triangle (f z) (f (β s)) q,hTsmall s hs])
  have hEx : f z∈exterior := E.theta_maps (hψ (hcut hz))
  have hEq : φ (f z)=ψ z⁻¹ := E.right _ (hψ (hcut hz))
  rw [←hEq]
  apply hD
  exact ⟨f z,⟨hNear,fun he=>not_lt_of_ge (mem_closedBall_zero_iff.mp he) hEx⟩,rfl⟩

end GeneralMultibrot.CanonicalFullContinuum
