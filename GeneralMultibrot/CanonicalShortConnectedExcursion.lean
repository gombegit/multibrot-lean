/-
Private general-degree Multibrot. Uniform SMALL CONNECTED excursion
control for genuine ordinary exterior charts. This is the correct
non-LC replacement for uniform continuity of the inverse chart at
the filled boundary (which would be false). The circle energy bound
controls connected path pieces, not arbitrary close point pairs.
-/
module
public import GeneralMultibrot.CanonicalActualAccessLimit

@[expose] public section
open Set Filter Topology MeasureTheory Metric Complex Function Bornology
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- At any physical point of a compact full continuum, all sufficiently
short connected exterior pieces near that point have small ordinary
exterior diameter. No boundary continuity of θ is asserted. -/
theorem actual_small_connected_exterior_oscillation {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K) :
    ∀ ε>0,∃ δ>0,∀ S : Set ℂ,IsPreconnected S→S⊆Kᶜ∩ball p δ→
      ∀ x∈S,∀ y∈S,dist (θ x) (θ y)<ε := by
  let O := Kᶜ∩ball p 1
  have hO : IsOpen O := hK.isClosed.isOpen_compl.inter isOpen_ball
  obtain ⟨M,hM⟩ := E.theta_bdd (‖p‖+1)
  have hOb : IsBounded (θ '' O) := isBounded_closedBall.subset fun w hw=>by
    obtain ⟨z,hz,rfl⟩ := hw
    have hzR : ‖z‖<‖p‖+1 := by
      have h := norm_sub_norm_le z p
      have hz' := mem_ball.mp hz.2
      rw [dist_eq_norm] at hz'
      linarith
    exact mem_closedBall_zero_iff.mpr (hM z hz.1 hzR)
  have hθinj : InjOn θ Kᶜ := fun x hx y hy he=>by rw [←E.right _ hx,he,E.right _ hy]
  have hDir : ∫⁻ z in O,‖deriv θ z‖ₑ^2≠⊤ :=
    TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
      (fun z hz=>E.theta_diff.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds hz.1))
      hO.measurableSet.nullMeasurableSet (hθinj.mono inter_subset_left) hOb
  intro ε hε
  let a := ε/16
  have ha : 0<a := by dsimp [a];positivity
  obtain ⟨r,hr,hshort⟩ := TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top θ p hDir
    (c:=ENNReal.ofReal a) (by simpa using ha) one_pos
  have hnear := E.near hp (show 1<1+a by linarith)
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds p hr.1) hnear)
  refine ⟨δ,hδ,fun S hS hsub x hx y hy=>?_⟩
  have hSK : S⊆Kᶜ∩ball p r := fun z hz=>⟨(hsub hz).1,(hδV (hsub hz).2).1⟩
  have hxn : ‖θ x‖<1+a := (hδV (hsub hx).2).2 (hsub hx).1
  have hyn : ‖θ y‖<1+a := (hδV (hsub hy).2).2 (hsub hy).1
  have hxx : 1<‖θ x‖ := E.theta_maps (hsub hx).1
  have hyy : 1<‖θ y‖ := E.theta_maps (hsub hy).1
  have hcoord : ∀ L : ℂ→L[ℝ] ℝ,‖L‖≤1→|L (θ x)-L (θ y)|≤4*a := by
    intro L hL
    have h := connected_shadow_oscillation E hK hr.1 hr.2 hS hSK L hL hx hy
    have h' : ENNReal.ofReal |shadow L (θ x)-shadow L (θ y)|≤ENNReal.ofReal (2*a) := by
      calc _ ≤ 2*TauCeti.circleImageLength θ O p r := h
        _ ≤ 2*ENNReal.ofReal a := mul_le_mul' le_rfl hshort.le
        _ = ENNReal.ofReal (2*a) := by rw [ENNReal.ofReal_mul (by norm_num)];norm_num
    have hs := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤2*a)).mp h'
    have hxS := shadow_abs_le_one L hL hxx
    have hyS := shadow_abs_le_one L hL hyy
    have hxe : L (θ x)=shadow L (θ x)*‖θ x‖ := by
      rw [shadow,div_mul_cancel₀ _ (ne_of_gt (one_pos.trans hxx))]
    have hye : L (θ y)=shadow L (θ y)*‖θ y‖ := by
      rw [shadow,div_mul_cancel₀ _ (ne_of_gt (one_pos.trans hyy))]
    calc |L (θ x)-L (θ y)| =
        |(shadow L (θ x)-shadow L (θ y))+
          (shadow L (θ x)*(‖θ x‖-1)-shadow L (θ y)*(‖θ y‖-1))| := by rw [hxe,hye];ring_nf
      _ ≤ |shadow L (θ x)-shadow L (θ y)|+
          (|shadow L (θ x)*(‖θ x‖-1)|+|shadow L (θ y)*(‖θ y‖-1)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ 4*a := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxx.le),abs_of_nonneg (sub_nonneg.mpr hyy.le)]
        have hx' := mul_le_mul_of_nonneg_right hxS (sub_nonneg.mpr hxx.le)
        have hy' := mul_le_mul_of_nonneg_right hyS (sub_nonneg.mpr hyy.le)
        linarith
  have hRe := hcoord Complex.reCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simpa using abs_re_le_norm z))
  have hIm := hcoord Complex.imCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simpa using abs_im_le_norm z))
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [sub_re,sub_im]
  dsimp [a] at hRe hIm
  change |(θ x).re-(θ y).re|+|(θ x).im-(θ y).im|<ε
  linarith

/-- Compactness makes the preceding control uniform over all physical
contact points of the one actual compact hole. This permits arbitrary
infinitely many excursions; no choice of a special finite point set. -/
theorem actual_uniform_small_connected_exterior_oscillation {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) :
    ∀ ε>0,∃ δ>0,∀ p∈K,∀ S : Set ℂ,IsPreconnected S→S⊆Kᶜ∩ball p δ→
      ∀ x∈S,∀ y∈S,dist (θ x) (θ y)<ε := by
  intro ε hε
  classical
  by_cases hn : K.Nonempty
  · choose r hr hOsc using fun p : K=>actual_small_connected_exterior_oscillation E hK p.2 ε hε
    have hCov : K⊆⋃ p : K,ball (p:ℂ) (r p/2) := fun p hp=>mem_iUnion.mpr
      ⟨⟨p,hp⟩,mem_ball_self (half_pos (hr ⟨p,hp⟩))⟩
    obtain ⟨D,hD⟩ := hK.elim_finite_subcover (fun p : K=>ball (p:ℂ) (r p/2))
      (fun _=>isOpen_ball) hCov
    have hDn : D.Nonempty := by
      obtain ⟨p,hp⟩ := hn
      obtain ⟨q,hq,hqp⟩ := mem_iUnion₂.mp (hD hp)
      exact ⟨q,hq⟩
    obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image D r hDn
    let δ := r u/2
    refine ⟨δ,half_pos (hr u),fun p hp S hS hSub x hx y hy=>?_⟩
    obtain ⟨q,hq,hqp⟩ := mem_iUnion₂.mp (hD hp)
    have hδq : δ≤r q/2 := by dsimp [δ];linarith [hmin q hq]
    apply hOsc q S hS ?_ x hx y hy
    intro z hz
    refine ⟨(hSub hz).1,mem_ball.mpr ?_⟩
    have h₁ := mem_ball.mp (hSub hz).2
    have h₂ := mem_ball.mp hqp
    linarith [dist_triangle z p (q:ℂ)]
  · exact ⟨1,one_pos,fun p hp=>False.elim (hn ⟨p,hp⟩)⟩

end GeneralMultibrot.CanonicalFullContinuum
