/-
Private GeneralMultibrot research development.
Degree-neutral horoball geometry adapted from Kaarel Kurik MLC/DiskModel.lean,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
Actual distinct finite puncture ends of a common universal cover have
uniformly separated high cusp horoballs by the checked cusp uniformization.
-/
module
public import GeneralMultibrot.UnboundedActualCuspReturn
public import GeneralMultibrot.UnboundedPuncturedArea

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedActualCuspHoro
open UnboundedCuspTheory UnboundedActualCuspReturn UnboundedActualCuspPeriod UnboundedActualCuspCorrection
open UnboundedCenterGeometry (cay)
open GeneralMultibrot.CanonicalDeckStrip (sg sub_ne_of)
set_option maxHeartbeats 1500000

/-- **Disjoint horoballs**: the horoballs at `η`, `η'` of height `H` in the coordinates where the origin has the heights
`y`, `y'`. -/
theorem horo_ineq {η η' : ℂ} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) {y y' H : ℝ} (hy : 0 < y) (hy' : 0 < y') (hH : 0 < H)
    (hd : ∀ u : ℂ, ‖u‖ < 1 → ¬ (H * ‖η - u‖ ^ 2 < y * (1 - ‖u‖ ^ 2) ∧ H * ‖η' - u‖ ^ 2 < y' * (1 - ‖u‖ ^ 2))) :
    4 * (y * y') ≤ H ^ 2 * ‖η - η'‖ ^ 2 := by
  have key : ∀ (η : ℂ) (y : ℝ), ‖η‖ = 1 → 0 < y → ∀ u : ℂ, ‖u - (H / (H + y) : ℝ) * η‖ < y / (H + y) →
      ‖u‖ < 1 ∧ H * ‖η - u‖ ^ 2 < y * (1 - ‖u‖ ^ 2) := by
    intro η y hη hy u hu
    have hs : 0 < H + y := by linarith
    have h1 : ‖u - (H / (H + y) : ℝ) * η‖ ^ 2 < (y / (H + y)) ^ 2 := pow_lt_pow_left₀ hu (norm_nonneg _) two_ne_zero
    have h2 : ‖η‖ ^ 2 = 1 := by rw [hη]; norm_num
    have h3 : (H + y) * ‖u - (H / (H + y) : ℝ) * η‖ ^ 2 = H * ‖η - u‖ ^ 2 + y * ‖u‖ ^ 2 - H * y / (H + y) * ‖η‖ ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
      field_simp; ring
    rw [h2, mul_one] at h3
    have h4 : (H + y) * (y / (H + y)) ^ 2 + H * y / (H + y) = y := by field_simp; ring
    have h5 := mul_lt_mul_of_pos_left h1 hs
    have h6 : H * ‖η - u‖ ^ 2 < y * (1 - ‖u‖ ^ 2) := by nlinarith
    have h7 : 0 < y * (1 - ‖u‖ ^ 2) := lt_of_le_of_lt (by positivity) h6
    have h8 : 0 < 1 - ‖u‖ ^ 2 := pos_of_mul_pos_right h7 hy.le
    exact ⟨by nlinarith [norm_nonneg u], h6⟩
  have hs : 0 < H + y := by linarith
  have hs' : 0 < H + y' := by linarith
  have h1 : Disjoint (ball ((H / (H + y) : ℝ) * η) (y / (H + y))) (ball ((H / (H + y') : ℝ) * η') (y' / (H + y'))) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    obtain ⟨a, b⟩ := key η y hη hy u (by simpa [dist_eq_norm] using hu)
    exact hd u a ⟨b, (key η' y' hη' hy' u (by simpa [dist_eq_norm] using hu')).2⟩
  rw [disjoint_ball_ball_iff (by positivity) (by positivity), dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ‖(H / (H + y) : ℝ) * η - (H / (H + y') : ℝ) * η'‖ ^ 2 =
      (H / (H + y)) * (H / (H + y')) * ‖η - η'‖ ^ 2 + (H / (H + y)) ^ 2 * ‖η‖ ^ 2 + (H / (H + y')) ^ 2 * ‖η'‖ ^ 2
        - (H / (H + y)) * (H / (H + y')) * (‖η‖ ^ 2 + ‖η'‖ ^ 2) := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]; ring
  rw [h3, hη, hη'] at h2
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (H + y) * (H + y'))
  have h5 : ((y / (H + y) + y' / (H + y')) ^ 2 - ((H / (H + y)) ^ 2 + (H / (H + y')) ^ 2 - 2 * ((H / (H + y)) * (H / (H + y'))))) *
      ((H + y) * (H + y')) = 4 * (y * y') := by field_simp; ring
  have h6 : (H / (H + y)) * (H / (H + y')) * ‖η - η'‖ ^ 2 * ((H + y) * (H + y')) = H ^ 2 * ‖η - η'‖ ^ 2 := by field_simp
  nlinarith


/-- Height of a disk point in its actual normalized cusp chart. -/
lemma uncay_height {η : ℂ} (hη : ‖η‖=1) {y : ℝ} {u : ℂ} (hu : ‖u‖<1) :
    (uncay η y u).im=y*(1-‖u‖^2)/‖η-u‖^2 := by
  have h0 := sub_ne_of hη hu
  have h1 : sg η u = I * ((η + u) * conj (η - u)) / (normSq (η - u) : ℂ) := by
    rw [sg, normSq_eq_conj_mul_self]
    have : conj (η - u) ≠ 0 := (map_ne_zero _).2 h0
    field_simp; ring
  have h2 : ((η + u) * conj (η - u)).re = ‖η‖ ^ 2 - ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp; ring
  unfold uncay
  rw [h1,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    div_ofReal_im,mul_im,I_re,I_im,h2,hη,one_pow,zero_mul,one_mul,zero_add,←Complex.sq_norm]
  ring

/-- The genuine finite-puncture cusp horoballs at distinct marks of
the same based cover are uniformly disjoint above an absolute height. -/
theorem actual_horoball_spacing :
    ∃ C : ℝ,0<C ∧ ∀ (E : Set ℂ),E.Finite→E.Nontrivial→
    ∀ e∈E,∀ e'∈E,e≠e'→
    ∀ (P pe pe' : ℂ→ℂ),CuspChart E e pe→CuspChart E e' pe'→
    ∀ (η η' ξ ξ' : ℂ) (y y' : ℝ),
      ‖η‖=1→‖η'‖=1→‖ξ‖=1→‖ξ'‖=1→0<y→0<y'→
      (∀ z∈U,P (cay η y z)=pe (ξ*Complex.exp (K*z)))→
      (∀ z∈U,P (cay η' y' z)=pe' (ξ'*Complex.exp (K*z)))→
      y*y'≤C*‖η-η'‖^2 := by
  have hc := GeneralMultibrot.UnboundedPuncturedArea.actual_Uniformization
  have hu := u₀_pos hc
  have hlim : Tendsto (fun s : ℝ=>Real.exp (-(2*Real.pi*s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  obtain ⟨H,hH,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and (hlim.eventually_lt_const hu)).exists
  refine ⟨H^2,by positivity,fun E hE hEnt e he e' he' hne P pe pe' hpe hpe' η η' ξ ξ' y y' hη hη' hξ hξ' hy hy' hPhys hPhys'=>?_⟩
  have hd := lemma_2_1_b_disjoint hc hE hEnt he he' hne hpe hpe'
  have hBall : ∀ (z : ℂ),H<z.im→‖Complex.exp (K*z)‖<u₀ := by
    intro z hz
    rw [Complex.norm_exp]
    have heq : (K*z).re=-(2*Real.pi*z.im) := by simp [K,Complex.mul_re,Complex.mul_im]
    rw [heq]
    refine lt_trans (Real.exp_lt_exp.2 ?_) hsmall
    nlinarith [Real.pi_pos]
  have hDis : ∀ u : ℂ,‖u‖<1→¬(H*‖η-u‖^2<y*(1-‖u‖^2) ∧ H*‖η'-u‖^2<y'*(1-‖u‖^2)) := by
    intro u hu hBoth
    let z := uncay η y u
    let z' := uncay η' y' u
    have huB : u∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 hu
    have hz : z∈U := uncay_mem hη hy huB
    have hz' : z'∈U := uncay_mem hη' hy' huB
    have hyz : H<z.im := by
      unfold z
      rw [uncay_height hη hu,lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_of hη hu)))]
      exact hBoth.1
    have hyz' : H<z'.im := by
      unfold z'
      rw [uncay_height hη' hu,lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_of hη' hu)))]
      exact hBoth.2
    have hp : P u=pe (ξ*Complex.exp (K*z)) := by
      rw [←cay_uncay hη hy huB]
      exact hPhys z hz
    have hp' : P u=pe' (ξ'*Complex.exp (K*z')) := by
      rw [←cay_uncay hη' hy' huB]
      exact hPhys' z' hz'
    have hpMem : P u∈pe '' ball 0 u₀ := by
      refine ⟨ξ*Complex.exp (K*z),?_,hp.symm⟩
      rw [mem_ball_zero_iff,norm_mul,hξ,one_mul]
      exact hBall z hyz
    have hpMem' : P u∈pe' '' ball 0 u₀ := by
      refine ⟨ξ'*Complex.exp (K*z'),?_,hp'.symm⟩
      rw [mem_ball_zero_iff,norm_mul,hξ',one_mul]
      exact hBall z' hyz'
    exact Set.disjoint_left.1 hd hpMem hpMem'
  have hBound := horo_ineq hη hη' hy hy' hH hDis
  calc y*y' ≤ 4*(y*y') := by linarith [mul_pos hy hy']
    _ ≤ H^2*‖η-η'‖^2 := hBound

end GeneralMultibrot.UnboundedActualCuspHoro
