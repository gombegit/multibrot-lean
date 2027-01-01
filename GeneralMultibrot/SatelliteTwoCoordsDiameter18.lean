/- Degree-d uniform pullback diameter for the incoming coordinate (Section 18.8),
adapted from Kaarel Kurik, MLC/TwoCoords.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.SatelliteTwoCoordsVertexInput
public import GeneralMultibrot.SatelliteTwoCoordsInverseDiameter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.Passage
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg:CuspDegree]
/-- **Proposition 18.8** for the family: with an absolute `CΩ`, for `a ≥ aΩ`, `m' + 1/2 ≤ 2 cΩ a` and every component `V`
of `F_*^{-L}(Ω_a(m' + 1/2))` (given by a point `p` in it), `V` is conformally a half-plane and
`V ∩ F_*^{-L}(K_a(m'))` has hyperbolic diameter at most `CΩ (m' + 1)` in `V`. -/
theorem prop_18_8 (C : ℝ) (j₀ : ℕ) : ∃ CΩ : ℝ, 0 < CΩ ∧ ∀ (R : Root) (c : Comp), Loc R c C j₀ → Basins R → 0 < R.n →
    ∀ a m' L : ℕ, 2 * j₀ ≤ a → 32000 * C ≤ a → (m' : ℝ) + 1 / 2 ≤ 2 * cOm * a →
    ∀ p, R.F^[L] p ∈ Om (R.D 0) c a (m' + 1 / 2) →
      (∃ φ, Conf φ (connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p)) ∧
      ∀ z ∈ connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p,
      ∀ w ∈ connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p,
        ‖c.phi (R.F^[L] z) - a‖ ≤ m' → ‖c.phi (R.F^[L] w) - a‖ ≤ m' →
          hypDist (connectedComponentIn (R.F^[L] ⁻¹' Om (R.D 0) c a (m' + 1 / 2)) p) z w ≤ CΩ * (m' + 1) := by
  let D : ℝ := Deg.d
  have hD : 2≤D := by dsimp [D];exact_mod_cast Deg.hd
  let ρ : ℝ := D/(D+1)
  let η : ℝ := (D-1)/D
  have hρ : 0<ρ := by dsimp [ρ];positivity
  have hρ1 : ρ<1 := by dsimp [ρ];rw [div_lt_one (by positivity)];linarith
  have hη : 0≤η := by dsimp [η];exact div_nonneg (by linarith) (by linarith)
  have hη1 : η<1 := by dsimp [η];rw [div_lt_one (by linarith)];linarith
  obtain ⟨Cb,J,hCb,_,hball⟩ := ball_18_2 C j₀ (landingCost ρ)
  obtain ⟨CB, hCB⟩ := exists_nat_gt Cb
  have hl7 : 0 < interiorCost Deg.d η := interiorCost_pos Deg.hd hη hη1
  have hl2 : 0 < branchCost Deg.d := branchCost_pos Deg.hd
  refine ⟨COm Deg.d η CB, by unfold COm; positivity, fun R c Lo hB hn a m' L ha haC hma p hp => ?_⟩
  obtain ⟨Φ, hΦ, hI, hc⟩ := Lo.conj
  have hr : (0 : ℝ) < m' + 1 / 2 := by positivity
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := Lo.lemma_18_3a ha haC hr hma
  have ha0 : (0 : ℝ) < a := by linarith [cOm_pos, show (0:ℝ) < a from Lo.base.pos0 (by omega : j₀ ≤ a)]
  set Ω := Om (R.D 0) c a (m' + 1 / 2) with hΩ
  -- the polynomial
  set P := itP R.c (R.n - 1) with hP
  set Q := P.comp (Polynomial.X + Polynomial.C R.c) with hQ
  have hQe : ∀ w, Q.eval w = (f R.c)^[R.n - 1] (w + R.c) := fun w => by
    rw [hQ, Polynomial.eval_comp, hP, itP_eval]; simp
  have hFQ : ∀ z, R.F z = Q.eval (z ^ Deg.d) := fun z => by
    rw [hQe, Root.F]
    conv_lhs => rw [show R.n = (R.n - 1) + 1 by omega, Function.iterate_succ_apply]
    rfl
  have hQd : Q.natDegree ≠ 0 := by
    rw [hQ, Polynomial.natDegree_comp, hP, itP_natDegree, Polynomial.natDegree_X_add_C, mul_one]; exact pow_ne_zero _ (by have:=Deg.hd;omega)
  have hcrit : ∀ z, Q.derivative.eval (z ^ Deg.d) = 0 → ∀ i, R.F^[i + 1] z ∉ R.D 0 := by
    intro z hz m
    have h1 : P.derivative.eval (z ^ Deg.d + R.c) = 0 := by
      rw [hQ, Polynomial.derivative_comp] at hz
      simpa using hz
    obtain ⟨i, hi, h2⟩ := itP_crit _ _ _ h1
    exact D_compl hB hn (i := i + 1) (by omega) (by omega) (by rw [Function.iterate_succ_apply]; exact h2) m
  have hΦη : Φ (cay ((ρ:ℂ)*(η:ℂ)))=R.F 0 := by
    have he : cay ((ρ:ℂ)*(η:ℂ))=(Deg.d:ℂ)*I := by
      unfold cay
      dsimp [ρ,η,D]
      push_cast
      have hdC : (Deg.d:ℂ)≠0 := by exact_mod_cast (show Deg.d≠0 by have:=Deg.hd;omega)
      have hd1 : (Deg.d:ℂ)+1≠0 := by
        exact_mod_cast (show Deg.d+1≠0 by omega)
      field_simp [hdC,hd1]
      ring
    have hG : rootHalfPlaneModel Deg.d I=(Deg.d:ℂ)*I := by
      unfold rootHalfPlaneModel
      rw [sub_self,zero_pow (by have:=Deg.hd;omega : Deg.d≠0),add_zero,sub_zero]
      have hh:(I+I:ℂ)≠0 := by intro he;have h:=congrArg Complex.im he;simp at h
      field_simp [pow_ne_zero _ hh]
    rw [he,←hG,←hc I I_mem,hI]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := Lo.prop_18_2a
  have hma' : m' < a := by
    have := cOm_le
    have h1 : (m' : ℝ) < a := by nlinarith
    exact_mod_cast h1
  -- the Riemann map of `Ω`
  obtain ⟨g1, g2⟩ := inv_holo o1 (p3.mono o2) o4
  rw [o5] at g1 g2
  set g := Function.invFunOn c.phi Ω
  set r : ℝ := m' + 1 / 2 with hrd
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ x∈ball (0:ℂ) 1,(a:ℂ)+r*x∈ball (a:ℂ) r := fun x hx=>by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hx)
  have hψd : DifferentiableOn ℂ (fun x : ℂ => g (a + r * x)) (ball 0 1) := g2.comp (by fun_prop) hm
  have hgi : InjOn g (ball (a : ℂ) r) := fun x hx y hy h => by rw [← (g1 x hx).2, h, (g1 y hy).2]
  have hψi : InjOn (fun x : ℂ => g (a + r * x)) (ball 0 1) := by
    intro x hx y hy he
    exact mul_left_cancel₀ hrc (add_left_cancel (hgi (hm x hx) (hm y hy) he))
  have hψ := conf_of_disk hψd hψi
  have him : (fun x : ℂ => g (a + r * x)) '' ball 0 1 = Ω := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact (g1 _ (hm x hx)).1
    · intro hz
      have h1 : c.phi z ∈ ball (a : ℂ) r := o5 ▸ mem_image_of_mem _ hz
      refine ⟨(c.phi z - a) / r, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at h1
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]; exact h1
      · have e : (a : ℂ) + r * ((c.phi z - a) / r) = c.phi z := by field_simp; ring
        dsimp only
        rw [e]; exact o4 (g1 _ h1).1 hz (g1 _ h1).2
  rw [him] at hψ
  refine inverse_diameter Deg.hd hρ hρ1 hη hη1 Q hQd hFQ hΦ hI hΦη Lo.mapsD hcrit p4 p5 (CB:=CB) (fun w hw=>?_) hma' (Ω := Ω) ?_ ?_ hψ ?_ L hp
  · have hmρ : (ρ:ℂ)*w∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le]
      nlinarith [norm_nonneg w,mem_ball_zero_iff.1 hw]
    let ζ : ℍ := ⟨cay ((ρ:ℂ)*w),cay_mem hmρ⟩
    have hζ : dist ζ UpperHalfPlane.I≤landingCost ρ := by
      rw [dist_I,landingCost]
      change Real.log ((1+‖chi (cay ((ρ:ℂ)*w))‖)/(1-‖chi (cay ((ρ:ℂ)*w))‖))≤_
      rw [chi_cay hmρ,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le]
      have hw1:=mem_ball_zero_iff.1 hw
      have hnon:0≤ρ*‖w‖:=by positivity
      have hle:ρ*‖w‖≤ρ:=mul_le_of_le_one_right hρ.le hw1.le
      refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact ((hball R c Lo Φ hΦ hI hc ζ hζ).2.2.2).trans_lt hCB
  · rw [hΩ, Om, Lo.u_eq]
  · intro j hj
    rw [← Lo.u_eq]
    refine Lo.lemma_18_3b ha haC hr hma ?_
    have e : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
    rwa [e, Complex.norm_real] at hj
  · intro w hw
    have := (g1 _ (hm _ (chi_mem hw))).2
    simp only [Function.comp]
    rw [this, hrd]; push_cast; ring

/-! ## The vertex -/

end GeneralMultibrot.SatelliteTwoCoords
