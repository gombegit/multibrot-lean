/- Centers are dense AT the Multibrot boundary for every d≥2.
Use the already formalized Schottky bound on the true omitted
pair F_n(c)=-(criticalOrbit d c n)^d/c. No Montel hypothesis,
global hyperbolicity density or MLC. SOURCE ONLY. -/
module
public import GeneralMultibrot.ElementarySchottkyConsequences
public import GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
public import GeneralMultibrot.Fullness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
namespace GeneralMultibrot.ActualPrimitiveBoundaryCenterDensity
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_boundary_centers_dense {d:ℕ}(hd:2≤d){y:ℂ}
    (hy:y∈frontier (multibrotSet d)):
    y∈closure {c:ℂ|∃n:ℕ,0<n∧criticalOrbit d c n=0}:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).closure_eq ▸ hy.1
  have hy0:y≠0:=actual_boundary_model_parameter_nonzero hd hy
  by_contra hn
  have hNoN:(closure {c:ℂ|∃n:ℕ,0<n∧criticalOrbit d c n=0})ᶜ∈𝓝 y:=
    isClosed_closure.isOpen_compl.mem_nhds hn
  obtain ⟨ε,hε,hNo⟩:=Metric.mem_nhds_iff.1 hNoN
  let r:ℝ:=min ε ‖y‖/2
  have hr:0<r:=by dsimp[r];positivity
  have hrε:r≤ε:=by dsimp[r];linarith[min_le_left ε ‖y‖]
  have hry:r<‖y‖:=by dsimp[r];linarith[min_le_right ε ‖y‖,norm_pos_iff.2 hy0]
  have hNz:∀z∈ball y r,z≠0:=by
    intro z hz he
    subst z
    have he':‖y‖<r:=by simpa [mem_ball,dist_zero_left] using hz
    exact (not_lt_of_ge hry.le) he'
  have hNoCtr:∀z∈ball y r,∀n:ℕ,0<n→criticalOrbit d z n≠0:=by
    intro z hz n hn0 he
    exact hNo ((ball_subset_ball hrε) hz) (subset_closure ⟨n,hn0,he⟩)
  let F(n:ℕ)(z:ℂ):ℂ:=-(criticalOrbit d z n)^d/z
  have hF(n:ℕ):DifferentiableOn ℂ (F n) (ball y r):=
    ((differentiable_criticalOrbit d n).differentiableOn.pow d).neg.div
      differentiableOn_id hNz
  have hOmit(n:ℕ)(hn0:0<n):∀z∈ball y r,F n z≠0∧F n z≠1:=by
    intro z hz
    refine ⟨div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (hNoCtr z hz n hn0))) (hNz z hz),?_⟩
    intro he
    have hEq:-(criticalOrbit d z n)^d=z:=
      (div_eq_iff (hNz z hz)).1 he |>.trans (one_mul _)
    have hNext:criticalOrbit d z (n+1)=0:=by
      rw[criticalOrbit_succ]
      linear_combination -hEq
    exact hNoCtr z hz (n+1) (by omega) hNext
  let K:ℝ:=(2:ℝ)^d/‖y‖
  have hK(n:ℕ):‖F n y‖≤K:=by
    rw[show ‖F n y‖=‖criticalOrbit d y n‖^d/‖y‖ from by simp[F,norm_div,norm_neg,norm_pow]]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((mem_multibrotSet_iff hd).1 hyM n) _) (norm_nonneg _)
  obtain ⟨S,hSch⟩:=schottky.disk K
  have hBd(n:ℕ)(hn0:0<n)(z:ℂ)(hz:z∈ball y (r/2)):‖F n z‖≤S:=
    hSch (F n) y r hr (hF n) (hOmit n hn0) (hK n) z hz
  have hSub:ball y (r/2)⊆multibrotSet d:=by
    intro z hz
    have hzB:z∈ball y r:=(ball_subset_ball (by linarith)) hz
    have hz0:0<‖z‖:=norm_pos_iff.2 (hNz z hzB)
    apply (mem_multibrotSet_iff_bounded d z).2
    apply isBounded_iff_forall_norm_le.2
    refine ⟨max 1 (S*‖z‖),?_⟩
    rintro _ ⟨n,rfl⟩
    change ‖criticalOrbit d z n‖≤_
    by_cases hn0:n=0
    · subst n;rw[criticalOrbit_zero,norm_zero];exact zero_le_one.trans (le_max_left _ _)
    · have hn':0<n:=by omega
      have h:=hBd n hn' z hz
      have he:‖F n z‖=‖criticalOrbit d z n‖^d/‖z‖:=by simp[F,norm_div,norm_neg,norm_pow]
      rw[he] at h
      have hP:‖criticalOrbit d z n‖^d≤S*‖z‖:=(div_le_iff₀ hz0).1 h
      by_cases hSmall:‖criticalOrbit d z n‖≤1
      · exact hSmall.trans (le_max_left _ _)
      · have hBig:1≤‖criticalOrbit d z n‖:=le_of_lt (lt_of_not_ge hSmall)
        have hMono:‖criticalOrbit d z n‖≤‖criticalOrbit d z n‖^d:=by
          calc ‖criticalOrbit d z n‖=‖criticalOrbit d z n‖^1:=by simp
            _≤‖criticalOrbit d z n‖^d:=pow_le_pow_right₀ hBig (by omega)
        exact (hMono.trans hP).trans (le_max_right _ _)
  apply hy.2
  exact mem_interior.2 ⟨ball y (r/2),hSub,isOpen_ball,mem_ball_self (half_pos hr)⟩
end GeneralMultibrot.ActualPrimitiveBoundaryCenterDensity
