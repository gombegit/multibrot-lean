/- The physical Blaschke critical return selects an actual fixed prime end:
no Carathéodory homeomorphism of the parabolic boundary is needed. -/
module
public import GeneralMultibrot.SatelliteParabolicOrbitStep
public import GeneralMultibrot.SatelliteFiniteCluster
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped ComplexConjugate
open GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteParabolicDiskModel
set_option maxHeartbeats 1000000

theorem blaschke_boundary_limit {d:ℕ}(hd:2≤d){v χ:ℂ}(hv:‖v‖<1)(hχ:‖χ‖=1)
    (w:ℕ→ℂ)(hw:∀ j,‖w j‖<1)
    (hF:∀ j,w (j+1)=m (-v) (χ*w j^d))
    (hrad:Tendsto (fun j=>‖w j‖) atTop (𝓝 1))
    (hρ:Tendsto (fun j=>‖m (w j) (w (j+1))‖) atTop (𝓝 0)) :
    ∃ u:ℂ,‖u‖=1 ∧ m (-v) (χ*u^d)=u ∧ Tendsto w atTop (𝓝 u) := by
  let P:Polynomial ℂ:=C χ*X^d+C v-X-C (conj v*χ)*X^(d+1)
  have hcoeff:P.coeff 1 = -1:=by
    have hd1: d≠1:=by omega
    have hd1':d+1≠1:=by omega
    have h1d:1≠d:=by omega
    have h1d':1≠d+1:=by omega
    simp only [P,coeff_sub,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_X]; simp [hd1,hd1',h1d,h1d',show d≠0 by omega]
  have hP:P≠0:=by
    intro he
    rw [he,coeff_zero] at hcoeff
    exact (neg_ne_zero.mpr one_ne_zero) hcoeff.symm
  let K:=closedBall (0:ℂ) 1
  let S: Set ℂ:={u | ‖u‖=1 ∧ m (-v) (χ*u^d)=u}
  have hDen (z:ℂ)(hz:‖z‖≤1):1+conj v*(χ*z^d)≠0:=by
    intro he
    have hh:conj v*(χ*z^d)= -1:=eq_neg_of_add_eq_zero_right he
    have hnorm:‖conj v*(χ*z^d)‖<1:=by
      rw [norm_mul,norm_conj,norm_mul,hχ,one_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt hv
    rw [hh,norm_neg,norm_one] at hnorm
    exact (lt_irrefl _) hnorm
  have hS:S.Finite:= (Polynomial.finite_setOfPred_isRoot hP).subset (by
    intro u hu
    change ‖u‖=1 ∧ m (-v) (χ*u^d)=u at hu
    have he:=hu.2
    have hDen':1-conj (-v)*(χ*u^d)≠0:=by simpa using hDen u hu.1.le
    rw [m] at he
    have hh:χ*u^d+v=u*(1+conj v*(χ*u^d)):=by
      have hh:χ*u^d-(-v)=u*(1-conj (-v)*(χ*u^d)):=(div_eq_iff hDen').1 he
      simpa using hh
    change P.eval u=0
    simp [P]
    rw [pow_succ]
    linear_combination hh)
  have hstepNorm: Tendsto (fun j=>‖w (j+1)-w j‖) atTop (𝓝 0):=by
    have hbound (j:ℕ):‖w (j+1)-w j‖≤2*‖m (w j) (w (j+1))‖:=by
      let a:=w j
      let b:=w (j+1)
      have hDen:1-conj a*b≠0:=by
        intro he
        have hh:conj a*b=1:=by linear_combination -he
        have ht:‖conj a*b‖<1:=by
          rw [norm_mul,norm_conj]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hw (j+1)).le).trans_lt (hw j)
        rw [hh,norm_one] at ht
        exact (lt_irrefl _) ht
      have hdb:‖1-conj a*b‖≤2:=by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one,norm_mul,norm_conj]
        have hh:‖a‖*‖b‖≤1:=(mul_le_of_le_one_right (norm_nonneg _) (hw (j+1)).le).trans (hw j).le
        linarith
      change ‖b-a‖≤2*‖m a b‖
      have he:m a b*(1-conj a*b)=b-a:=div_mul_cancel₀ _ hDen
      rw [←he,norm_mul,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hdb (norm_nonneg _)
    refine squeeze_zero (fun _=>norm_nonneg _) hbound ?_
    simpa using hρ.const_mul 2
  have hstep:Tendsto (fun j=>dist (w (j+1)) (w j)) atTop (𝓝 0):=by
    simpa [dist_eq_norm] using hstepNorm
  have hmem:∀ j,w j∈K:=fun j=>mem_closedBall_zero_iff.2 (hw j).le
  have hCl:∀ z∈K,MapClusterPt z atTop w→z∈S:=by
    intro z hz hzC
    obtain ⟨s,hs,hsLim⟩:=hzC.tendsto_subseq
    have hrad':Tendsto (fun j=>‖w (s j)‖) atTop (𝓝 1):=hrad.comp hs.tendsto_atTop
    have hnorm:‖z‖=1:=tendsto_nhds_unique hsLim.norm hrad'
    have hB:ContinuousAt (fun x:ℂ=>m (-v) (χ*x^d)) z:=by
      unfold m
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simpa using hDen z hnorm.le
    have hlimB:Tendsto (fun j=>w (s j+1)) atTop (𝓝 (m (-v) (χ*z^d))):=by
      have he:=hB.tendsto.comp hsLim
      exact he.congr fun j=>(hF (s j)).symm
    have hstep':Tendsto (fun j=>w (s j+1)-w (s j)) atTop (𝓝 0):=by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hstepNorm.comp hs.tendsto_atTop
    have hlimit:Tendsto (fun j=>w (s j+1)) atTop (𝓝 z):=by
      simpa [Function.comp_def] using hstep'.add hsLim
    exact ⟨hnorm,tendsto_nhds_unique hlimB hlimit⟩
  obtain ⟨u,hu,hlim⟩:=finite_cluster_tendsto (isCompact_closedBall 0 1) hS w hmem hCl hstep
  exact ⟨u,hu.1,hu.2,hlim⟩
end GeneralMultibrot.SatelliteParabolicDiskModel
