module

public import GeneralMultibrot.CenterUniformExpansion
public import GeneralMultibrot.LevinUniqueCycle
public import GeneralMultibrot.ActualRegularDiskComponent

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CenterUniformExpansion GeneralMultibrot.PrimitiveLiftShrink
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRegularDiskComponent

namespace GeneralMultibrot.CenterExponentialExpansion

set_option maxHeartbeats 2000000

/-- A uniform expansion block gives exponential inverse derivative
shrink on every actual Julia point, with the block size independent
of the point and of the subsequent iterate. -/
theorem center_exponential_inverse_derivative {d : ℕ} (hd : 2≤d) (c : ℂ)
    (hFin : (range fun j=>criticalOrbit d c j).Finite)
    (hPO : ∀ j,1≤j→criticalOrbit d c j∈interior (filledJuliaSet d c)) :
    ∃ N : ℕ,0<N ∧ ∀ n≥N,∀ z∈frontier (filledJuliaSet d c),
      ‖cycleMultiplier d c z n‖⁻¹≤(1/2:ℝ)^(n/N) := by
  have hlarge := uniform_julia_expand hd c hFin hPO (by norm_num : 0<(1/2:ℝ))
  obtain ⟨N,hNx⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℕ)).and hlarge)
  have hNpos : 0<N := (hNx N le_rfl).1
  have hNder : ∀ n≥N,∀ z∈frontier (filledJuliaSet d c),‖cycleMultiplier d c z n‖⁻¹≤1/2 := by
    intro n hn z hz
    rw [← deriv_iterate_eq_cycleMultiplier]
    exact ((hNx n hn).2 z hz).le
  refine ⟨N,hNpos,?_⟩
  have hblocks : ∀ j l : ℕ,N≤l → ∀ z∈frontier (filledJuliaSet d c),
      ‖cycleMultiplier d c z (j*N+l)‖⁻¹≤(1/2:ℝ)^(j+1) := by
    intro j
    induction j with
    | zero=>
      intro l hl z hz
      simpa using hNder l hl z hz
    | succ j ih=>
      intro l hl z hz
      have he : (j+1)*N+l=N+(j*N+l) := by rw [Nat.add_mul]; simp; omega
      have hz' : orbitPoint d c z (j*N+l)∈frontier (filledJuliaSet d c) := by
        change z∈(criticalIter d c)^[j*N+l] ⁻¹' frontier (filledJuliaSet d c)
        rwa [iterate_preimage_frontier hd c]
      rw [he,cycleMultiplier_add,norm_mul,mul_inv_rev]
      calc
        _≤(1/2:ℝ)^(j+1)*(1/2:ℝ) := mul_le_mul (ih l hl z hz) (hNder N le_rfl _ hz')
          (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _=(1/2:ℝ)^(j+1+1) := (pow_succ _ _).symm
  intro n hn z hz
  have hdiv : 1≤n/N := (Nat.le_div_iff_mul_le hNpos).2 (by simpa using hn)
  have he : n=(n/N-1)*N+(N+n%N) := by
    have hh := Nat.mod_add_div n N
    have hmul : (n/N-1)*N+N=n/N*N := by
      simpa [Nat.add_mul] using congrArg (fun k : ℕ=>k*N) (Nat.sub_add_cancel hdiv)
    rw [Nat.mul_comm N] at hh
    omega
  have h := hblocks (n/N-1) (N+n%N) (by omega) z hz
  rwa [← he,Nat.sub_add_cancel hdiv] at h

/-- For every fixed center with finite postcritical orbit in the
interior, actual inverse components over a finite cover of the
Julia boundary shrink exponentially, uniformly over all components. -/
theorem center_exponential_disk_components {d : ℕ} (hd : 2≤d) (c : ℂ)
    (hFin : (range fun j=>criticalOrbit d c j).Finite)
    (hPO : ∀ j,1≤j→criticalOrbit d c j∈interior (filledJuliaSet d c)) :
    ∃ s : Finset ℂ, (↑s:Set ℂ)⊆frontier (filledJuliaSet d c) ∧ ∃ R : ℂ→ℝ,
      (∀ a∈s,0<R a) ∧
      frontier (filledJuliaSet d c)⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d) ∧
      ∃ N : ℕ,0<N ∧ ∃ D>0,∀ n : ℕ,∀ a∈s,∀ x,
        orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
        ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
          dist x y≤D*(1/2:ℝ)^(n/N) := by
  let J := frontier (filledJuliaSet d c)
  have hK := isCompact_filledJuliaSet hd c
  have hJ : IsCompact J := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  let P := criticalOrbit d c '' Ici 1
  have hP : P.Finite := hFin.subset (image_subset_range _ _)
  have hJP : J⊆Pᶜ := by
    rintro z hz ⟨j,hj,rfl⟩
    exact hz.2 (hPO j hj)
  obtain ⟨R,hR,hRP⟩ := hJ.exists_thickening_subset_open hP.isClosed.isOpen_compl hJP
  let q := (1/2:ℝ)^d
  have hq : 0<q := by dsimp [q]; positivity
  have hq2 : q≤1/2 := by
    calc
      (1/2:ℝ)^d≤(1/2:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _=1/2 := pow_one _
  let U := fun a : ℂ=>ball a (R*q)
  obtain ⟨s,hs,hcover⟩ := hJ.elim_nhds_subcover U (fun a _=>ball_mem_nhds a (mul_pos hR hq))
  obtain ⟨N,hN,hder⟩ := center_exponential_inverse_derivative hd c hFin hPO
  obtain ⟨B,hB⟩ := hJ.isBounded.exists_norm_le
  let M := max (2+‖c‖) (B+R)
  have hM : 0<M := by dsimp [M]; linarith [le_max_left (2+‖c‖) (B+R),norm_nonneg c]
  have hDpos : 0<2*M+2*growConst*R := by
    have hh := one_le_growConst
    positivity
  refine ⟨s,hs,fun _=>R,fun _ _=>hR,hcover,N,hN,2*M+2*growConst*R,hDpos,?_⟩
  intro n a ha x hx y hy
  have haJ : a∈J := hs a ha
  have hy' : orbitPoint d c y n∈U a := connectedComponentIn_subset ((fun z=>orbitPoint d c z n) ⁻¹' U a) x hy
  have hsmall : U a⊆ball a (R/2) := by
    apply ball_subset_ball
    nlinarith [mul_le_mul_of_nonneg_left hq2 hR.le]
  have hAvoid : ball a R⊆(criticalValueSet d c n)ᶜ := by
    intro w hw
    rw [mem_compl_iff,not_mem_criticalValueSet_iff]
    intro j hj _ he
    exact hRP (mem_thickening_iff.mpr ⟨a,haJ,hw⟩) ⟨j,by change 1≤j; omega,he.symm⟩
  by_cases hn : n<N
  · have hbound : ∀ z,orbitPoint d c z n∈U a→‖z‖≤M := by
      intro z hz
      apply backward_bound hd (c:=c) (N:=n) (le_max_left _ _)
      have hh := mem_ball_iff_norm.1 (ball_subset_ball (by nlinarith : R*q≤R) hz)
      have htri := norm_le_norm_sub_add (orbitPoint d c z n) a
      exact (htri.trans (by linarith [hB a haJ])).trans (le_max_right _ _)
    have hn0 : n/N=0 := Nat.div_eq_of_lt hn
    rw [hn0,pow_zero,mul_one,dist_eq_norm]
    exact (norm_sub_le x y).trans (by
      have hh := one_le_growConst
      nlinarith [hbound x hx,hbound y hy',mul_nonneg (show 0≤growConst by linarith) hR.le])
  · obtain ⟨G,hG,hGeq,hGx,hcomp⟩ := actual_regular_disk_component hd hR hAvoid (hsmall hx)
    have hG0 : G a∈J := by
      have hh := hGeq a (mem_ball_self hR)
      have hb : G a∈(criticalIter d c)^[n] ⁻¹' J := by change orbitPoint d c (G a) n∈J; rwa [hh]
      rw [show J=frontier (filledJuliaSet d c) from rfl,iterate_preimage_frontier hd c] at hb
      exact hb
    have hGnorm : ‖deriv G a‖≤(1/2:ℝ)^(n/N) := by
      have h := branch_derivative hG hGeq (mem_ball_self hR)
      rw [eq_inv_of_mul_eq_one_left h,norm_inv,deriv_iterate_eq_cycleMultiplier]
      exact hder n (le_of_not_gt hn) (G a) hG0
    have hGi : InjOn G (ball a R) := by intro u hu v hv he; rw [← hGeq u hu,← hGeq v hv,he]
    have hsub : U a⊆ball a R := hsmall.trans (ball_subset_ball (by linarith))
    have hyG : y∈G '' ball a R := by
      rw [← hcomp]
      exact connectedComponentIn_mono _ (preimage_mono hsub) hy
    obtain ⟨v,hv,rfl⟩ := hyG
    have hvU : v∈U a := by rwa [hGeq v hv] at hy'
    have hxx := branch_growth hR hG hGi (mem_ball.1 (hsmall hx)).le
    have hyy := branch_growth hR hG hGi (mem_ball.1 (hsmall hvU)).le
    rw [hGx] at hxx
    calc
      dist x (G v)≤dist x (G a)+dist (G a) (G v) := dist_triangle _ _ _
      _≤(2*growConst*R)*‖deriv G a‖ := by rw [dist_comm (G a) (G v)]; linarith [hxx.1,hyy.1]
      _≤(2*growConst*R)*(1/2:ℝ)^(n/N) := mul_le_mul_of_nonneg_left hGnorm (by have := one_le_growConst; positivity)
      _≤(2*M+2*growConst*R)*(1/2:ℝ)^(n/N) := by gcongr; linarith

end GeneralMultibrot.CenterExponentialExpansion
