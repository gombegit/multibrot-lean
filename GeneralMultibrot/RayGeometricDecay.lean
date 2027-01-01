module

public import GeneralMultibrot.FiniteCoverExponentialShrink

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.RayGeometricDecay

set_option maxHeartbeats 1000000

/-- A blockwise geometric bound is dominated by an ordinary geometric
bound, with ratio fixed by the block size. -/
theorem geometric_block_bound {N : ℕ} (hN : 0<N) :
    ∃ r : ℝ,0<r ∧ r<1 ∧ ∀ n : ℕ,(1/2:ℝ)^(n/N)≤2*r^n := by
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  let r := (1/2:ℝ)^(1/(N:ℝ))
  have hr : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨r,hr,hr1,fun n=>?_⟩
  have hmod := Nat.mod_lt n hN
  have he := Nat.mod_add_div n N
  have hmodR : (n%N:ℕ)<N := hmod
  have hmodR' : (↑(n%N):ℝ)<(N:ℝ) := by exact_mod_cast hmodR
  have heR : (↑(n%N):ℝ)+(N:ℝ)*(↑(n/N):ℝ)=n := by exact_mod_cast he
  have hdiv : (n:ℝ)/(N:ℝ)-1≤↑(n/N) := by
    have hle : (n:ℝ)≤(↑(n/N):ℝ)*(N:ℝ)+(N:ℝ) := by nlinarith
    have hle' : (n:ℝ)/(N:ℝ)≤(↑(n/N):ℝ)+1 := (div_le_iff₀ hNR).2 (by nlinarith)
    linarith
  calc
    _ = (1/2:ℝ)^(↑(n/N):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (1/2:ℝ)^((n:ℝ)/N-1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv
    _ = 2*r^n := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<1/2),Real.rpow_one,
        show (n:ℝ)/N=(1/(N:ℝ))*(n:ℝ) by ring,Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),
        Real.rpow_natCast]
      dsimp [r]
      ring

/-- The consecutive multiplicative height bands exhaust all positive
heights below t. Large-band indices can be forced uniformly by taking
the height below the corresponding fixed endpoint. -/
theorem exists_height_band {q t h : ℝ} (hq : 1<q) (ht : 0<t) (hh : 0<h) (hht : h≤t) :
    ∃ n : ℕ,t/q^n≤h ∧ h≤q*t/q^n := by
  have hlim : Tendsto (fun n : ℕ=>t/q^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hq)
  have hex : ∃ n : ℕ,t/q^n≤h := by
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hh)).exists
    exact ⟨n,hn.le⟩
  let n := Nat.find hex
  have hn : t/q^n≤h := Nat.find_spec hex
  refine ⟨n,hn,?_⟩
  by_cases h0 : n=0
  · rw [h0,pow_zero,div_one]
    exact hht.trans (by nlinarith)
  · have hn1 : n-1<n := by omega
    have hprev : h<t/q^(n-1) := lt_of_not_ge (Nat.find_min hex hn1)
    have he : q*t/q^n=t/q^(n-1) := by
      rw [show n=(n-1)+1 by omega,pow_succ]
      field_simp
      simp
    rw [he]
    exact hprev.le

theorem height_band_index_large {q t h : ℝ} (hq : 1<q) {n M : ℕ}
    (hband : t/q^n≤h) (hh : h<t/q^M) (ht : 0<t) : M<n := by
  by_contra! hn
  have hpow : q^n≤q^M := pow_le_pow_right₀ hq.le hn
  have hpos : 0<q^n := pow_pos (zero_lt_one.trans hq) _
  have ht' : t/q^M≤t/q^n := div_le_div_of_nonneg_left ht.le hpos hpow
  exact not_lt_of_ge (ht'.trans hband) hh

end GeneralMultibrot.RayGeometricDecay
