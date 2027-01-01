module

public import GeneralMultibrot.RayPullbackLanding
public import GeneralMultibrot.ActualParameterBoettcher
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! Actual degree-d secant multipliers and the ray-tail trapping argument
near a repelling periodic point, required for parameter-ray landing.
All estimates are on the genuine polynomials. -/

open Set Filter Topology Metric Complex Function
open scoped BigOperators

namespace GeneralMultibrot.RepellingRayStability

set_option maxHeartbeats 800000

/-- Exact finite-sum secant multiplier, including the diagonal. -/
def secant (d : ℕ) (c x y : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => secant d c x y n * ∑ j∈Finset.range d,
       orbitPoint d c x n ^ j * orbitPoint d c y n ^ (d-1-j)

theorem secant_sub_identity (d : ℕ) (c x y : ℂ) (n : ℕ) :
    orbitPoint d c x n - orbitPoint d c y n = (x-y)*secant d c x y n := by
  induction n with
  | zero => simp [secant]
  | succ n ih =>
      rw [orbitPoint_succ,orbitPoint_succ,add_sub_add_right_eq_sub,secant,← mul_assoc,← ih]
      rw [mul_comm]
      exact (geom_sum₂_mul _ _ d).symm

theorem secant_diagonal (d : ℕ) (c x : ℂ) (n : ℕ) :
    secant d c x x n = cycleMultiplier d c x n := by
  induction n with
  | zero => simp [secant]
  | succ n ih =>
      rw [secant,ih,cycleMultiplier_succ]
      by_cases hd : d=0
      · subst d; simp
      · have hs : ∑ j∈Finset.range d,
          orbitPoint d c x n^j*orbitPoint d c x n^(d-1-j) =
          (d:ℂ)*orbitPoint d c x n^(d-1) := by
          calc
            _ = ∑ _j∈Finset.range d, orbitPoint d c x n^(d-1) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [← pow_add]
              congr 1
              have := Finset.mem_range.mp hj
              omega
            _ = _ := by simp
        rw [hs,mul_comm]

theorem continuous_secant_joint (d n : ℕ) :
    Continuous (fun p : ℂ × ℂ × ℂ => secant d p.1 p.2.1 p.2.2 n) := by
  have hX : Continuous (fun p : ℂ × ℂ × ℂ => (p.1,p.2.1)) := by fun_prop
  have hY : Continuous (fun p : ℂ × ℂ × ℂ => (p.1,p.2.2)) := by fun_prop
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      simp only [secant]
      have hA := (continuous_orbitPoint_joint d n).comp hX
      have hB := (continuous_orbitPoint_joint d n).comp hY
      exact ih.mul (continuous_finsetSum _ fun j _ => (hA.pow j).mul (hB.pow _))

/-- Uniform local expansion near a repelling periodic point under genuine
small parameter perturbations. It follows from the exact polynomial
secant identity, so no inverse branch is assumed. -/
theorem uniform_repelling_expansion {d n : ℕ} {c₀ z₀ : ℂ}
    (hrep : 1<‖cycleMultiplier d c₀ z₀ n‖)
    {ψ : ℂ→ℂ} (hψ : ContinuousAt ψ c₀) (hψ0 : ψ c₀=z₀)
    (hper : ∀ᶠ c in 𝓝 c₀, orbitPoint d c (ψ c) n=ψ c) :
    ∃ L>1,∃ η>0,∃ δ>0,∀ c∈ball c₀ η,∀ z∈closedBall (ψ c) δ,
      L*‖z-ψ c‖ ≤ ‖orbitPoint d c z n-ψ c‖ := by
  let L := (1+‖cycleMultiplier d c₀ z₀ n‖)/2
  have hL : 1<L := by dsimp [L]; linarith
  have hL' : L < ‖cycleMultiplier d c₀ z₀ n‖ := by dsimp [L]; linarith
  have hcont := (continuous_secant_joint d n).norm
  have hnear : ∀ᶠ p in 𝓝 (c₀,z₀,z₀), L < ‖secant d p.1 p.2.1 p.2.2 n‖ :=
    hcont.continuousAt.eventually (lt_mem_nhds (by simpa [secant_diagonal] using hL'))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hnear
  have hψnear : ∀ᶠ c in 𝓝 c₀,ψ c∈ball z₀ (r/2) := by
    apply hψ.tendsto.eventually
    rw [hψ0]
    exact ball_mem_nhds _ (half_pos hr)
  obtain ⟨s,hs,hsmall⟩ := Metric.mem_nhds_iff.1 (hψnear.and hper)
  refine ⟨L,hL,min s (r/2),lt_min hs (half_pos hr),r/4,by positivity,fun c hc z hz => ?_⟩
  have hc1 : c∈ball c₀ s := mem_ball.2 ((mem_ball.1 hc).trans_le (min_le_left _ _))
  have hc2 : dist c c₀ < r/2 := (mem_ball.1 hc).trans_le (min_le_right _ _)
  obtain ⟨hψc,hfix⟩ := hsmall hc1
  have hψc' : dist (ψ c) z₀<r/2 := hψc
  have hzz : dist z z₀<r := by
    have h := dist_triangle z (ψ c) z₀
    have hz' := mem_closedBall.1 hz
    linarith
  have hp : (c,z,ψ c)∈ball (c₀,z₀,z₀) r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨by linarith, hzz,by linarith⟩
  have hS : L<‖secant d c z (ψ c) n‖ := hball hp
  have he := secant_sub_identity d c z (ψ c) n
  rw [hfix] at he
  rw [he,norm_mul,mul_comm L]
  exact mul_le_mul_of_nonneg_left hS.le (norm_nonneg _)

/-- General first-exit argument for a continuous ray in a real potential
interval. If the iterate expands distances at the boundary of a ball,
and a full fundamental segment already lies inside, then the entire
lower ray tail stays inside. -/
theorem lower_ray_tail_trapped {R : ℝ→ℂ} {p : ℂ} {g T q r : ℝ}
    (hq : 1<q) (hg : 0≤g) (hgT : g<T) (_hr : 0<r)
    (hcont : ContinuousOn R (Ioi g))
    (hsegment : ∀ t∈Icc T (q*T),‖R t-p‖<r)
    (hexpand : ∀ t∈Ioo g T, ‖R t-p‖=r → r<‖R (q*t)-p‖) :
    ∀ t∈Ioc g T,‖R t-p‖<r := by
  intro t ht
  by_contra! hout
  have hT : 0<T := hg.trans_lt hgT
  have hTinside := hsegment T ⟨le_rfl,by nlinarith⟩
  have htT : t<T := lt_of_le_of_ne ht.2 (fun h=>by rw [h] at hout; exact not_lt_of_ge hout hTinside)
  let U : ℝ→ℝ := fun t=>‖R t-p‖
  have hU : ContinuousOn U (Icc t T) :=
    ((hcont.mono (show Icc t T ⊆ Ioi g from fun s hs=>ht.1.trans_le hs.1)).sub continuousOn_const).norm
  have hconn : IsPreconnected (U '' Icc t T) :=
    isPreconnected_Icc.image _ hU
  have hrt : ∃ s∈Icc t T,U s=r := hconn.ordConnected.out
    (mem_image_of_mem U (right_mem_Icc.2 htT.le)) (mem_image_of_mem U (left_mem_Icc.2 htT.le))
    ⟨hTinside.le,hout⟩
  let A := {s∈Icc t T | U s=r}
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hU.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=r))) fun s hs=>hs.1
  obtain ⟨s,hs,hsmax⟩ := hAc.exists_isMaxOn hrt continuous_id.continuousOn
  have hsT : s<T := lt_of_le_of_ne hs.1.2 (fun e=>by
    have he := hs.2; rw [e] at he; exact hTinside.ne he)
  have hsg : g<s := ht.1.trans_le hs.1.1
  have hsq : s<q*s := by nlinarith [mul_pos (by linarith : 0<q-1) (hg.trans_lt hsg)]
  have hsqq : q*s≤q*T := mul_le_mul_of_nonneg_left hsT.le (by linarith)
  have hbad := hexpand s ⟨hsg,hsT⟩ hs.2
  by_cases hsqt : T≤q*s
  · exact not_lt_of_ge (hsegment (q*s) ⟨hsqt,hsqq⟩).le hbad
  · have hsqt' : q*s<T := lt_of_not_ge hsqt
    have hAq : q*s∈Icc t T := ⟨hs.1.1.trans hsq.le,hsqt'.le⟩
    have hnew : r∈U '' Icc (q*s) T := by
      have hcont' : ContinuousOn U (Icc (q*s) T) := hU.mono (Icc_subset_Icc_left hAq.1)
      exact (isPreconnected_Icc.image _ hcont').ordConnected.out
        (mem_image_of_mem U (right_mem_Icc.2 hsqt'.le))
        (mem_image_of_mem U (left_mem_Icc.2 hsqt'.le)) ⟨hTinside.le,hbad.le⟩
    obtain ⟨s',hs',he⟩ := hnew
    exact not_lt_of_ge (hsmax ⟨⟨hAq.1.trans hs'.1,hs'.2⟩,he⟩) (hsq.trans_le hs'.1)

end GeneralMultibrot.RepellingRayStability
