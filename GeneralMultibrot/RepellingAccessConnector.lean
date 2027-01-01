module

public import GeneralMultibrot.RepellingAccessFat
public import GeneralMultibrot.RepellingAccessAngular

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- Compactness furnishes two marked passage points at distinct inverse
times, with a straight segment lying in the exterior and in the inverse
return disk. -/
theorem AccessPassages.close_fat_pair {d n : ℕ} {χ : ℂ × ℂ → ℂ}
    {c x w : ℂ} {g : ℂ→ℂ} {r B : ℝ} {u : ℕ→ℂ} {s τ : ℕ→ℝ}
    (A : AccessPassages (d:=d) n χ c x w g r B u s τ)
    {η : ℝ} (hη : 0<η)
    (hfat : ∀ N,∃ j≥N,∃ t∈Icc (s j) (τ j),
      η ≤ infDist (logRay χ c (u j) (t:ℂ)) (filledJuliaSet d c)) :
    ∃ i p : ℕ,0<p ∧ ∃ t∈Icc (s i) (τ i),∃ t'∈Icc (s (i+p)) (τ (i+p)),
      ‖logRay χ c (u i) (t:ℂ)-logRay χ c (u (i+p)) (t':ℂ)‖<η ∧
      η ≤ infDist (logRay χ c (u (i+p)) (t':ℂ)) (filledJuliaSet d c) := by
  choose j hj T hT hTη using hfat
  obtain ⟨q, -, σ, hσ, hq⟩ := (isCompact_closedBall x r).tendsto_subseq
    (x:=fun N=>logRay χ c (u (j N)) (T N:ℂ)) fun N=>A.inside _ _ (hT N)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hq (η/2) (by positivity)
  let M := max N (j (σ N)+1)
  have h1 : j (σ N)+1≤j (σ M) := ((le_max_right _ _).trans hσ.le_apply).trans (hj (σ M))
  have h2 := hN N le_rfl
  have h3 := hN M (le_max_left _ _)
  have he : j (σ N)+(j (σ M)-j (σ N))=j (σ M) := by omega
  refine ⟨j (σ N),j (σ M)-j (σ N),by omega,T (σ N),hT _,T (σ M),by rw [he]; exact hT _,?_ ,by rw [he]; exact hTη _⟩
  rw [he,← dist_eq_norm]
  calc
    _ ≤ _ := dist_triangle_right _ _ q
    _ < η := by simp only [Function.comp_apply] at h2 h3; linarith

/-- Consecutive passage lifts preserve marked ray subintervals under any
number of inverse returns. -/
theorem AccessPassages.iterate_lift {d n : ℕ} {χ : ℂ × ℂ → ℂ}
    {c x w : ℂ} {g : ℂ→ℂ} {r B : ℝ} {u : ℕ→ℂ} {s τ : ℕ→ℝ}
    (A : AccessPassages (d:=d) n χ c x w g r B u s τ)
    {i : ℕ} {t : ℝ} (ht : t∈Icc (s i) (τ i)) (p : ℕ) :
    t-(p:ℝ)*((n:ℝ)*Real.log d)∈Icc (s (i+p)) (τ (i+p)) ∧
      logRay χ c (u (i+p)) ((t-(p:ℝ)*((n:ℝ)*Real.log d):ℝ):ℂ)
        =g^[p] (logRay χ c (u i) (t:ℂ)) := by
  induction p with
  | zero=>simpa using ht
  | succ p ih=>
    have hstep := A.lift_step (i+p) _ ih.1
    have hτ := A.exit_step (i+p)
    have hs := A.time_step (i+p)
    have he : t-((p+1:ℕ):ℝ)*((n:ℝ)*Real.log d)
        =t-(p:ℝ)*((n:ℝ)*Real.log d)-(n:ℝ)*Real.log d := by push_cast; ring
    rw [he,← Nat.add_assoc]
    refine ⟨⟨by rw [hs]; linarith [ih.1.1],by linarith [ih.1.2]⟩,?_⟩
    rw [hstep,ih.2,Function.iterate_succ_apply']

/-- A local exterior disk admits a continuous unwrapped true Böttcher
logarithm, with positive real part. -/
theorem exists_exterior_log {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c q : ℂ} (hc : c∈multibrotSet d)
    {η : ℝ} (hη : 0<η)
    (hG : ∀ z∈ball q η,0<greenPotential d c z) :
    ∃ L : ℂ→ℂ,ContinuousOn L (ball q η) ∧
      ∀ z∈ball q η,0<(L z).re ∧ χ (c,Complex.exp (L z))=z := by
  have hdom : ∀ z∈ball q η,(c,z)∈dynamicalDomain d := by
    intro z hz
    change greenPotential d c 0<greenPotential d c z
    rw [greenPotential_zero_of_mem hd hc]
    exact hG z hz
  have hcont : ContinuousOn (fun z=>φ (c,z)) (ball q η) :=
    C.phi_cont.comp (by fun_prop : Continuous (fun z : ℂ=>(c,z))).continuousOn hdom
  let : ContractibleSpace (ball q η) := (convex_ball q η).contractibleSpace ⟨q,mem_ball_self hη⟩
  have hsc : IsSimplyConnected (ball q η) := inferInstanceAs (SimplyConnectedSpace (ball q η))
  have hne : (0:ℂ)∉(fun z=>φ (c,z)) '' ball q η := by
    rintro ⟨z,hz,he⟩
    change φ (c,z)=0 at he
    have hh := C.phi_norm _ (hdom z hz)
    rw [he,norm_zero] at hh
    exact (Real.exp_pos _).ne' hh.symm
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hcont hne
  refine ⟨L,hL,fun z hz=>?_⟩
  have hp := he hz
  change Complex.exp (L z)=φ (c,z) at hp
  have hn := C.phi_norm _ (hdom z hz)
  rw [← hp,norm_exp,Real.exp_eq_exp] at hn
  exact ⟨hn ▸ hG z hz,by rw [hp]; exact C.chi_phi _ (hdom z hz)⟩

end GeneralMultibrot.RepellingAccessibility
