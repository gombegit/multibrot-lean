/- Private general-degree AL6.3 actual full marked physical real
ray transfer through a genuine arbitrary iterate f^[n], not only one
polynomial step. The original general-degree argument uses this on
the actual embedded small PL return, where all local holes are true
physical subsets and the relative iterate map is genuine. -/
module
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport
public import GeneralMultibrot.CanonicalActualIterateInverseOrdinaryMark
public import GeneralMultibrot.LittleReturnGeometry

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.LittleReturnGeometry
set_option maxHeartbeats 2500000

theorem actual_iterate_real_ray_marks_cover_iff {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d)
    {K K' Y Y' M M' : Set ℂ} {φ θ φ' θ' P Q T V : ℂ→ℂ}
    {h k : ℝ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair K' φ' θ')
    (hK : IsCompact K) (hK' : IsCompact K')
    (hKF : K⊆filledJuliaSet d c) (hK'F : K'⊆filledJuliaSet d c)
    (hY : Y⊆Kᶜ) (hY' : Y'⊆K'ᶜ)
    (hNear : ∃ O∈𝓝ˢ K,O\K⊆Y) (hNear' : ∃ O∈𝓝ˢ K',O\K'⊆Y')
    (hM : M=K∩((criticalIter d c)^[n])⁻¹' M') (hM' : M'⊆K')
    (A : AF Y (𝓝ˢ K) P h) (B : AF Y' (𝓝ˢ K') Q k)
    (R : ReflectedOrdinaryEnd θ P h) (R' : ReflectedOrdinaryEnd θ' Q k)
    (Tm : MapsTo T (S h) (S k)) (Vm : MapsTo V (S k) (S h))
    (Te : ∀ z∈S h,Q (T z)=((criticalIter d c)^[n]) (P z))
    (Ve : ∀ w∈S k,((criticalIter d c)^[n]) (P (V w))=Q w)
    {b : ℝ→ℝ}
    (Tlim : ∀ x :ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (Vlim : ∀ x :ℝ,Tendsto V (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ))) :
    ∀ x : ℝ,x∈actualRealRayMarks hd c M R↔b x∈actualRealRayMarks hd c M' R' := by
  have hdR : 0<(d:ℝ)^n := pow_pos (by exact_mod_cast (show 0<d by omega)) _
  let χ₀ := fun (p : ℂ × ℂ) => globalChi d hd p.1 p.2
  have hScale : Tendsto (fun t :ℝ=>t/(d:ℝ)^n) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [div_eq_mul_inv,mul_comm] using positive_scale_left_end (inv_pos.mpr hdR)
  intro x
  constructor
  · rintro ⟨u,p,hu,hp,hLand,hPhase⟩
    have hpK : p∈K := (hM ▸ hp).1
    have hp' : ((criticalIter d c)^[n]) p∈M' := (hM ▸ hp).2
    have hU : ‖u^(d^n)‖=1 := by simp [norm_pow,hu]
    have hf : Continuous ((criticalIter d c)^[n]) := return_continuous d c n
    have hLand' : Tendsto (rayPt χ₀ c (u^(d^n))) (𝓝[>] 0) (𝓝 (((criticalIter d c)^[n]) p)) := by
      refine ((hf.continuousAt.tendsto.comp hLand).comp hScale).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change ((criticalIter d c)^[n]) (rayPt χ₀ c u (t/(d:ℝ)^n))=rayPt χ₀ c (u^(d^n)) t
      rw [map_iterate_ray hd (globalChart d hd) hc hu (div_pos ht hdR) n,
        show (d:ℝ)^n*(t/(d:ℝ)^n)=t by field_simp]
    obtain ⟨q,hq,hqL⟩ := actual_global_landed_ray_ordinary_phase hd hc E' hK' hK'F hU (hM' hp') hLand'
    have hγY := actual_global_ray_eventually_in_collar hd hc hu hKF hpK hNear hLand
    have hPhase' : Tendsto (θ'∘((criticalIter d c)^[n])∘rayPt χ₀ c u) (𝓝[>] 0) (𝓝 q) := by
      refine (hqL.comp (positive_scale_left_end hdR)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change θ' (rayPt χ₀ c (u^(d^n)) ((d:ℝ)^n*t))=θ' (((criticalIter d c)^[n]) (rayPt χ₀ c u t))
      rw [map_iterate_ray hd (globalChart d hd) hc hu ht n]
    have hqEq := actual_ray_intrinsic_mark_cover_transport (Y':=Y') E E' hY A R R' Tm Te Tlim x hγY hPhase hPhase'
    exact ⟨u^(d^n),((criticalIter d c)^[n]) p,hU,hp',hLand',hqEq ▸ hqL⟩
  · rintro ⟨v,p,hv,hp,hLand,hPhase⟩
    have hγY := actual_global_ray_eventually_in_collar hd hc hv hK'F (hM' hp) hNear' hLand
    obtain ⟨u,z,hu,hPow,hz,hze,hzL,hzP⟩ := actual_iterate_inverse_global_ray_intrinsic_mark (n:=n)
      hd hc E E' hK hKF hY' A B R R' Vm Ve (Vlim x) hv hLand hγY hPhase
    have hzM : z∈M := by
      rw [hM]
      refine ⟨hz,?_⟩
      change ((criticalIter d c)^[n]) z∈M'
      rwa [hze]
    exact ⟨u,z,hu,hzM,hzL,hzP⟩

end GeneralMultibrot.CanonicalFullContinuum
