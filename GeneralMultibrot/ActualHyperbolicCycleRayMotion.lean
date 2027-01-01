/- Genuine holomorphic motion of marked hyperbolic component cycles and
all exterior rays along the actual multiplier disk. -/
module
public import GeneralMultibrot.ActualOrbitHighRayMotion
public import GeneralMultibrot.UnboundedCenterOmission
public import GeneralMultibrot.ActualMotionRadialChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualMarkedMotionFamily
open GeneralMultibrot.UnboundedCenterOmission
namespace GeneralMultibrot.ActualOrbitHighRayMotion
set_option maxHeartbeats 1700000

/-- Genuine marked functions, not necessarily the moving critical orbit
during a noncentral hyperbolic deformation. -/
theorem actual_marked_high_ray_motion {d:ℕ}(hd:2≤d)
    {c:ℂ→ℂ}(hc:DifferentiableOn ℂ c (ball 0 1))
    (N:ℕ)(h:ℝ)(orb:ℕ→ℂ→ℂ)
    (hOrbDiff:∀i<N,DifferentiableOn ℂ (orb i) (ball 0 1))
    (hDistinct:∀μ∈ball (0:ℂ) 1,InjOn (fun i:ℕ=>orb i μ) (Iio N))
    (hOrbSmall:∀μ∈ball (0:ℂ) 1,∀i<N,greenPotential d (c μ) (orb i μ)≤h)
    (hCrit:∀μ∈ball (0:ℂ) 1,greenPotential d (c μ) 0≤h):
    ∃ M:GeneralMultibrot.Slod.Motion,
      (∀ μ∈ball (0:ℂ) 1,∀ i<N,M.H μ (orb i 0)=orb i μ)∧
      ∀ μ∈ball (0:ℂ) 1,∀ ζ:ℂ,h<ζ.re→
        M.H μ (logRay d hd (c 0) ζ)=logRay d hd (c μ) ζ:=by
  let U:=ball (0:ℂ) 1
  let ray:=fun ζ:ℂ=>fun μ=>logRay d hd (c μ) ζ
  let T:Set (ℂ→ℂ):=(orb '' Iio N) ∪ (ray '' {ζ|h<ζ.re})
  have hRayDom:∀ μ∈U,∀ ζ:ℂ,h<ζ.re → greenPotential d (c μ) 0<ζ.re:=
    fun μ hμ ζ hζ=>(hCrit μ hμ).trans_lt hζ
  have hDiff:∀ f∈T,DifferentiableOn ℂ f U:=by
    intro f hf
    rcases hf with ⟨i,hi,rfl⟩|⟨ζ,hζ,rfl⟩
    · exact hOrbDiff i hi
    · exact logRay_differentiableOn hd isOpen_ball hc (differentiableOn_const ζ) (fun μ hμ=>hRayDom μ hμ ζ hζ)
  have hInj:∀ f∈T,∀ g∈T,∀ μ∈U,f μ=g μ→f=g:=by
    intro f hf g hg μ hμ he
    rcases hf with ⟨i,hi,rfl⟩|⟨ζ,hζ,rfl⟩ <;> rcases hg with ⟨j,hj,rfl⟩|⟨ζ',hζ',rfl⟩
    · have hij:=hDistinct μ hμ hi hj he
      rw [hij]
    · have h1:=hOrbSmall μ hμ i hi
      have h2:=logRay_potential hd (hRayDom μ hμ ζ' hζ')
      change orb i μ=logRay d hd (c μ) ζ' at he
      rw [he,h2] at h1
      exact (not_le_of_gt hζ' h1).elim
    · have h1:=hOrbSmall μ hμ j hj
      have h2:=logRay_potential hd (hRayDom μ hμ ζ hζ)
      change logRay d hd (c μ) ζ=orb j μ at he
      rw [←he,h2] at h1
      exact (not_le_of_gt hζ h1).elim
    · have h1:=logRay_coordinate hd (hRayDom μ hμ ζ hζ)
      have h2:=logRay_coordinate hd (hRayDom μ hμ ζ' hζ')
      change logRay d hd (c μ) ζ=logRay d hd (c μ) ζ' at he
      rw [he,h2] at h1
      have hE:exp ζ=exp ζ':=h1.symm
      funext ν
      simp only [ray,logRay,hE]
  obtain ⟨M,hM⟩:=motion_of_marked_functions hDiff hInj
  exact ⟨M,fun μ hμ i hi=>hM _ (Or.inl ⟨i,hi,rfl⟩) μ hμ,
    fun μ hμ ζ hζ=>hM _ (Or.inr ⟨ζ,hζ,rfl⟩) μ hμ⟩


lemma moving_marked_orbit_holo {d:ℕ}{c a:ℂ→ℂ}{U:Set ℂ}
    (hc:DifferentiableOn ℂ c U)(ha:DifferentiableOn ℂ a U)(n:ℕ):
    DifferentiableOn ℂ (fun μ=>orbitPoint d (c μ) (a μ) n) U:=by
  induction n with
  | zero=>simpa [orbitPoint] using ha
  | succ n ih=>
    have he:(fun μ=>orbitPoint d (c μ) (a μ) (n+1))=
        fun μ=>(orbitPoint d (c μ) (a μ) n)^d+c μ:=by
      funext μ;rw [orbitPoint_succ]
    rw [he]
    exact (ih.pow d).add hc

/-- For an actual hyperbolic component, the entire actual center cycle
and every fixed positive-height external ray admit one holomorphic
motion through the whole multiplier disk. The cycle branches are
constructed from actual periodic-parameter covering. -/
theorem actual_hyperbolic_cycle_ray_motion {d n:ℕ}(hd:2≤d){c:ℂ}
    (A:HyperbolicMultiplierChart d n c):
    ∃ Z:ℂ→ℂ,∃ M:GeneralMultibrot.Slod.Motion,
      AnalyticOnNhd ℂ Z (ball 0 1)∧Z 0=0∧
      (∀ μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n)∧
      (∀ μ∈ball (0:ℂ) 1,∀ i<n,M.H μ (orbitPoint d A.center 0 i)=orbitPoint d (A.ψ μ) (Z μ) i)∧
      ∀ μ∈ball (0:ℂ) 1,∀ ζ:ℂ,0<ζ.re→
        M.H μ (logRay d hd A.center ζ)=logRay d hd (A.ψ μ) ζ:=by
  have h0:ExactPeriodicPoint d (A.ψ 0) 0 n:=by rw [A.ψ_zero];exact A.center_exact
  obtain ⟨Z,hZ,hZ0,hPer⟩:=actual_periodic_branch_on_component_chart hd A (mem_ball_self one_pos) h0
  let orb:=fun i:ℕ=>fun μ=>orbitPoint d (A.ψ μ) (Z μ) i
  have hOrb:∀i<n,DifferentiableOn ℂ (orb i) (ball 0 1):=
    fun i _=>moving_marked_orbit_holo A.ψ_analytic.differentiableOn hZ.differentiableOn i
  have hDist:∀μ∈ball (0:ℂ) 1,InjOn (fun i:ℕ=>orb i μ) (Iio n):=by
    intro μ hμ
    have h:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d (A.ψ μ)) (x:=Z μ)
    rw [(hPer μ hμ).2] at h
    exact h
  have hG:∀μ∈ball (0:ℂ) 1,∀i<n,greenPotential d (A.ψ μ) (orb i μ)=0:=by
    intro μ hμ i hi
    have hP:PeriodicPointOfPeriod d (A.ψ μ) (orb i μ) n:=by
      exact (GeneralMultibrot.ActualShortestPortraitSector.exact_periodic_shift (hPer μ hμ) i).periodic
    exact greenPotential_zero_of_mem_filled hd (periodicPoint_bounded_orbit hP)
  have hCrit:∀μ∈ball (0:ℂ) 1,greenPotential d (A.ψ μ) 0≤(1:ℝ):=by
    intro μ hμ
    have hh:A.ψ μ∈hyperbolicLocus d:=connectedComponentIn_subset _ _ (A.ψ_maps hμ)
    have hm:A.ψ μ∈multibrotSet d:=attracting_mem_multibrotSet hd hh
    rw [greenPotential_zero_of_mem hd hm]
    norm_num
  -- Apply the marked motion for every height above zero; one single
  -- motion includes all such actual external points.
  have hCrit0:∀μ∈ball (0:ℂ) 1,greenPotential d (A.ψ μ) 0=0:=by
    intro μ hμ
    exact greenPotential_zero_of_mem hd (attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps hμ)))
  -- The generic theorem uses strict mark-height separation. At height
  -- zero the true ray domain is strict and marks are at zero. A direct
  -- version below allows the nonstrict marked bound.
  obtain ⟨M,hM,hRay⟩:=actual_marked_high_ray_motion hd A.ψ_analytic.differentiableOn n 0 orb hOrb hDist
    (fun μ hμ i hi=>by rw [hG μ hμ i hi])
    (fun μ hμ=>(hCrit0 μ hμ).le)
  exact ⟨Z,M,hZ,hZ0,hPer,fun μ hμ i hi=>by simpa only [orb,A.ψ_zero,hZ0] using hM μ hμ i hi,
    fun μ hμ ζ hζ=>by simpa only [A.ψ_zero] using hRay μ hμ ζ hζ⟩

end GeneralMultibrot.ActualOrbitHighRayMotion
