/- Simultaneous genuine finite critical-orbit and high exterior-ray
holomorphic motions on moving parameter disks. No moving Julia
boundary or local connectivity assumption. -/
module
public import GeneralMultibrot.ActualMarkedMotionFamily
public import GeneralMultibrot.ActualMovingDepthFamily
public import GeneralMultibrot.ActualRescaledMotionPassage
public import GeneralMultibrot.UnboundedActualL41
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualLogRayAnalytic GeneralMultibrot.ActualMarkedMotionFamily
open GeneralMultibrot.ActualMotionQuasisymmetry
namespace GeneralMultibrot.ActualOrbitHighRayMotion
set_option maxHeartbeats 1500000

lemma moving_orbit_holo {d:ℕ}{c:ℂ→ℂ}{U:Set ℂ}
    (hc:DifferentiableOn ℂ c U)(n:ℕ):
    DifferentiableOn ℂ (fun μ=>orbitPoint d (c μ) 0 n) U:=by
  induction n with
  | zero=>simpa [orbitPoint] using differentiableOn_const (c:=(0:ℂ))
  | succ n ih=>
    have he:(fun μ=>orbitPoint d (c μ) 0 (n+1))=
        fun μ=>(orbitPoint d (c μ) 0 n)^d+c μ:=by
      funext μ
      rw [orbitPoint_succ]
    rw [he]
    exact (ih.pow d).add hc

/-- The actual marked functions consist of the genuine finite prefix
of the critical orbit and every genuine logarithmic exterior point
above a specified potential. Equality at a single parameter means
they are identical marked functions. -/
theorem actual_orbit_high_ray_motion {d:ℕ}(hd:2≤d)
    {c:ℂ→ℂ}(hc:DifferentiableOn ℂ c (ball 0 1))
    (N:ℕ)(h:ℝ)
    (hDistinct:∀ μ∈ball (0:ℂ) 1,InjOn (fun i:ℕ=>orbitPoint d (c μ) 0 i) (Iic N))
    (hBelow:∀ μ∈ball (0:ℂ) 1,greenPotential d (c μ) 0<h/(d:ℝ)^N):
    ∃ M:GeneralMultibrot.Slod.Motion,
      (∀ μ∈ball (0:ℂ) 1,∀ i≤N,M.H μ (orbitPoint d (c 0) 0 i)=orbitPoint d (c μ) 0 i)∧
      ∀ μ∈ball (0:ℂ) 1,∀ ζ:ℂ,h<ζ.re→
        M.H μ (logRay d hd (c 0) ζ)=logRay d hd (c μ) ζ:=by
  let U:=ball (0:ℂ) 1
  let orb:=fun i:ℕ=>fun μ=>orbitPoint d (c μ) 0 i
  let ray:=fun ζ:ℂ=>fun μ=>logRay d hd (c μ) ζ
  let T:Set (ℂ→ℂ):=(orb '' Iic N) ∪ (ray '' {ζ|h<ζ.re})
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hOrbSmall:∀μ∈U,∀i≤N,greenPotential d (c μ) (orb i μ)<h:=by
    intro μ hμ i hi
    have hG:=hBelow μ hμ
    have hh:0<h:=by
      have hp:0<h/(d:ℝ)^N:=(greenPotential_nonneg d hd (c μ) 0).trans_lt hG
      exact (div_pos_iff_of_pos_right (by positivity:(0:ℝ)<(d:ℝ)^N)).1 hp
    have hDN:0<(d:ℝ)^N:=by positivity
    have hDi:(d:ℝ)^i≤(d:ℝ)^N:=pow_le_pow_right₀ hdR hi
    have h0:0≤greenPotential d (c μ) 0:=greenPotential_nonneg d hd (c μ) 0
    change greenPotential d (c μ) ((criticalIter d (c μ))^[i] 0)<h
    rw [greenPotential_iterate d hd]
    exact (mul_le_mul_of_nonneg_right hDi h0).trans_lt (by
      have hh:= (lt_div_iff₀ hDN).1 hG
      rwa [mul_comm])
  have hRayDom:∀ μ∈U,∀ ζ:ℂ,h<ζ.re → greenPotential d (c μ) 0<ζ.re:=by
    intro μ hμ ζ hζ
    exact (by simpa [orb,orbitPoint] using hOrbSmall μ hμ 0 (Nat.zero_le N):greenPotential d (c μ) 0<h).trans hζ
  have hDiff:∀ f∈T,DifferentiableOn ℂ f U:=by
    intro f hf
    rcases hf with ⟨i,hi,rfl⟩|⟨ζ,hζ,rfl⟩
    · exact moving_orbit_holo hc i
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
      exact (not_lt_of_ge hζ'.le h1).elim
    · have h1:=hOrbSmall μ hμ j hj
      have h2:=logRay_potential hd (hRayDom μ hμ ζ hζ)
      change logRay d hd (c μ) ζ=orb j μ at he
      rw [←he,h2] at h1
      exact (not_lt_of_ge hζ.le h1).elim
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

end GeneralMultibrot.ActualOrbitHighRayMotion
