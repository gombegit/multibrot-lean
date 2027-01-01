/-
Exact semiconjugacy of physical phases with intrinsic phases at an
actual marked little-return fixed point. This is a genuine phase limit
map from the one true hybrid chart and does not assert injectivity or
assume a tuning substitution.
-/
module
public import GeneralMultibrot.ActualHybridPeriodicAccess

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualLittleReturnStraightening
noncomputable section
namespace GeneralMultibrot.ActualHybridPhaseEquivariance
set_option maxHeartbeats 1800000

/-- The circular limit of a physical exterior ray under a genuine
little-return conjugacy has exact one-return phase equivariance. -/
theorem physical_intrinsic_phase_limit_equivariant {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImage:J '' littleFill L=filledJuliaSet d a)
    {b u v v':ℂ} (hb:b∈littleFill L) (hu:‖u‖=1)
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    (hv:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    (hv':Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^n)) t))) (𝓝[>] 0) (𝓝 v')) :
    v'=v^d := by
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let S:=rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^n))
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D := by dsimp [D]; positivity
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hK:littleFill L⊆filledJuliaSet d c := fun w hw=>littleCycle_subset_filled hn L
    (mem_littleCycle.2 ⟨0,hn,w,hw,rfl⟩)
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),R t∈V0 := hRay.eventually (hVo.mem_nhds (hKV hb))
  have hMul:Tendsto (fun t:ℝ=>D*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul D
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hD ht
  have hV' := hv'.comp hMul
  have hV := hv.pow d
  refine tendsto_nhds_unique hV' (hV.congr' ?_)
  filter_upwards [hEv,self_mem_nhdsWithin] with t ht ht0
  have hOut:J (R t)∉filledJuliaSet d a := by
    intro hh
    rw [←hImage] at hh
    obtain ⟨z,hz,he⟩ := hh
    have heq:=hJi (hUV (littleFill_subset_U L hz)) (hUV (hVU ht)) he
    have hRin:R t∈filledJuliaSet d c := heq ▸ hK hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht0 hRin
  have hDom:(a,J (R t))∈DynamicalBoettcherGlobal.dynamicalDomain d := by
    change greenPotential d a 0<greenPotential d a (J (R t))
    rw [greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd hOut
  have hE := (globalChart d hd).conjugacy (a,J (R t)) hDom
  have hRmap : (criticalIter d c)^[n] (R t)=S (D*t) := map_iterate_ray hd (globalChart d hd) hc hu ht0 n
  change (globalPhi d hd a (J (R t)))^d=globalPhi d hd a (J (S (D*t)))
  rw [←hRmap,hConj _ ht]
  exact hE.symm

/-- The exact actual periodic phase set of a marked fixed point for
one little return. The phase period is allowed to divide n*m. -/
def markedPhases (d n m:ℕ) (hd:2≤d) (c b:ℂ) : Set ℂ :=
  {u:ℂ|‖u‖=1 ∧ u^(d^(n*m))=u ∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)}

/-- The physical phase map at an actual little-return fixed point
commutes with multiplication by d^n on the physical circle and by d
on the intrinsic circle. It produces a true actual intrinsic landed
phase for each declared physical ray and the true circular limit. -/
theorem actual_marked_phase_semiconjugacy {d n m:ℕ} (hd:2≤d) (hn:0<n) (hm:0<m)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImage:J '' littleFill L=filledJuliaSet d a)
    {b:ℂ} (hb:b∈littleFill L) (hFix:(criticalIter d c)^[n] b=b) :
    ∃ H:ℂ→ℂ,∀u∈markedPhases d n m hd c b,
      ‖H u‖=1 ∧ (H u)^(d^m)=H u ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (H u)) (𝓝[>] 0) (𝓝 (J b)) ∧
      H (u^(d^n))=(H u)^d := by
  classical
  let Θ:=markedPhases d n m hd c b
  have hStable:∀u∈Θ,u^(d^n)∈Θ := by
    intro u hu
    obtain ⟨hu,hup,hland⟩ := hu
    refine ⟨by simp [norm_pow,hu],?_,?_⟩
    · rw [←pow_mul,Nat.mul_comm (d^n) (d^(n*m)),pow_mul,hup]
    · have h := image_ray_lands hd (globalChart d hd) hc hu n hland
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^n))) (𝓝[>] 0) (𝓝 ((criticalIter d c)^[n] b)) at h
      rwa [hFix] at h
  choose H' hH' using fun u:Θ=>hybrid_periodic_ray_transfer hd hn hm hc ha L hJc hJi hVo hKV hVU hConj hImage hb u.2.1 u.2.2.1 u.2.2.2
  let H:ℂ→ℂ:=fun u=>if h:u∈Θ then H' ⟨u,h⟩ else 0
  have hH:∀ (u:ℂ) (hu:u∈Θ), H u=H' ⟨u,hu⟩ := by
    intro u hu
    simp [H,hu]
  refine ⟨H,?_⟩
  intro u hu
  have hu' := hStable u hu
  have hA := hH' ⟨u,hu⟩
  have hB := hH' ⟨u^(d^n),hu'⟩
  rw [←hH u hu] at hA
  rw [←hH _ hu'] at hB
  exact ⟨hA.1,hA.2.1,hA.2.2.1,hA.2.2.2,
    physical_intrinsic_phase_limit_equivariant hd hn hc ha L hJi hVo hKV hVU hConj hImage hb hu.1 hu.2.2 hA.2.2.1 hB.2.2.1⟩

end GeneralMultibrot.ActualHybridPhaseEquivariance
