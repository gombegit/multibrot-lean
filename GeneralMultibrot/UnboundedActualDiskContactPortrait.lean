/- Actual periodic external portrait on the true child disk. -/
module
public import GeneralMultibrot.UnboundedActualDiskRayLanding
public import GeneralMultibrot.SatelliteCenterBoundaryRays
public import GeneralMultibrot.UnboundedActualVertexFromParent
public import GeneralMultibrot.ActualRootRayBot
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
namespace GeneralMultibrot.UnboundedActualDiskContactPortrait
open UnboundedActualCycLabels UnboundedActualVertexFromParent
open ActualDynamicalBoettcher ActualDynamicalRayOrder ActualRayReturnOrder ActualCoLandingPeriod
open SatelliteCenterBoundaryRays CenterContactClassification CenterContactDynamics DynamicalRays
open ActualShortestPortraitSector ParameterRaysCore ActualParameterBoettcher ActualLandingPhasePeriod
open UnboundedActualDiskRayLanding ActualLogRayDepth ParamRays
open UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 1700000

/-- At every physical satellite center contact there is a true
dynamical ray whose angle has period dividing the child period. -/
theorem actual_contact_periodic_ray {d n : ℕ} (hd : 2≤d) (hn : 2≤n) {c q : ℂ}
    (hc : IsCenter d c n) (hContact : (phaseContacts d c n 0).Nonempty)
    {j : ℕ} (hj : j<n) (hq : q∈phaseContacts d c n j) :
    ∃ a : ℝ,a∈landingAngles d hd c q∧phaseAngle a^(d^n)=phaseAngle a := by
  obtain ⟨q₀,g,hq₀,hg,hgN,hRep,hC,_⟩ := actual_center_contact_classification hd hc hContact
  let q₁ := orbitPoint d c q₀ 1
  have hq₁ : q₁∈phaseContacts d c n 1 := by rw [hC 1];exact mem_singleton _
  obtain ⟨_,_,_,α,β,_,_,hα,_,_,hP,_⟩ := actual_shared_center_boundary_rays hd hc hn hq₁
  let m := j+n-1
  have hM : m+1=j+n := by dsimp [m];omega
  have hN : PeriodicPointOfPeriod d c q₀ n := ⟨hc.1,by
    obtain ⟨l,hl⟩:=hgN
    rw [hl]
    exact (show IsPeriodicPt (criticalIter d c) g q₀ from hq₀.periodic.2).mul_const l⟩
  have hqE : q=orbitPoint d c q₀ j := mem_singleton_iff.1 (hC j ▸ hq)
  have hstep : orbitPoint d c q₁ m=q := by
    rw [hqE,show q₁=orbitPoint d c q₀ 1 from rfl,←orbitPoint_add,hM]
    rw [orbitPoint_mod_period hN (j+n),Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj]
  let a := (d:ℝ)^m*α
  have hφ : phaseAngle a=phaseAngle α^(d^m) := by unfold a;rw [←Nat.cast_pow,phaseAngle_pow]
  refine ⟨a,?_,?_⟩
  · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle a)) (𝓝[>] 0) (𝓝 q)
    rw [hφ,←hstep]
    exact image_ray_lands hd (globalChart d hd) hc.mem_multibrotSet (norm_phaseAngle α) m hα
  · rw [hφ,←pow_mul,mul_comm (d^m) (d^n),pow_mul,hP]

/-- A periodic angle at the actual center extends, for every labelled
iterate of its actual old phase, into the true holomorphic parameter disk. -/
theorem actual_disk_contact_portrait {d p n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c : ℂ} (A : HyperbolicMultiplierChart d n c) {O : ℂ→ℂ}
    (hO : AnalyticOnNhd ℂ O (ball 0 1)) (hOp : ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ζ) (O ζ) p)
    (hpn : p∣n) {a : ℝ}
    (hLand0 : a∈landingAngles d hd (A.ψ 0) (O 0))
    (hP : phaseAngle a^(d^n)=phaseAngle a) :
    ∃ θ : ℤ→ℝ,(∀ j,θ (j+n)=θ j)∧
      (∀ j,∃ m:ℤ,(d:ℝ)*θ j=θ (j+1)+m)∧
      ∀ j ζ,ζ∈ball (0:ℂ) 1→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ ζ) (phaseAngle (θ j))) (𝓝[>] 0)
          (𝓝 (mark d p A.ψ O j ζ)) := by
  letI : CuspDegree := ⟨d,hd⟩
  let θ := fun j : ℤ=>(d:ℝ)^(idx n j)*a
  have hp := (hOp 0 (mem_ball_self one_pos)).1
  have hφ : ∀ j,phaseAngle (θ j)=phaseAngle a^(d^(idx n j)) := by
    intro j
    unfold θ
    rw [←Nat.cast_pow,phaseAngle_pow]
  refine ⟨θ,fun j=>by unfold θ;rw [idx_period hn],?_,?_⟩
  · intro j
    apply phaseAngle_eq_iff.1
    rw [phaseAngle_pow,hφ j,hφ (j+1)]
    have hIdx : idx n (j+1)=(idx n j+1)%n := by simpa using idx_add_nat hn j 1
    rw [hIdx,←pow_mul,←pow_succ]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (idx_lt hn j)) with h|h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show idx n j+1=n from h,Nat.mod_self,pow_zero,hP,pow_one]
  · intro j ζ hζ
    have hζM := attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (A.ψ_maps (mem_ball_self one_pos)))
    have hφP : phaseAngle (θ j)^(d^n)=phaseAngle (θ j) := by
      rw [hφ,←pow_mul,mul_comm (d^(idx n j)) (d^n),pow_mul,hP]
    let W := mark d p A.ψ O j
    have hW : ContinuousOn W (ball 0 1) :=
      (continuous_orbitPoint_joint d (idx p j)).continuousOn.comp (A.ψ_analytic.continuousOn.prodMk hO.continuousOn) (mapsTo_univ _ _)
    have hFix : ∀ ζ∈ball (0:ℂ) 1,orbitPoint d (A.ψ ζ) (W ζ) n=W ζ := by
      intro ζ hζ
      obtain ⟨l,hl⟩:=hpn
      have hh : orbitPoint d (A.ψ ζ) (W ζ) (p*l)=W ζ :=
        (show IsPeriodicPt (criticalIter d (A.ψ ζ)) p (W ζ) from (mark_exact (hOp ζ hζ) j).periodic.2).mul_const l
      simpa only [←hl] using hh
    have hEq : idx n j%p=idx p j := by
      obtain ⟨k,hk⟩ := hpn
      subst n
      exact idx_factor hp (Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hn;omega)) j
    have hLand : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ 0) (phaseAngle (θ j))) (𝓝[>] 0) (𝓝 (W 0)) := by
      have hh := image_ray_lands hd (globalChart d hd) hζM (norm_phaseAngle a) (idx n j) hLand0
      rw [←hφ] at hh
      unfold W mark
      rw [←hEq]
      rw [orbitPoint_mod_period (hOp 0 (mem_ball_self one_pos)).periodic (idx n j)] at hh
      exact hh
    exact actual_periodic_ray_follows_disk_mark hd hn E hE A hW hFix (norm_phaseAngle _) hφP hLand ζ hζ

/-- Real depth tau tends to the ray landing as tau tends to infinity. -/
theorem log_depth_tendsto_landing [Deg : CuspDegree] {c z : ℂ} {θ : ℝ}
    (h : θ∈landingAngles Deg.d Deg.hd c z) :
    Tendsto (fun τ : ℝ=>logRay Deg.d Deg.hd c (dp θ τ)) atTop (𝓝 z) := by
  have hD : 1<(Deg.d:ℝ) := by exact_mod_cast (show 1<Deg.d from by have := Deg.hd;omega)
  have hT : Tendsto (fun t:ℝ=>(Deg.d:ℝ)^(-t)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,Eventually.of_forall fun t=>Real.rpow_pos_of_pos (by linarith : 0<(Deg.d:ℝ)) _⟩
    have hh : Tendsto (fun t:ℝ=>Real.log (Deg.d:ℝ)*(-t)) atTop atBot :=
      tendsto_neg_atTop_atBot.const_mul_atBot (Real.log_pos hD)
    refine (Real.tendsto_exp_atBot.comp hh).congr (fun t=>?_ )
    rw [Function.comp_apply,Real.rpow_def_of_pos (by linarith : 0<(Deg.d:ℝ))]
  refine (h.comp hT).congr fun τ=>?_
  have hExp : Complex.exp (dp θ τ)=(Real.exp ((Deg.d:ℝ)^(-τ)):ℂ)*phaseAngle θ := by
    unfold dp phaseAngle
    rw [Complex.exp_add,←Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring
  unfold logRay
  rw [hExp]
  rfl

end GeneralMultibrot.UnboundedActualDiskContactPortrait
