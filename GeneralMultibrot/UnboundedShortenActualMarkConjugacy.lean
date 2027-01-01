/- Exact physical fixed mark of a deck-modified inverse return and
the cross-phase obstruction to a nonzero deck translation. -/
module
public import GeneralMultibrot.UnboundedShortenMultiMark
public import GeneralMultibrot.UnboundedActualRayPairEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1800000

lemma actual_phase_boundary_julia {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){j:ℕ}(hj:j<n){w:ℂ}(hw:‖w‖=1):
    G.H j w∈frontier (filledJuliaSet d c) := by
  obtain ⟨B,hB⟩:=G.chart j hj.le
  let U:=phaseFatou d c j
  have hW:w∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hw.le
  have hCl:B.H w∈closure U:=B.bijClosed.mapsTo hW
  have hOut:B.H w∉U:=by
    intro he
    obtain ⟨z,hz,hzE⟩:=B.bijInner.surjOn he
    have h:=B.bijClosed.injOn (ball_subset_closedBall hz) hW hzE
    rw [h,mem_ball_zero_iff,hw] at hz
    exact (lt_irrefl _) hz
  have hClK:closure U⊆filledJuliaSet d c:=closure_minimal
    ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hClU:closure U⊆U∪(interior (filledJuliaSet d c))ᶜ:=by
    simpa [U,phaseFatou,fatouComponent] using CutTopology.closure_comp
      (X:=ℂ) isOpen_interior.isClosed_compl ((criticalIter d c)^[j] 0)
  rw [hB]
  exact ⟨subset_closure (hClK hCl),(hClU hCl).resolve_left hOut⟩

lemma actual_periodic_julia_return_expanding {d n:ℕ}(hd:2≤d){c z:ℂ}
    (hc:IsCenter d c n)(hz:z∈frontier (filledJuliaSet d c))
    (hfix:(criticalIter d c)^[n] z=z):
    1<‖deriv ((criticalIter d c)^[n]) z‖:=by
  let f:=criticalIter d c
  have hn:0<n:=hc.1
  have hp:IsPeriodicPt f n z:=hfix
  let g:=minimalPeriod f z
  have hg:ExactPeriodicPoint d c z g:=⟨hp.minimalPeriod_pos hn,rfl⟩
  have hμ:=center_periodic_julia_repelling hd hc hz hg
  obtain ⟨k,hk⟩:=hp.minimalPeriod_dvd
  have hk0:k≠0:=by intro he;rw [he,mul_zero] at hk;omega
  rw [deriv_iterate_eq_cycleMultiplier,hk,cycleMultiplier_multiple hg.periodic,norm_pow]
  exact one_lt_pow₀ hμ hk0

/-- A genuine inverse lift with a fixed point over a repelling point
of the physical return is attracting there. -/
lemma actual_inverse_fixed_attracting {d n:ℕ}(hd:2≤d){c:ℂ}{Q F:ℂ→ℂ}
    (hc:IsCenter d c n)(hQ:Univ (centerMarks d c)ᶜ Q)
    (hFd:DifferentiableOn ℂ F (ball 0 1))(hFm:MapsTo F (ball 0 1) (ball 0 1))
    (hProj:∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (F u))=Q u)
    {u:ℂ}(hu:u∈ball (0:ℂ) 1)(hFix:F u=u)
    (hJulia:Q u∈frontier (filledJuliaSet d c)):
    ‖deriv F u‖<1:=by
  let f:=criticalIter d c
  have hfix:f^[n] (Q u)=Q u:=by simpa [hFix] using hProj u hu
  have hExpand:=actual_periodic_julia_return_expanding hd hc hJulia hfix
  have hQ0:deriv Q u≠0:=hQ.deriv_ne u hu
  have hF':HasDerivAt F (deriv F u) u:=(hFd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have hQ':HasDerivAt Q (deriv Q u) u:=(hQ.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have hQ'F:HasDerivAt Q (deriv Q u) (F u):=by rwa [hFix]
  have hP':HasDerivAt (f^[n]) (deriv (f^[n]) (Q u)) ((Q∘F) u):=by
    simp only [Function.comp_apply,hFix]
    exact (iterate_holo d c n (Q u)).hasDerivAt
  have hEq:(f^[n]∘Q∘F)=ᶠ[𝓝 u] Q:=by
    filter_upwards [isOpen_ball.mem_nhds hu] with z hz
    exact hProj z hz
  have hD:=((hP'.comp u (hQ'F.comp u hF')).congr_of_eventuallyEq hEq.symm).unique hQ'
  have hMul:deriv (f^[n]) (Q u)*deriv F u=1:=by
    apply mul_right_cancel₀ hQ0
    calc
      _ = deriv (f^[n]) (Q u)*(deriv Q u*deriv F u):=by ring
      _ = deriv Q u:=hD
      _ = _:=by ring
  have hNorm:=congrArg norm hMul
  rw [norm_mul,norm_one] at hNorm
  by_contra! hn
  have hlt:1<‖deriv (f^[n]) (Q u)‖*‖deriv F u‖:=
    hExpand.trans_le (le_mul_of_one_le_right (norm_nonneg _) hn)
  linarith

/-- The physical deck-shifted return has its fixed mark at
angle a/(d−1), with strict attraction. -/
theorem actual_modified_return {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){j:ℕ}(hj:j<n){Q A R:ℂ→ℂ}
    (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H)(hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRm:MapsTo R (ball 0 1) (ball 0 1))
    (hRe:∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (R u))=Q u)
    (hRA:∀ y∈H,R (A y)=A (y/(d:ℂ)))
    (a:ℤ):
    let α:ℝ:=(a:ℝ)/((d-1:ℕ):ℝ)
    let u:=A (angleLog α)
    ∃ F:ℂ→ℂ,DifferentiableOn ℂ F (ball 0 1) ∧ MapsTo F (ball 0 1) (ball 0 1) ∧
      (∀ w∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (F w))=Q w) ∧
      u∈ball (0:ℂ) 1∧F u=u∧‖deriv F u‖<1∧Q u=G.H j (phaseAngle α) := by
  intro α u
  obtain ⟨T,hTd,hTm,hTe,_,hTA⟩:=actual_internal_deck G hQ hAc hAm hAe a
  let F:=R∘T
  have hFd:DifferentiableOn ℂ F (ball 0 1):=hRd.comp hTd hTm
  have hFm:MapsTo F (ball 0 1) (ball 0 1):=hRm.comp hTm
  have hProj:∀ w∈ball (0:ℂ) 1,(criticalIter d c)^[n] (Q (F w))=Q w:=by
    intro w hw
    change (criticalIter d c)^[n] (Q (R (T w)))=Q w
    rw [hRe _ (hTm hw),hTe _ (mem_ball_zero_iff.1 hw)]
  have huH:angleLog α∈H:=angleLog_H α
  have huB:u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hAm _ huH)
  have hSum:angleLog α+angleLog (a:ℝ)∈H:=by
    rw [←angleLog_add];exact angleLog_H _
  have hD:((d-1:ℕ):ℝ)≠0:=by exact_mod_cast (show d-1≠0 by omega)
  have hD':(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
  have hα:(d:ℝ)*α=α+a:=by
    dsimp [α]
    have he:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp [hD]
    rw [he]
    ring
  have hDiv:(angleLog α+angleLog (a:ℝ))/(d:ℂ)=angleLog α:=by
    rw [div_eq_iff hD',←angleLog_add,←hα,angleLog_nat_mul]
    ring
  have hFix:F u=u:=by
    change R (T (A (angleLog α)))=A (angleLog α)
    rw [hTA _ huH,hRA _ hSum,hDiv]
  have hEq:Q u=G.H j (phaseAngle α):=by dsimp [u];rw [hAe _ huH,exp_angleLog]
  have hJulia:Q u∈frontier (filledJuliaSet d c):=by
    rw [hEq]
    exact actual_phase_boundary_julia hd hc G hj (norm_phaseAngle _)
  exact ⟨F,hFd,hFm,hProj,huB,hFix,actual_inverse_fixed_attracting hd hc hQ hFd hFm hProj huB hFix hJulia,hEq⟩

/-- After genuine cross-phase path agreement gives conjugacy of the
deck-modified returns, fixed-point uniqueness selects both zero deck
translations. No inference that d=2 is used. -/
theorem actual_cross_phase_mark_selector {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){i j:ℕ}(hi:i<n)(hj:j<n)(hij:i≠j)
    (hMi:G.H i 1∈phaseContacts d c n i)(hMj:G.H j 1∈phaseContacts d c n j)
    {Q P A B F R T:ℂ→ℂ}{a b:ℤ}{φ ψ ε:ℝ}
    (hφ:|φ|≤1/2)(hψ:|ψ|≤1/2)(hε:ε≤1/2)
    (hNearA:|((d-1:ℕ):ℝ)*φ-a|≤ε/4)(hNearB:|((d-1:ℕ):ℝ)*ψ-b|≤ε/4)
    (hAm:∀ y∈H,‖A y‖<1)(hBm:∀ y∈H,‖B y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H i (exp (-y)))
    (hBe:∀ y∈H,P (B y)=G.H j (exp (-y)))
    (hFd:DifferentiableOn ℂ F (ball 0 1))(hFm:MapsTo F (ball 0 1) (ball 0 1))
    (hAF:F (A (angleLog ((a:ℝ)/((d-1:ℕ):ℝ))))=A (angleLog ((a:ℝ)/((d-1:ℕ):ℝ))))
    (hD:‖deriv F (A (angleLog ((a:ℝ)/((d-1:ℕ):ℝ))))‖<1)
    (hBR:R (B (angleLog ((b:ℝ)/((d-1:ℕ):ℝ))))=B (angleLog ((b:ℝ)/((d-1:ℕ):ℝ))))
    (hTm:MapsTo T (ball 0 1) (ball 0 1))(hProj:∀ z∈ball (0:ℂ) 1,Q (T z)=P z)
    (hConj:∀ z∈ball (0:ℂ) 1,F (T z)=T (R z)):
    a=0∧b=0∧T (B 0)=A 0:=by
  let α:ℝ:=(a:ℝ)/((d-1:ℕ):ℝ)
  let β:ℝ:=(b:ℝ)/((d-1:ℕ):ℝ)
  have hu:A (angleLog α)∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hAm _ (angleLog_H _))
  have hv:B (angleLog β)∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hBm _ (angleLog_H _))
  have hOther:F (T (B (angleLog β)))=T (B (angleLog β)):=by rw [hConj _ hv,hBR]
  have he:=disk_attracting_fixed_unique hFd hFm hu (hTm hv) hAF hOther hD
  have hp:G.H i (phaseAngle α)=G.H j (phaseAngle β):=by
    rw [←exp_angleLog,←exp_angleLog,←hAe _ (angleLog_H _),←hBe _ (angleLog_H _)]
    rw [←he,hProj _ hv]
  obtain ⟨ha,hb⟩:=common_contact_selects_distinguished hd hc G hi hj hij hMi hMj
    (norm_phaseAngle _) (norm_phaseAngle _) hp
  have ha0:=distinguished_residue_zero hd hφ hε hNearA ha
  have hb0:=distinguished_residue_zero hd hψ hε hNearB hb
  refine ⟨ha0,hb0,?_⟩
  simpa [α,β,ha0,hb0,angleLog] using he

end GeneralMultibrot.UnboundedShorten
