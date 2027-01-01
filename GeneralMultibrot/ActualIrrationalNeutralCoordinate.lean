/-
The true inverse multiplier coordinate near a nonzero neutral cycle
whose multiplier is not one. Uses already proved degree-d Levin
strict transversality; no hyperbolicity/MLC assumptions.
-/
module
public import GeneralMultibrot.NonrepellingClosure
public import GeneralMultibrot.ActualParameterCensus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.Levin
namespace GeneralMultibrot.ActualIrrationalNeutralCoordinate
set_option maxHeartbeats 2200000

/-- An analytic fixed-return branch has the same exact period locally. -/
theorem eventually_actual_exact_period {d n:ℕ} {c:ℂ} {x:ℂ→ℂ}
    (hE:ExactPeriodicPoint d c (x c) n) (hX:ContinuousAt x c)
    (hFix:∀ᶠ t in 𝓝 c,orbitPoint d t (x t) n=x t):
    ∀ᶠ t in 𝓝 c,ExactPeriodicPoint d t (x t) n:=by
  have hNE:∀ᶠ t in 𝓝 c,∀k∈Finset.Ioo 0 n,orbitPoint d t (x t) k≠x t:=by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hk':0<k ∧ k<n:=Finset.mem_Ioo.mp hk
    have hC:ContinuousAt (fun t=>orbitPoint d t (x t) k) c:=
      (continuous_orbitPoint_joint d k).continuousAt.comp (continuousAt_id.prodMk hX)
    apply (hC.ne_iff_eventually_ne hX).1
    intro he
    have hle:Function.minimalPeriod (criticalIter d c) (x c)≤k:=
      (show IsPeriodicPt (criticalIter d c) k (x c) from he).minimalPeriod_le hk'.1
    rw [hE.2] at hle
    omega
  filter_upwards [hFix,hNE] with t ht hNE'
  have hPeriodic:PeriodicPointOfPeriod d t (x t) n:=⟨hE.1,ht⟩
  refine ⟨hE.1,?_⟩
  let p:=Function.minimalPeriod (criticalIter d t) (x t)
  have hp:=periodicPoint_minimalPeriod hPeriodic
  have hle:p≤n:=(show IsPeriodicPt (criticalIter d t) n (x t) from ht).minimalPeriod_le hE.1
  by_contra hne
  have hlt:p<n:=lt_of_le_of_ne hle hne
  exact hNE' p (Finset.mem_Ioo.mpr ⟨hp.1,hlt⟩) hp.periodic.2

/-- Actual inverse multiplier chart: on every smaller disk the
image is open, the true periodic branch has exact n, is continuous
at every point, and obeys its return equation in a neighborhood. -/
theorem exists_actual_neutral_multiplier_coordinate {d n:ℕ} (hd:2≤d)
    {c₀ z₀:ℂ} (hE:ExactPeriodicPoint d c₀ z₀ n)
    (hu:‖cycleMultiplier d c₀ z₀ n‖=1)
    (hnot:cycleMultiplier d c₀ z₀ n≠1):
    ∃ρ>0,∃ Ψ x:ℂ→ℂ,
      ContinuousOn Ψ (ball (cycleMultiplier d c₀ z₀ n) ρ) ∧ Ψ (cycleMultiplier d c₀ z₀ n)=c₀ ∧
      (∀ l∈ball (cycleMultiplier d c₀ z₀ n) ρ,cycleMultiplier d (Ψ l) (x (Ψ l)) n=l) ∧
      (∀ r≤ρ,0<r→
        IsOpen (Ψ '' ball (cycleMultiplier d c₀ z₀ n) r) ∧
        (∀c∈Ψ '' ball (cycleMultiplier d c₀ z₀ n) r,ExactPeriodicPoint d c (x c) n) ∧
        (∀c∈Ψ '' ball (cycleMultiplier d c₀ z₀ n) r,ContinuousAt x c) ∧
        (∀c∈Ψ '' ball (cycleMultiplier d c₀ z₀ n) r,∀ᶠ t in 𝓝 c,orbitPoint d t (x t) n=x t)):=by
  let lam:=cycleMultiplier d c₀ z₀ n
  have h0:cycleMultiplier d c₀ z₀ n≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  obtain ⟨x,hx₀,hXA,hFix⟩:=exists_analytic_periodic_branch hE.periodic.2 hnot
  let m:ℂ→ℂ:=fun c=>cycleMultiplier d c (x c) n
  have hM:AnalyticAt ℂ m c₀:=
    AnalyticAt.comp (f:=fun t:ℂ=>(t,x t)) (analyticAt_cycleMultiplier_joint d n (c₀,x c₀)) (analyticAt_id.prod hXA)
  have hMd:deriv m c₀≠0:=nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hE hx₀ hXA hFix h0 hnot hu.le
  have hM₀:m c₀=lam:=by dsimp [m,lam];rw [hx₀]
  have hs:=hM.hasStrictDerivAt
  let e:OpenPartialHomeomorph ℂ ℂ:=(hs.hasStrictFDerivAt_equiv hMd).toOpenPartialHomeomorph m
  have hcE:c₀∈e.source:=(hs.hasStrictFDerivAt_equiv hMd).mem_toOpenPartialHomeomorph_source
  have heM:∀c,e c=m c:=fun _=>rfl
  have hl:lam∈e.target:=by rw [←hM₀,←heM];exact e.map_source hcE
  have hInv: e.symm lam=c₀:=by rw [←hM₀,←heM];exact e.left_inv hcE
  have hEC:ExactPeriodicPoint d c₀ (x c₀) n:=by rwa [hx₀]
  have hEA:=eventually_actual_exact_period hEC hXA.continuousAt hFix
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp (hEA.and (hXA.eventually_analyticAt.and hFix))
  have hCont:ContinuousAt e.symm lam:=e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hl)
  have hT:∀ᶠ l in 𝓝 lam,l∈e.target ∧ e.symm l ∈ ball c₀ r:=by
    have h:=hCont.tendsto
    rw [hInv] at h
    exact (show ∀ᶠ l in 𝓝 lam,l∈e.target from e.open_target.mem_nhds hl).and (h.eventually (ball_mem_nhds _ hr))
  obtain ⟨ρ,hρ,hρR⟩:=Metric.mem_nhds_iff.mp hT
  have hSub:ball lam ρ⊆e.target:=fun l hl=>(hρR hl).1
  refine ⟨ρ,hρ,e.symm,x,e.symm.continuousOn.mono hSub,hInv,?_,?_⟩
  · intro l hl
    change m (e.symm l)=l
    rw [←heM]
    exact e.right_inv (hSub hl)
  · intro s hs hs0
    have hS:ball lam s⊆ball lam ρ:=ball_subset_ball hs
    refine ⟨e.isOpen_image_symm_of_subset_target isOpen_ball (hS.trans hSub),?_,?_,?_⟩
    · rintro c ⟨l,hl,rfl⟩
      exact (hR (hρR (hS hl)).2).1
    · rintro c ⟨l,hl,rfl⟩
      exact (hR (hρR (hS hl)).2).2.1.continuousAt
    · rintro c ⟨l,hl,rfl⟩
      have hIn:=isOpen_ball.mem_nhds ((hρR (hS hl)).2)
      filter_upwards [hIn] with t ht
      exact (hR ht).2.2

end GeneralMultibrot.ActualIrrationalNeutralCoordinate
