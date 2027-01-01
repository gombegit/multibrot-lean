/- Private GeneralMultibrot research development.
A genuine critical phase of an actual attracting cycle determines
the exact normalized model on its true immediate Fatou component.
Other periodic points are not allowed to replace that phase. -/
module
public import GeneralMultibrot.ActualCriticalVisitReadout
public import GeneralMultibrot.ActualAffineBasin

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCriticalBasinReturnChart GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.ActualAffineBasin GeneralMultibrot.ActualCriticalVisitReadout
open GeneralMultibrot.UnboundedBasinTransfer GeneralMultibrot.UnboundedPhaseChart
namespace GeneralMultibrot.ActualMarkedCriticalPhaseChart
set_option maxHeartbeats 1200000

theorem actual_critical_phase_chart {d p:ℕ} (hd:2≤d) {c b b':ℂ}
    (hb:ExactPeriodicPoint d c b p)
    (hbC:b∈fatouComponent d c 0) (hb'F:(criticalIter d c)^[p] b'=b') (hbne:b'≠b)
    {t:ℝ} (ht:0<t) (ht':t<1) (hμ:cycleMultiplier d c b p=(t:ℂ)) :
    let δ := b'-b
    let D := ball (0:ℂ) 1
    let F := (criticalIter d c)^[p]
    let L : ℂ→ℂ := fun x=>b+δ*x
    let R : ℂ→ℂ := fun x=>(F (L x)-b)/δ
    ∃ r:ℝ,0<r ∧ r<1 ∧ deriv (UnboundedReturnModel.returnMap d r) 0=t ∧
      ∃ Φ Ψ : ℂ→ℂ, DifferentiableOn ℂ Φ D ∧ InjOn Φ D ∧ Φ 0=0 ∧ (1:ℂ)∉Φ '' D ∧
        (∀ x∈D,R (Φ x)=Φ (UnboundedComplexTransfer.complexReturn d (r:ℂ) x)) ∧
        (DifferentiableOn ℂ Ψ (immediateBasin R) ∧ Ψ 0=0 ∧
          MapsTo Ψ (immediateBasin R) D ∧ ∀ x∈immediateBasin R, Φ (Ψ x)=x) ∧
        ∀ j:ℕ, Φ (UnboundedReturnModel.criticalOrbit d r j:ℂ)=((F^[j] 0)-b)/δ := by
  intro δ D F L R
  let f := criticalIter d c
  let C := fatouComponent d c 0
  let a := f b
  let U := fatouComponent d c c
  have h0 : (0:ℂ)∈interior (filledJuliaSet d c) :=
    connectedComponentIn_nonempty_iff.mp ⟨b,hbC⟩
  have hbI : b∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ hbC
  have hδ : δ≠0 := sub_ne_zero.mpr hbne
  have hCeq : f '' C=U := by
    change criticalIter d c '' fatouComponent d c 0=fatouComponent d c c
    rw [image_fatouComponent hd h0]
    congr 1
    simp [criticalIter,zero_pow (show d≠0 by omega)]
  have haU : a∈U := by rw [←hCeq];exact mem_image_of_mem f hbC
  have hcI : c∈interior (filledJuliaSet d c) :=
    connectedComponentIn_nonempty_iff.mp ⟨a,haU⟩
  have haI : a∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ haU
  have hp : 0<p := hb.1
  have hbF : F b=b := hb.periodic.2
  have haF : F a=a := by
    have hcomm : Function.Commute F f := Function.Commute.iterate_self _ _
    change F (f b)=f b
    rw [hcomm b,hbF]
  have hAb : f^[p-1] a=b := by
    change f^[p-1] (f b)=b
    rw [←Function.iterate_succ_apply,show (p-1).succ=p by omega]
    exact hbF
  have haμ : cycleMultiplier d c a p=(t:ℂ) := by
    change cycleMultiplier d c (criticalIter d c b) p=(t:ℂ)
    rw [cycleMultiplier_periodic_shift_one hb.periodic,hμ]
  have hm : ‖cycleMultiplier d c a p‖<1 := by
    rw [haμ,norm_real,Real.norm_of_nonneg ht.le];exact ht'
  have hUa : fatouComponent d c a=U := (connectedComponentIn_eq haU).symm
  have hU : F '' U=U := by
    calc
      F '' U = (criticalIter d c)^[p] '' fatouComponent d c a := by rw [hUa]
      _ = fatouComponent d c ((criticalIter d c)^[p] a) := iterate_image_fatouComponent hd haI p
      _ = U := by rw [show (criticalIter d c)^[p] a=a from haF,hUa]
  have hmin : ∀ j:ℕ,0<j→j<p→f^[j] '' U≠U := by
    intro j hj hjp he
    have hjU : f^[j] a∈U := by rw [←he];exact mem_image_of_mem _ haU
    have hFj : F (f^[j] a)=f^[j] a := by
      have hh : Function.Commute F (f^[j]) := Function.Commute.iterate_iterate_self _ _ _
      rw [hh a,haF]
    have hja : f^[j] a=a := actual_attracting_return_fixed_unique hd hb.1 haF hm (by rw [hUa];exact hjU) hFj
    have hcomm : Function.Commute (f^[p-1]) (f^[j]) :=
      Function.Commute.iterate_iterate_self _ _ _
    have hjb : f^[j] b=b := by
      calc
        f^[j] b = f^[j] (f^[p-1] a) := by rw [hAb]
        _ = f^[p-1] (f^[j] a) := (hcomm a).symm
        _ = b := by rw [hja,hAb]
    have hper : IsPeriodicPt f j b := hjb
    have hle := hper.minimalPeriod_le hj
    change minimalPeriod (criticalIter d c) b≤j at hle
    rw [hb.2] at hle
    exact (not_le_of_gt hjp) hle
  obtain ⟨r,hr,hr',hrμ,P,Q,hPd,hQd,hPb,hQb,hInv,hP0,hPr,hRet,hConj⟩ :=
    actual_critical_basin_return_chart hd hcI hb.1 hU hmin haU haF ht ht' haμ
  rw [hAb] at hP0
  let Φ : ℂ→ℂ := fun x=>(P x-b)/δ
  let Ψ : ℂ→ℂ := fun x=>Q (L x)
  have hΦd : DifferentiableOn ℂ Φ D := (hPd.sub_const b).div_const δ
  have hΦi : InjOn Φ D := by
    intro x hx y hy he
    apply hPb.injOn hx hy
    exact sub_left_injective ((div_left_inj₀ hδ).mp he)
  have hΦ0 : Φ 0=0 := by simp [Φ,hP0]
  have hΦomit : (1:ℂ)∉Φ '' D := by
    rintro ⟨x,hx,he⟩
    have hPb' : P x=b' := by
      change (P x-b)/δ=1 at he
      have hh := (div_eq_iff hδ).mp he
      dsimp [δ] at hh;linear_combination hh
    have hb'C : b'∈C := hPb' ▸ hPb.mapsTo hx
    have hbc : fatouComponent d c b=C := (connectedComponentIn_eq hbC).symm
    have hmb : ‖cycleMultiplier d c b p‖<1 := by rw [hμ,norm_real,Real.norm_of_nonneg ht.le];exact ht'
    exact hbne (actual_attracting_return_fixed_unique hd hb.1 hbF hmb (by rw [hbc];exact hb'C) hb'F)
  have hLP : ∀ x : ℂ, L (Φ x)=P x := by
    intro x;dsimp [L,Φ];field_simp [hδ] <;> ring
  have hRConj : ∀ x∈D,R (Φ x)=Φ (UnboundedComplexTransfer.complexReturn d (r:ℂ) x) := by
    intro x hx;change (F (L (Φ x))-b)/δ=_
    rw [hLP]
    exact congrArg (fun y : ℂ=>(y-b)/δ) (hConj x hx)
  have hLC : MapsTo L (immediateBasin R) C := by
    have h := actual_affine_immediate_basin_subset hd hbI hδ hbF
    change MapsTo L (immediateBasin R) (fatouComponent d c b) at h
    rw [show fatouComponent d c b=C from (connectedComponentIn_eq hbC).symm] at h
    exact h
  have hΨd : DifferentiableOn ℂ Ψ (immediateBasin R) := hQd.comp (by fun_prop) hLC
  have hΨ0 : Ψ 0=0 := by
    change Q (L 0)=0
    rw [show L 0=b by simp [L],←hP0]
    exact hInv.1 (mem_ball_self one_pos)
  have hΨm : MapsTo Ψ (immediateBasin R) D := hQb.mapsTo.comp hLC
  have hΦΨ : ∀ x∈immediateBasin R, Φ (Ψ x)=x := by
    intro x hx;change (P (Q (L x))-b)/δ=x
    rw [hInv.2 (hLC hx)]
    dsimp [L];field_simp [hδ] <;> ring
  refine ⟨r,hr,hr',?_ ,Φ,Ψ,hΦd,hΦi,hΦ0,hΦomit,hRConj,⟨hΨd,hΨ0,hΨm,hΦΨ⟩,?_⟩
  · rw [criticalMultiplier_eq_real_deriv hd hr.le hr',←hrμ]
  · intro j
    have he := exact_critical_visits hd hr.le hr' hPr hConj j
    change (P (UnboundedReturnModel.criticalOrbit d r j:ℂ)-b)/δ=(F^[j] 0-b)/δ
    rw [←he]

end GeneralMultibrot.ActualMarkedCriticalPhaseChart
