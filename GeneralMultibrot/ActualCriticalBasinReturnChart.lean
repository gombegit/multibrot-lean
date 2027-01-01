/- Private GeneralMultibrot research development.
Exact critical-point basin chart for a positive attracting cycle.
The chart is a physical biholomorphism of the actual Fatou component. -/
module
public import GeneralMultibrot.ActualComplexReturnChart
public import GeneralMultibrot.ActualFirstReturnLifting

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.ActualRadialModelData
open GeneralMultibrot.ActualFirstReturnLifting GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualComplexReturnChart GeneralMultibrot.UnboundedComplexTransfer
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.BasinCriticalRadius GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualCriticalBasinReturnChart
set_option maxHeartbeats 1500000

theorem actual_critical_basin_return_chart {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈interior (filledJuliaSet d c)) (hp:0<p)
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin:∀ j:ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (ha:a∈fatouComponent d c c) (hfix:(criticalIter d c)^[p] a=a)
    {t:ℝ} (ht:0<t) (ht':t<1) (hμ:cycleMultiplier d c a p=(t:ℂ)) :
    let D := ball (0:ℂ) 1
    let C := fatouComponent d c 0
    let A := (criticalIter d c)^[p-1]
    let F := (criticalIter d c)^[p]
    ∃ r:ℝ,0<r ∧ r<1 ∧ t=BasinCriticalRadius.criticalMultiplier d r ∧
      ∃ Φ Ψ : ℂ→ℂ, DifferentiableOn ℂ Φ D ∧ DifferentiableOn ℂ Ψ C ∧
        BijOn Φ D C ∧ BijOn Ψ C D ∧ InvOn Ψ Φ D C ∧
        Φ 0=A a ∧ Φ (r:ℂ)=0 ∧ MapsTo (complexReturn d (r:ℂ)) D D ∧
        ∀ x∈D,F (Φ x)=Φ (complexReturn d (r:ℂ) x) := by
  intro D C A F
  let U := fatouComponent d c c
  have hUo : IsOpen U := fatouComponent_isOpen d c c
  have hF : MapsTo F U U := by
    intro w hw
    have h := mem_image_of_mem F hw
    rwa [show F '' U=U from hU] at h
  obtain ⟨G⟩ := fatou_basin_disc hd c a (connectedComponentIn_subset _ _ ha)
  have hUC : fatouComponent d c a=U := (connectedComponentIn_eq ha).symm
  rw [hUC] at G
  obtain ⟨u,v,χ,hu,hv,hχ,hvC,hcrit,hV,hEq⟩ := actual_return_blaschke hd hc hp hU hmin ha hfix G
  let η := u/(‖u‖:ℂ)
  obtain ⟨hr,hη,huη,hvη,hχη⟩ := actual_positive_factor_direction hd hU hfix ht hμ G hu hv hχ hV hEq
  obtain ⟨_,htEq,_⟩ := selected_positive_return_boundary_mark hd hc hp hU hmin ha hfix ht ht' hμ G hu hcrit
  have hηnz : η≠0 := by intro he; change ‖η‖=1 at hη; rw [he,norm_zero] at hη; norm_num at hη
  have hMd : MapsTo (fun z:ℂ=>η*z) D D := by
    intro z hz
    change η*z∈ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul]
    exact mem_ball_zero_iff.mp hz
  have hMb : BijOn (fun z:ℂ=>η*z) D D := by
    refine ⟨hMd,?_,?_⟩
    · intro x hx y hy he; exact mul_left_cancel₀ hηnz he
    · intro y hy
      refine ⟨η⁻¹*y,?_,?_⟩
      · change η⁻¹*y∈ball (0:ℂ) 1
        rw [mem_ball_zero_iff,norm_mul,norm_inv,hη,inv_one,one_mul]
        exact mem_ball_zero_iff.mp hy
      · change η*(η⁻¹*y)=y
        rw [←mul_assoc,mul_inv_cancel₀ hηnz,one_mul]
  obtain ⟨_,hA,I,hI,hIm,hIL,hIR⟩ := criticalValue_firstReturn_prefix hd hc hp hU hmin
  let Φ : ℂ→ℂ := fun z=>A (G.ψ (η*z))
  have hΦb : BijOn Φ D C := hA.comp (G.ψbij.comp hMb)
  have hΦh : DifferentiableOn ℂ Φ D :=
    (iterate_holo d c (p-1)).differentiableOn.comp
      (G.ψholo.comp (by fun_prop : DifferentiableOn ℂ (fun z:ℂ=>η*z) D) hMd)
      (mapsTo_univ _ _)
  let Ψ := invFunOn Φ D
  have hΨh : DifferentiableOn ℂ Ψ C := by
    have h := DifferentiableOn.invFunOn hΦh (show IsOpen D from isOpen_ball) hΦb.injOn
    rwa [hΦb.image_eq] at h
  have hΨb : BijOn Ψ C D := hΦb.symm hΦb.invOn_invFunOn.symm
  have hInv : InvOn Ψ Φ D C := hΦb.invOn_invFunOn
  have hΦ0 : Φ 0=A a := by simp [Φ,G.ψ0]
  have hΦr : Φ (‖u‖:ℂ)=0 := by
    change A (G.ψ (η*(‖u‖:ℂ)))=0
    rw [← huη]
    exact hcrit
  have hConj := exact_complex_return_conjugacy (d:=d) hη huη hvη hχη hEq
  have hRet : MapsTo (complexReturn d (‖u‖:ℂ)) D D := by
    intro x hx
    have hm := G.normφ.mapsTo (hF (G.ψbij.mapsTo (hMd hx)))
    rw [hConj x hx] at hm
    change complexReturn d (‖u‖:ℂ) x∈ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul] at hm
    exact mem_ball_zero_iff.mpr hm
  refine ⟨‖u‖,hr,hu,htEq,Φ,Ψ,hΦh,hΨh,hΦb,hΨb,hInv,hΦ0,hΦr,hRet,?_⟩
  intro x hx
  have he : F (G.ψ (η*x))=G.ψ (η*complexReturn d (‖u‖:ℂ) x) := by
    have h := hConj x hx
    rw [← h]
    exact (G.inv.2 (hF (G.ψbij.mapsTo (hMd hx)))).symm
  change F (A (G.ψ (η*x)))=A (G.ψ (η*complexReturn d (‖u‖:ℂ) x))
  have hcomm : Function.Commute F A := Function.Commute.iterate_iterate_self _ _ _
  rw [hcomm (G.ψ (η*x)),he]

end GeneralMultibrot.ActualCriticalBasinReturnChart
