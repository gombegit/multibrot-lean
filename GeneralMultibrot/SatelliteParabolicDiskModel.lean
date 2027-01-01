/- Actual periodic critical Fatou return in degree d, including parabolic parameters.
No attracting fixed point in the basin is required. -/
module
public import GeneralMultibrot.ActualBasinBlaschke
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteParabolicDiskModel
set_option maxHeartbeats 1500000
theorem actual_periodic_basin_proper_radius {d p : ℕ} (hd : 2≤d) {c : ℂ}
    {z₀ a : ℂ} (hz₀ : z₀∈interior (filledJuliaSet d c)) (ha : a∈fatouComponent d c z₀) (hPer : (criticalIter d c)^[p] '' fatouComponent d c z₀=fatouComponent d c z₀)
    (G : BasinDisc (fatouComponent d c z₀) a)
    {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ s<1,∀ z∈ball (0:ℂ) 1,
      ‖G.φ ((criticalIter d c)^[p] (G.ψ z))‖≤r→‖z‖≤s := by
  let U := fatouComponent d c z₀
  let F := (criticalIter d c)^[p]
  have hF : MapsTo F U U := by
    intro w hw
    have he := mem_image_of_mem F hw
    change F '' U=U at hPer
    rwa [hPer] at he
  have hUc : IsCompact (closure U) := (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure
    (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c))
  have hUsub : U⊆interior (filledJuliaSet d c) := connectedComponentIn_subset _ _
  let K := G.ψ '' closedBall (0:ℂ) r
  have hK : IsCompact K := (isCompact_closedBall 0 r).image_of_continuousOn
    (G.ψholo.continuousOn.mono (closedBall_subset_ball hr'))
  have hKU : K⊆U := image_subset_iff.mpr (G.ψbij.mapsTo.mono (closedBall_subset_ball hr') subset_rfl)
  let C := closure U∩F⁻¹' K
  have hCc : IsCompact C := hUc.inter_right (hK.isClosed.preimage (iterate_holo d c p).continuous)
  have hCU : C⊆U := by
    intro z hz
    have hFz : F z∈interior (filledJuliaSet d c) := hUsub (hKU hz.2)
    have hzI : z∈interior (filledJuliaSet d c) := by
      change z∈(criticalIter d c)^[p] ⁻¹' interior (filledJuliaSet d c) at hFz
      rwa [iterate_preimage_interior hd c] at hFz
    have hcl : closure U⊆U∪(interior (filledJuliaSet d c))ᶜ := by
      simpa [U,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl z₀
    exact (hcl hz.1).resolve_right (fun h=>h hzI)
  have hCc' : IsCompact ((norm ∘ G.φ) '' C) := hCc.image_of_continuousOn
    ((G.normφ.differentiableOn.continuousOn.mono hCU).norm)
  have haImg : a∈F '' U := hPer.symm ▸ ha
  obtain ⟨z,hz,hza⟩ := haImg
  have hC0 : z∈C := by
    refine ⟨subset_closure hz,?_⟩
    change F z∈K
    rw [hza]
    exact ⟨0,mem_closedBall_self hr.le,G.ψ0⟩
  obtain ⟨s,⟨w,hw,rfl⟩,hs⟩ := hCc'.exists_isGreatest (Set.Nonempty.image (norm ∘ G.φ) ⟨z,hC0⟩)
  refine ⟨_,mem_ball_zero_iff.mp (G.normφ.mapsTo (hCU hw)),fun z hz hzr=>?_⟩
  have hψz : G.ψ z∈U := G.ψbij.mapsTo hz
  have hFz : F (G.ψ z)∈U := hF hψz
  have hzC : G.ψ z∈C := by
    refine ⟨subset_closure hψz,?_⟩
    change F (G.ψ z)∈G.ψ '' closedBall 0 r
    exact ⟨G.φ (F (G.ψ z)),mem_closedBall_zero_iff.mpr hzr,G.inv.2 hFz⟩
  have hle := hs (mem_image_of_mem (norm ∘ G.φ) hzC)
  change ‖G.φ (G.ψ z)‖≤_ at hle
  rwa [G.inv.1 hz] at hle

/-- On the actual critical phase of any minimal periodic Fatou cycle,
the normalized disk map is a Möbius map of the actual d-th power. -/
theorem actual_critical_periodic_blaschke {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈interior (filledJuliaSet d c))(hn:0<n)
    (hPer:(criticalIter d c)^[n] '' fatouComponent d c c=fatouComponent d c c)
    (hMin:∀ j:ℕ,0<j→j<n→(criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (G:BasinDisc (fatouComponent d c 0) 0):
    ∃ v χ:ℂ,‖v‖<1 ∧ ‖χ‖=1 ∧
      ∀ z∈ball (0:ℂ) 1,G.φ ((criticalIter d c)^[n] (G.ψ z))=m (-v) (χ*z^d) := by
  let U:=fatouComponent d c 0
  let V:=fatouComponent d c c
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let A:ℂ→ℂ:=(criticalIter d c)^[n-1]
  let D:=ball (0:ℂ) 1
  obtain ⟨h0,hA,_,_,_,_,_⟩:=criticalValue_firstReturn_prefix hd hc hn hPer hMin
  have hUo:IsOpen U:=fatouComponent_isOpen d c 0
  have hVo:IsOpen V:=fatouComponent_isOpen d c c
  have h0U:(0:ℂ)∈U:=mem_connectedComponentIn h0
  have hcV:c∈V:=mem_connectedComponentIn hc
  have hfv:(criticalIter d c) '' U=V:=by
    simpa [criticalIter,zero_pow (by omega : d≠0)] using image_fatouComponent hd h0
  have hF_eq (z:ℂ):F z=A (criticalIter d c z):=by
    dsimp [F,A]
    conv_lhs => rw [show n=(n-1)+1 by omega,Function.iterate_succ_apply]
  have hFimg:F '' U=U:=by
    rw [show F=A∘criticalIter d c by funext z;exact hF_eq z,image_comp,hfv]
    exact hA.image_eq
  have hF:MapsTo F U U:=fun z hz=>hFimg ▸ mem_image_of_mem F hz
  let v:=G.φ (F 0)
  have hvD:v∈D:=G.normφ.mapsTo (hF h0U)
  have hv:‖v‖<1:=mem_ball_zero_iff.1 hvD
  let B:ℂ→ℂ:=G.φ∘F∘G.ψ
  have hBh:DifferentiableOn ℂ B D:=G.normφ.differentiableOn.comp
    ((iterate_holo d c n).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
    (hF.comp G.ψbij.mapsTo)
  have hBm:MapsTo B D D:=G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  let H:ℂ→ℂ:=m v∘B
  have hHh:DifferentiableOn ℂ H D:=(m_holo hv).comp hBh hBm
  have hHm:MapsTo H D D:=(m_maps hv).comp hBm
  have hH0:H 0=0:=by
    change m v (G.φ (F (G.ψ 0)))=0
    rw [G.ψ0];exact m_self _
  have hHzero (z:ℂ)(hz:z∈D)(hz0:H z=0):z=0:=by
    have h1:B z=v:=m_inj hv (hBm hz) hvD (hz0.trans (m_self v).symm)
    have h2:F (G.ψ z)=F 0:=G.normφ.injOn (hF (G.ψbij.mapsTo hz)) (hF h0U) h1
    rw [hF_eq,hF_eq] at h2
    have hψU:=G.ψbij.mapsTo hz
    have hfvz:criticalIter d c (G.ψ z)∈V:=hfv ▸ mem_image_of_mem _ hψU
    have hfv0:criticalIter d c 0∈V:=hfv ▸ mem_image_of_mem _ h0U
    have h3:=hA.injOn hfvz hfv0 h2
    simp only [criticalIter,zero_pow (by omega : d≠0),zero_add,add_left_inj] at h3
    have hpow : G.ψ z ^ d=0 := add_right_cancel (h3.trans (zero_add c).symm)
    have h4:G.ψ z=0:=eq_zero_of_pow_eq_zero hpow
    exact G.ψbij.injOn hz (mem_ball_self one_pos) (h4.trans G.ψ0.symm)
  have hHord:analyticOrderAt H 0=(d:ℕ∞):=by
    let L:=G.ψ
    have hLa:AnalyticAt ℂ L 0:=G.ψholo.analyticAt (ball_mem_nhds (0:ℂ) one_pos)
    have hL0:L 0=0:=G.ψ0
    have hLd:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball G.ψholo G.ψbij.injOn (mem_ball_self (x:=(0:ℂ)) one_pos)
    have hLo:=hLa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL0 hLd
    let T:ℂ→ℂ:=fun w=>m v (G.φ (A (w+c)))
    let W: Set ℂ:={w|w+c∈V}
    have hT0:T 0=0:=by
      change m v (G.φ (A (0+c)))=0
      have he : A (0+c)=F 0 := by rw [zero_add,hF_eq]; simp [criticalIter,zero_pow (by omega : d≠0)]
      rw [he]
      exact m_self _
    have hW:MapsTo (fun w:ℂ=>w+c) W V:=fun _ h=>h
    have hWo:IsOpen W:=hVo.preimage (continuous_id.add continuous_const)
    have hAW:MapsTo (fun w:ℂ=>A (w+c)) W U:=hA.mapsTo.comp hW
    have hTm:DifferentiableOn ℂ T W:=(m_holo hv).comp
      (G.normφ.differentiableOn.comp ((iterate_holo d c (n-1)).differentiableOn.comp
        ((differentiable_id.add_const c).differentiableOn) (mapsTo_univ _ _)) hAW)
      (G.normφ.mapsTo.comp hAW)
    have hTi:InjOn T W:=(m_inj hv).comp (G.normφ.injOn.comp
      (hA.injOn.comp (fun x hx y hy he=>add_right_cancel he) hW) hAW) (G.normφ.mapsTo.comp hAW)
    have hW0:(0:ℂ)∈W:=by simpa [W] using hcV
    have hTa:=hTm.analyticAt (hWo.mem_nhds hW0)
    have hTd:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hWo hTm hTi hW0
    have hTo:=hTa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hT0 hTd
    let P:ℂ→ℂ:=fun z=>L z^d
    have hPa:AnalyticAt ℂ P 0:=hLa.pow d
    have hP0:P 0=0:=by simp [P,hL0,zero_pow (by omega : d≠0)]
    have hHEq:H=T∘P:=by
      funext z
      change m v (G.φ (F (G.ψ z)))=m v (G.φ (A (P z+c)))
      rw [hF_eq];rfl
    have hTa':AnalyticAt ℂ T (P 0):=by rwa [hP0]
    rw [hHEq,hTa'.analyticOrderAt_comp hPa,hP0,hTo,one_mul,show (fun z:ℂ=>P z-0)=P by funext z;simp]
    change analyticOrderAt (L^d) 0=(d:ℕ∞)
    rw [analyticOrderAt_pow hLa,hLo,nsmul_eq_mul,mul_one]
  have hProper (r:ℝ)(hr:0<r)(hr':r<1):∃ s<1,∀ z∈D,‖H z‖≤r→‖z‖≤s:=by
    obtain ⟨r₁,hr₁,hr₁',hR₁⟩:=m_small_preimage hv hr.le hr'
    obtain ⟨s,hs,hR⟩:=actual_periodic_basin_proper_radius hd h0 h0U hFimg G
      (show 0<max r₁ (1/2) by positivity) (max_lt hr₁' (by norm_num))
    refine ⟨s,hs,fun z hz hzr=>hR z hz ?_⟩
    exact (hR₁ (B z) (hBm hz) hzr).trans (le_max_left _ _)
  obtain ⟨χ,hχ,hPow⟩:=proper_disk_single_zero_power (by omega : 0<d) hHh hHm hHord hHzero hProper
  refine ⟨v,χ,hv,hχ,fun z hz=>?_⟩
  change B z=m (-v) (χ*z^d)
  rw [←hPow z hz]
  change B z=m (-v) (m v (B z))
  rw [m_inv hv (hBm hz)]

end GeneralMultibrot.SatelliteParabolicDiskModel
