/- Actual arbitrary-degree Petersen–Ryd period equality: the
eventual ray period of ANY rational parameter phase accumulating
at a parabolic parameter equals the minimum immediate basin
period. No claim about the initial preperiod is made here. -/
module

public import GeneralMultibrot.ParabolicBasinPeriod
public import GeneralMultibrot.ParabolicPhasePeriod

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ParabolicBasinPeriod GeneralMultibrot.ParabolicPhasePeriod

namespace GeneralMultibrot.ActualParabolicPhasePeriod
set_option maxHeartbeats 750000

theorem actual_parabolic_cluster_has_exact_basin_period
    {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c u b : ℂ} (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    (hcl : c∈closure (phaseParameters d φ u))
    {N : ℕ} (hN : 0<N) (hfix : orbitPoint d c b N=b)
    (hpara : cycleMultiplier d c b N=1)
    {l q : ℕ} (hq : 0<q) (hper : u^(d^(l+q))=u^(d^l))
    (hmin : ∀ j : ℕ,0 < j → j < q → u^(d^(l+j))≠u^(d^l)) :
    c∈interior (filledJuliaSet d c) ∧ ∀ j : ℕ,
      (criticalIter d c)^[j] '' fatouComponent d c c=fatouComponent d c c ↔ q∣j := by
  obtain ⟨hcI,hperN,b',hfix',hμ',hconv⟩ :=
    actual_criticalValue_basin_converges hd hN hfix hpara
  obtain ⟨p,hp,hperiod⟩ := actual_component_min_period hd hcI hN hperN
  have hpN : p∣N := (hperiod N).mp hperN
  have hperp := (hperiod p).mpr dvd_rfl
  let f := criticalIter d c
  let U := fatouComponent d c c
  have hcU : c∈U := mem_connectedComponentIn hcI
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have hpMap : MapsTo (f^[p]) U U := fun w hw=>by
    have hh : f^[p] w∈f^[p] '' U := ⟨w,hw,rfl⟩
    rwa [hperp] at hh
  obtain ⟨g,hG,hMap,hCenter,hStep,hScale,hDisj⟩ :=
    parabolic_cluster_univalent_profiles hd C hc hu hcl hN hfix hpara hq hper
  let n := N*l
  have hn : l≤n := Nat.le_mul_of_pos_left l hN
  have hnU : f^[n] '' U=U := (hperiod n).mpr (by dsimp [n]; exact dvd_mul_of_dvd_left hpN _)
  have hnc : f^[n] c∈U := by
    have hh : f^[n] c∈f^[n] '' U := ⟨c,hcU,rfl⟩
    rwa [hnU] at hh
  have hncI : f^[n] c∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ hnc
  have hGmap : MapsTo (g n) profileDomain U := by
    have hpc : IsPreconnected (g n '' profileDomain) :=
      convex_profileDomain.isPreconnected.image _ (hG n).1.continuousOn
    have hin : g n '' profileDomain⊆interior (filledJuliaSet d c) := by
      rintro _ ⟨v,hv,rfl⟩; exact hMap n hv
    have hmem : f^[n] c∈g n '' profileDomain := ⟨1,one_mem_profileDomain,hCenter n⟩
    have hh := hpc.subset_connectedComponentIn hmem hin
    rw [← connectedComponentIn_eq (hnc : f^[n] c∈connectedComponentIn (interior (filledJuliaSet d c)) c)] at hh
    exact fun w hw=>hh ⟨w,hw,rfl⟩
  have hqp : u^(d^(n+q))=u^(d^n) := by simpa using phase_period_multiple hper hn 1
  have hk : g (n+q) 1∈U := by
    rw [hScale n q hqp 1 one_mem_profileDomain]
    exact hGmap (powScale_mem_profileDomain hd one_mem_profileDomain)
  have hqc : f^[q] (f^[n] c)∈U := by
    rw [← Function.iterate_add_apply,add_comm,← hCenter]
    exact hk
  have hperq : f^[q] '' U=U := by
    have h₁ : fatouComponent d c (f^[n] c)=U := (connectedComponentIn_eq hnc).symm
    have h₂ : fatouComponent d c (f^[q] (f^[n] c))=U := (connectedComponentIn_eq hqc).symm
    calc
      f^[q] '' U = f^[q] '' fatouComponent d c (f^[n] c) := by rw [h₁]
      _ = fatouComponent d c (f^[q] (f^[n] c)) := iterate_image_fatouComponent hd hncI q
      _ = U := h₂
  have hpq : p∣q := (hperiod q).mp hperq
  have hNq : 0<N*q := Nat.mul_pos hN hq
  have hPNq : p∣N*q := dvd_mul_of_dvd_left hpN _
  obtain ⟨hFixCommon,hMuCommon⟩ := multiplier_one_repeat (d:=d) hfix' hμ' q
  have hConvCommon : ∀ w∈U,Tendsto (fun j : ℕ=>(f^[N*q])^[j] w) atTop (𝓝 b') := by
    intro w hw
    have ht : Tendsto (fun j : ℕ=>q*j) atTop atTop :=
      tendsto_atTop_mono (fun j=>Nat.le_mul_of_pos_left j hq) tendsto_id
    have hh := (hconv w hw).comp ht
    refine hh.congr fun j=>?_
    change (f^[N])^[q*j] w=(f^[N*q])^[j] w
    rw [← Function.iterate_mul,← Function.iterate_mul,mul_assoc]
  obtain ⟨Ψ,hΨ,hShift,hFib⟩ :=
    actual_minimal_basin_abel hd hNq hp hPNq hcI hperp hFixCommon hMuCommon hConvCommon
  have hLe : q≤p := primitive_phase_period_le_basin_period hd hp hq hpq hn hper hmin hUo hpMap
    hΨ hShift (fun z hz w hw he=>(hFib z hz w hw).mp he) (hG n).1.continuousOn hGmap hStep hScale hDisj
  have he : p=q := le_antisymm (Nat.le_of_dvd hq hpq) hLe
  exact ⟨hcI,fun j=>he ▸ hperiod j⟩

end GeneralMultibrot.ActualParabolicPhasePeriod
