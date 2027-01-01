/- Private GeneralMultibrot research development.
Nondegenerate normal family for actual normalized critical basin maps.
Koebe gives normality and the physical trapping phase disks exclude a
constant limit. This introduces no uniform chart-size assumption. -/
module
public import GeneralMultibrot.UnboundedPhaseVisits
public import GeneralMultibrot.UnboundedKoebeGrowth
public import GeneralMultibrot.RayNormalFamily

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedPhaseChart GeneralMultibrot.UnboundedBasinTransfer
namespace GeneralMultibrot.ActualVisitNormalFamily
set_option maxHeartbeats 800000

theorem actual_basin_normal_family {ι : Type*} (U : Ultrafilter ι)
    {a : ι→ℝ} {Rj Φj Ψj : ι→ℂ→ℂ}
    (ha0 : Tendsto a U (𝓝 0)) (ha : ∀ᶠ j in U, -1<a j ∧ a j<0)
    (hR : ∀ᶠ j in U, Differentiable ℂ (Rj j) ∧ Rj j 0=0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField U univ)
    (hChart : ∀ᶠ j in U, DifferentiableOn ℂ (Φj j) unitDisk ∧
      InjOn (Φj j) unitDisk ∧ Φj j 0=0 ∧ (1:ℂ)∉Φj j '' unitDisk)
    (hBasinInv : ∀ᶠ j in U,
      DifferentiableOn ℂ (Ψj j) (immediateBasin (Rj j)) ∧ Ψj j 0=0 ∧
      MapsTo (Ψj j) (immediateBasin (Rj j)) unitDisk ∧
      ∀ x∈immediateBasin (Rj j), Φj j (Ψj j x)=x) :
    ∃ Φ : ℂ→ℂ, TendstoLocallyUniformlyOn Φj Φ U unitDisk ∧ deriv Φ 0≠0 := by
  have hOpen : IsOpen unitDisk := isOpen_ball
  have hD0 : (0:ℂ)∈unitDisk := mem_ball_self one_pos
  have hbound : ∀ᶠ j in U, ‖deriv (Φj j) 0‖≤4 := by
    filter_upwards [hChart] with j hj
    by_contra! h
    have hQ := KoebeQuarter.quarter hj.1 hj.2.1
    have hm : (1:ℂ)∈ball (Φj j 0) (‖deriv (Φj j) 0‖/4) := by
      rw [hj.2.2.1,mem_ball_zero_iff,norm_one]
      linarith
    exact hj.2.2.2 (hQ hm)
  obtain ⟨Φ,hΦd,hΦconv⟩ := RayNormalFamily.montel (𝒰:=U) (F:=Φj) hOpen (by
    intro w hw
    have hwN : ‖w‖<1 := mem_ball_zero_iff.1 hw
    let s := (1+‖w‖)/2
    let r := (1-‖w‖)/2
    have hs : s<1 := by dsimp [s];linarith
    have hs0 : 0≤s := by dsimp [s];positivity
    have hr : 0<r := by dsimp [r];linarith
    have hsub : ∀ z∈ball w r, ‖z‖≤s := by
      intro z hz
      have h := mem_ball_iff_norm.1 hz
      have hn : ‖z‖≤‖w‖+‖z-w‖ := by
        calc ‖z‖=‖w+(z-w)‖ := by congr 1;ring
             _≤_ := norm_add_le _ _
      dsimp [s,r] at *
      linarith
    have hsubD : ball w r⊆unitDisk := fun z hz=>mem_ball_zero_iff.2 ((hsub z hz).trans_lt hs)
    refine ⟨r,hr,4/(1-s)^2,?_⟩
    filter_upwards [hChart,hbound] with j hj hjB
    refine ⟨hj.1.mono hsubD,?_⟩
    intro z hz
    have hzS := hsub z hz
    have hzN := hzS.trans_lt hs
    have h := UnboundedKoebeGrowth.growth hj.1 hj.2.1 hzN
    rw [hj.2.2.1,sub_zero] at h
    refine h.trans ?_
    have hden0 : 0<(1-s)^2 := by positivity
    have hden1 : 0<(1-‖z‖)^2 := by positivity
    have hden : (1-s)^2≤(1-‖z‖)^2 := by nlinarith
    calc
      ‖deriv (Φj j) 0‖ * ‖z‖ / (1-‖z‖)^2 ≤ 4 / (1-‖z‖)^2 := by
        apply (div_le_div_iff_of_pos_right hden1).2
        nlinarith [mul_nonneg (show 0≤‖deriv (Φj j) 0‖ from norm_nonneg _) (show 0≤1-‖z‖ by linarith)]
      _ ≤ 4/(1-s)^2 := by gcongr)
  have hΦ0 : Φ 0=0 := tendsto_nhds_unique (hΦconv.tendsto_at hD0)
    (tendsto_const_nhds.congr' (hChart.mono fun j hj=>hj.2.2.1.symm))
  have hImg := source_limit_phase_disk_in_image ha0 ha hR hRfield (hΦd.analyticOnNhd hOpen) hΦconv hBasinInv
  refine ⟨Φ,hΦconv,?_⟩
  intro hzero
  have hDlim : Tendsto (fun j=>deriv (Φj j) 0) U (𝓝 (deriv Φ 0)) :=
    (hΦconv.deriv (hChart.mono fun _ hj=>hj.1) hOpen).tendsto_at hD0
  obtain ⟨z,hz,he⟩ := hImg (1/2:ℂ) (by norm_num)
  have hzN : ‖z‖<1 := mem_ball_zero_iff.1 hz
  have hLim := ((hΦconv.tendsto_at hz).sub (hΦconv.tendsto_at hD0)).norm
  have hRight : Tendsto (fun j=>‖deriv (Φj j) 0‖ * ‖z‖ / (1-‖z‖)^2) U (𝓝 (0:ℝ)) := by
    rw [hzero] at hDlim
    simpa using (hDlim.norm.mul_const ‖z‖).div_const ((1-‖z‖)^2)
  have hL := le_of_tendsto_of_tendsto hLim hRight (hChart.mono fun _ hj=>
    UnboundedKoebeGrowth.growth hj.1 hj.2.1 hzN)
  rw [hΦ0,sub_zero,he] at hL
  have he0 : inversePhase (1/2:ℂ)=0 := norm_eq_zero.mp (le_antisymm hL (norm_nonneg _))
  have hread := inversePhase_readout (w:= (1/2:ℂ)) (by norm_num)
  rw [he0,phaseReadout_zero] at hread
  norm_num at hread

end GeneralMultibrot.ActualVisitNormalFamily
