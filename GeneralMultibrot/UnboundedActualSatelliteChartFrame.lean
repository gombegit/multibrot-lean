/-
Private GeneralMultibrot research development.
Actual marked satellite data and actual physical center Frame give
uniform visit data with the genuine degree-d child parameter chart.
The chart is patched only away from the local root for wake use.
-/
module
public import GeneralMultibrot.UnboundedActualSatelliteFromFrame
public import GeneralMultibrot.UnboundedActualCenterLabelShift
public import GeneralMultibrot.ActualPositiveRadialRoot
public import GeneralMultibrot.UnboundedNearParameterThree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSatelliteChartFrame
open UnboundedCuspTheory (CuspDegree)
open UnboundedMarkedMultiplierCover UnboundedActualCycLabels
open UnboundedActualCenterFrame UnboundedActualCycNearRatio
open UnboundedActualSatelliteFromFrame UnboundedActualCenterLabelShift
open ActualMultiplierContinuousPatch ActualPositiveRadialRoot UnboundedNearParameterThree
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000

theorem actual_satellite_chart_frame {C₁ R ρ σ : ℝ} (hC₁ : 1≤C₁) (hR : 0<R) (hρ : 0<ρ) (hσ : 0<σ) :
    ∃ ε K : ℝ,0<ε ∧ ε<1/2 ∧ 2*ε<R ∧ ε<ρ ∧ 0<K ∧
      ∀ {p k h : ℕ},2≤k → ∀ {c₀ z₀ c : ℂ},
      ExactPeriodicPoint Deg.d c₀ z₀ p → IsPrimitiveRoot (cycleMultiplier Deg.d c₀ z₀ p) k →
      ∀ {C Z P : ℂ→ℂ} (A : HyperbolicMultiplierChart Deg.d (p*k) c),
      AnalyticOnNhd ℂ C (logHalfPlane R) → AnalyticOnNhd ℂ Z (logHalfPlane R) →
      p∣h → p*k∣k*h → (∀ j : ℕ, 0 < j → j < k → ¬ p*k∣j*h) →
      (∀ s∈logHalfPlane R,ExactPeriodicPoint Deg.d (C s) (Z s) (p*k) ∧
        cycleMultiplier Deg.d (C s) (Z s) (p*k)=1+Complex.exp s ∧
        C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint Deg.d (C s) (Z s) h) →
      Tendsto C (comap Complex.re atBot) (𝓝 c₀) → Tendsto Z (comap Complex.re atBot) (𝓝 z₀) →
      (∀ j < p*k,∀ x : ℂ,Tendsto (fun s : ℂ=>
        let z := orbitPoint Deg.d (C s) (Z s) j
        let δ := orbitPoint Deg.d (C s) (Z (s+logTurn)) j-z
        let y := z+δ*x
        (orbitPoint Deg.d (C s) y (p*k)-y)/(δ*Complex.exp s))
        (comap re atBot)
        (𝓝 (UnboundedDirectedParabolicLimit.directedPetal k (Complex.exp (logTurn/(k:ℂ))) x))) →
      P 1=c₀ → AnalyticOnNhd ℂ P (ball 1 ρ) →
      EqOn (fun ζ : ℂ=>P (ζ^(Deg.d-1))) A.ψ (ball 1 σ∩ball 0 1) →
      (∀ s∈logHalfPlane (2*ε),C s=P (1+Complex.exp s)) →
      ∀ F : Frame C₁,F.n=p*k → (h:ℤ)=F.h →
      (∀ i,F.w i=orbitPoint Deg.d A.center 0 (idx (p*k) i)) →
      ∃ Y : Visits.Sat K (Real.log ε),Y.n=p*k ∧ Y.k=k ∧ Y.h=h ∧ Y.c=C ∧
        EqOn Y.ψ P (ball 1 ε) ∧ ContinuousOn Y.ψ (ball 0 1) ∧
        Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1 ∧ Y.ψ 0=A.ψ 0 ∧
        (∀ u : ℝ,0<u→u<1→1-u<ε→Y.ψ (u:ℂ)=A.ψ ((u^((1:ℝ)/((Deg.d-1:ℕ):ℝ)) :ℝ):ℂ)) ∧
        ∃ j : ℕ,j<p*k ∧ ∀ i,Y.w i=mark Deg.d (p*k) C Z (i+j) := by
  obtain ⟨η,hη,hSat⟩ := actual_satellite_from_frame hC₁
  obtain ⟨ηr,hηr,hηr2,hRad⟩ := actual_uniform_positive_radial_identity Deg.hd hσ
  obtain ⟨ηp,hηp,hηp2,hPatch⟩ := actual_uniform_continuous_multiplier_patch Deg.hd hσ
  let ε := min η (min ηr (min ηp (min ρ (min (R/2) (1/2:ℝ)))))/2
  have hε : 0<ε := by dsimp [ε];positivity
  have hεη : ε≤η := by have h:=min_le_left η (min ηr (min ηp (min ρ (min (R/2) (1/2:ℝ)))));dsimp [ε] at *;linarith
  have hεr : ε<ηr := by
    have H := (min_le_right η (min ηr (min ηp (min ρ (min (R/2) (1/2:ℝ)))))).trans (min_le_left ηr _)
    dsimp [ε] at *;linarith
  have hεp : ε<ηp := by
    have H := (min_le_right η (min ηr (min ηp (min ρ (min (R/2) (1/2:ℝ)))))).trans ((min_le_right ηr _).trans (min_le_left ηp _))
    dsimp [ε] at *;linarith
  have hερ : ε<ρ := by
    have H := (min_le_right η (min ηr (min ηp (min ρ (min (R/2) (1/2:ℝ)))))).trans ((min_le_right ηr _).trans ((min_le_right ηp _).trans (min_le_left ρ _)))
    dsimp [ε] at *;linarith
  have hεR : 2*ε<R := by
    have H := (min_le_right η (min ηr (min ηp (min ρ (min (R/2) (1/2:ℝ)))))).trans ((min_le_right ηr _).trans ((min_le_right ηp _).trans ((min_le_right ρ _).trans (min_le_left (R/2) (1/2:ℝ)))))
    dsimp [ε] at *;linarith
  have hε2 : ε<1/2 := hεr.trans_le hηr2
  let r := (1-ε)^((1:ℝ)/((Deg.d-1:ℕ):ℝ))
  have hD : 0<((Deg.d-1:ℕ):ℝ) := by exact_mod_cast (show 0<Deg.d-1 from by have := Deg.hd;omega)
  have ht : 0<(1:ℝ)/((Deg.d-1:ℕ):ℝ) := one_div_pos.mpr hD
  have hbase : 0<1-ε := by linarith
  have hr : 0<r := Real.rpow_pos_of_pos hbase _
  have hr1 : r<1 := Real.rpow_lt_one hbase.le (by linarith) ht
  obtain ⟨K,hK,hBuild⟩ := hSat ε hε hεη r hr.le hr1
  refine ⟨ε,K,hε,hε2,hεR,hερ,hK,?_⟩
  intro p k h hk c₀ z₀ c hz hξ C Z P A hC hZ hph hkh hord hData hCto hZto hDir hP1 hP hEq hCeq F hFn hFh hFw
  obtain ⟨ψ,hψP,hψc,hψim,hψ0⟩ := hPatch P A.ψ A.ψ_analytic.continuousOn hEq
  obtain ⟨_,_,hRadEq⟩ := hRad P A.ψ hEq ε hε hεr
  have hn : 2≤p*k := by nlinarith [Nat.mul_le_mul_right k hz.1]
  have hsub : logHalfPlane (2*ε)⊆logHalfPlane R := by
    intro s hs
    exact lt_trans hs (Real.log_lt_log (by positivity) hεR)
  have hAnchor : Real.log ε+Real.pi*Complex.I∈logHalfPlane (2*ε) := by
    change ((Real.log ε:ℂ)+Real.pi*Complex.I).re<Real.log (2*ε)
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
    exact Real.log_lt_log hε (by linarith)
  have hExp : Complex.exp ((Real.log ε:ℂ)+Real.pi*Complex.I)=-(ε:ℂ) := by
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hε,Complex.exp_pi_mul_I,mul_neg_one]
  have hA : A.ψ (r:ℂ)=C (Real.log ε+Real.pi*Complex.I) := by
    rw [hCeq _ hAnchor,hExp,←sub_eq_add_neg]
    exact hRadEq.symm
  obtain ⟨O,hO,hOa,hOm⟩ := actual_child_disk_anchored_mark (c₀:=c₀) (z₀:=z₀) hk A hε (by linarith : ε<2*ε) hr.le hr1
    (fun s hs=>(hData s (hsub hs)).1) hA
  have hrB : (r:ℂ)∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.le];exact hr1
  have hrA : ‖cycleMultiplier Deg.d (A.ψ (r:ℂ)) (O (r:ℂ)) (p*k)‖<1 := by
    rw [hA,hOa,(hData _ (hsub hAnchor)).2.1,hExp,←sub_eq_add_neg,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-ε)]
    linarith
  obtain ⟨a,ha⟩ := actual_anchored_center_labels_shift Deg.hd A hO hOm hrB hrA
  have hShift : ∃ a : ℤ,∀ i,F.w i=mark Deg.d (p*k) A.ψ O (i+a) 0 := ⟨a,fun i=>(hFw i).trans (ha i)⟩
  have hψPε : EqOn ψ P (ball (1:ℂ) ε) := hψP.mono (ball_subset_ball hεp.le)
  have hψd : DifferentiableOn ℂ ψ (ball (1:ℂ) ε) := (hP.differentiableOn.mono (ball_subset_ball hερ.le)).congr hψPε
  have hψ1 : ψ 1=c₀ := (hψPε (mem_ball_self hε)).trans hP1
  have hc : ∀ s∈logHalfPlane ε,C s=ψ (1+Complex.exp s) := by
    intro s hs
    have hs' : s∈logHalfPlane (2*ε) := lt_trans hs (Real.log_lt_log hε (by linarith))
    have hμ : 1+Complex.exp s∈ball (1:ℂ) ε := by
      rw [mem_ball_iff_norm,add_sub_cancel_left,norm_exp]
      exact (Real.exp_lt_exp.2 hs).trans_eq (Real.exp_log hε)
    rw [hCeq s hs',hψPε hμ]
  have hψnorm : ∀ μ∈ball (1:ℂ) ε,‖ψ μ‖≤3 := by
    intro μ hμ
    have hμN := mem_ball_iff_norm.1 hμ
    have hμ2 : ‖μ‖≤2 := by
      have hh := norm_add_le (μ-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at hh
      linarith
    rcases eq_or_ne μ 1 with rfl|hμ1
    · rw [hψ1]
      apply near_parameter_le_three Deg.hd hn (z:=z₀)
      · exact ⟨Nat.mul_pos hz.1 (by omega),(show IsPeriodicPt (criticalIter Deg.d c₀) p z₀ from hz.periodic.2).mul_const k⟩
      · rw [cycleMultiplier_period_mul hz.periodic,hξ.pow_eq_one,norm_one];norm_num
    · let s := Complex.log (μ-1)
      have hμne := sub_ne_zero.2 hμ1
      have hs : s∈logHalfPlane ε := (logHalfPlane_mem_iff hε _).2 (by unfold s;rw [Complex.exp_log hμne];exact hμN)
      have hs' : s∈logHalfPlane R := lt_trans hs (Real.log_lt_log hε (by linarith))
      have hμs : 1+Complex.exp s=μ := by unfold s;rw [Complex.exp_log hμne];ring
      have hcs := hc s hs
      rw [hμs] at hcs
      have hp := (hData s hs').1.periodic
      have hm := (hData s hs').2.1
      rw [hμs,hcs] at hm
      rw [hcs] at hp
      exact near_parameter_le_three Deg.hd hn hp (by rw [hm];exact hμ2)
  obtain ⟨Y,hnY,hkY,hhY,hcY,hψY,hYshift⟩ := hBuild hk hz hξ A (hC.mono hsub) (hZ.mono hsub) hph hkh hord
    (fun s hs=>hData s (hsub hs)) hCto hZto hDir hO hOm hA hOa hψd hc hψnorm hψ1 F hFn hFh hShift
  refine ⟨Y,hnY,hkY,hhY,hcY,by rw [hψY];exact hψPε,by rw [hψY];exact hψc,by rw [hψY];exact hψim,by rw [hψY];exact hψ0,?_,hYshift⟩
  intro u hu hu1 huε
  have hδ : 0<1-u := by linarith
  obtain ⟨_,_,hId⟩ := hRad P A.ψ hEq (1-u) hδ (huε.trans hεr)
  have hU : (u:ℂ)∈ball (1:ℂ) ε := by
    rw [mem_ball_iff_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : u-1≤0)]
    linarith
  rw [hψY,hψPε hU]
  have hId' : P (u:ℂ)=A.ψ ((u^((1:ℝ)/((Deg.d-1:ℕ):ℝ)):ℝ):ℂ) := by
    convert hId using 2 <;> push_cast <;> ring
  exact hId' 

end GeneralMultibrot.UnboundedActualSatelliteChartFrame
