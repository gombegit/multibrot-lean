/-
Private GeneralMultibrot research development.
True normalized child disk continuation anchors the left-half-plane
Schottky ratio; actual center Frame supplies the uniform center bound.
-/
module
public import GeneralMultibrot.UnboundedActualCycLabels
public import GeneralMultibrot.UnboundedActualFrameRatio
public import GeneralMultibrot.UnboundedNearRatioAnchor
public import GeneralMultibrot.UnboundedCenterOmission
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualCycNearRatio
open UnboundedActualCycLabels UnboundedMarkedMultiplierCover
open UnboundedActualCenterFrame UnboundedActualFrameRatio UnboundedNearRatioAnchor
open UnboundedCuspTheory (CuspDegree)
open ElementarySchottkyConsequences
variable [Deg : CuspDegree]
set_option maxHeartbeats 1700000

/-- The true analytic labels on the entire conformal disk, chosen by
the actual log chart at an attracting radial anchor. -/
theorem actual_child_disk_anchored_mark {p k : ℕ} {c c₀ z₀ : ℂ} (hk : 2≤k)
    (A : HyperbolicMultiplierChart Deg.d (p*k) c) {R ε r : ℝ}
    (hε : 0<ε) (hεR : ε<R) (hr : 0≤r) (hr1 : r<1)
    {C Z : ℂ→ℂ}
    (hData : ∀ s∈logHalfPlane R,ExactPeriodicPoint Deg.d (C s) (Z s) (p*k))
    (hA : A.ψ (r:ℂ)=C (Real.log ε+Real.pi*Complex.I)) :
    ∃ O : ℂ→ℂ,AnalyticOnNhd ℂ O (ball 0 1) ∧ O (r:ℂ)=Z (Real.log ε+Real.pi*Complex.I) ∧
      ∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (O ζ) (p*k) := by
  have hAnchor : Real.log ε+Real.pi*Complex.I∈logHalfPlane R := by
    change ((Real.log ε:ℂ)+Real.pi*Complex.I).re<Real.log R
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero]
    exact Real.log_lt_log hε hεR
  have hrB : (r:ℂ)∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr];exact hr1
  have hmark := hData _ hAnchor
  rw [←hA] at hmark
  exact UnboundedCenterOmission.actual_periodic_branch_on_component_chart Deg.hd A hrB hmark

/-- Actual uniform ratio on the smaller log half-plane, with all
physical label identifications exposed. Degree and the chosen fixed
radial anchor are the only quantitative data beyond Frame C₁. -/
theorem actual_uniform_frame_log_ratio {C₁ ε r : ℝ} (hC₁ : 1≤C₁)
    (hε : 0<ε) (hε1 : ε<1) (hr : 0≤r) (hr1 : r<1) :
    ∃ K : ℝ,0<K ∧ ∀ {p k h : ℕ},2≤k→∀ {c₀ z₀ c : ℂ},
      ExactPeriodicPoint Deg.d c₀ z₀ p→IsPrimitiveRoot (cycleMultiplier Deg.d c₀ z₀ p) k→
      ∀ {C Z O : ℂ→ℂ} (A : HyperbolicMultiplierChart Deg.d (p*k) c),
      AnalyticOnNhd ℂ C (logHalfPlane (2*ε))→AnalyticOnNhd ℂ Z (logHalfPlane (2*ε))→
      p∣h→p*k∣k*h→
      (∀ s∈logHalfPlane (2*ε),ExactPeriodicPoint Deg.d (C s) (Z s) (p*k) ∧
        cycleMultiplier Deg.d (C s) (Z s) (p*k)=1+Complex.exp s ∧
        C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint Deg.d (C s) (Z s) h)→
      Tendsto C (comap Complex.re atBot) (𝓝 c₀)→Tendsto Z (comap Complex.re atBot) (𝓝 z₀)→
      AnalyticOnNhd ℂ O (ball 0 1)→
      (∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (O ζ) (p*k))→
      A.ψ (r:ℂ)=C (Real.log ε+Real.pi*Complex.I)→O (r:ℂ)=Z (Real.log ε+Real.pi*Complex.I)→
      ∀ F : Frame C₁,F.n=p*k→(h:ℤ)=F.h→
      (∃ a : ℤ,∀ i,F.w i=mark Deg.d (p*k) A.ψ O (i+a) 0)→
      ∀ i j,∀ s∈logHalfPlane ε,¬ ((p*k:ℕ):ℤ)∣j-i→
        ‖mark Deg.d (p*k) C Z (i+h) s-mark Deg.d (p*k) C Z i s‖≤
          K*‖mark Deg.d (p*k) C Z j s-mark Deg.d (p*k) C Z i s‖ := by
  obtain ⟨C₀,hC₀,hCenter⟩ := actual_frame_center_ratio hC₁
  obtain ⟨K,hK,hQ⟩ := prop_15_3_radial_anchor schottky C₀ ε r hε hε1 hr hr1
  refine ⟨K,hK,?_⟩
  intro p k h hk c₀ z₀ c hz hξ C Z O A hC hZ hph hkh hData hCto hZto hO hOm hA hOa F hFn hFh hFw i j s hs hij
  let n := p*k
  have hn : 0<n := Nat.mul_pos hz.1 (by omega)
  let ω := mark Deg.d n A.ψ O
  let w := mark Deg.d n C Z
  have hper : ∀ i,w (i+n)=w i := fun i=>by unfold w mark;rw [idx_period hn]
  have hωd : ∀ i,DifferentiableOn ℂ (ω i) (ball 0 1) := by
    intro i ζ hζ
    exact (AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>orbitPoint Deg.d v.1 v.2 (idx n i))
      (analyticAt_orbitPoint_joint Deg.d (idx n i) (A.ψ ζ,O ζ)) ((A.ψ_analytic ζ hζ).prod (hO ζ hζ)) rfl).differentiableAt.differentiableWithinAt
  have hωne : ∀ i j,∀ ζ∈ball (0:ℂ) 1,¬(n:ℤ)∣j-i→ω j ζ≠ω i ζ :=
    fun i j ζ hζ hij=>mark_ne (hOm ζ hζ) hij
  have hwd : ∀ i,∀ s : ℂ,s.re<Real.log (2*ε)→DifferentiableAt ℂ (w i) s :=
    fun i s hs=>(mark_analytic hC hZ i s hs).differentiableAt
  have hwne : ∀ i j,∀ s : ℂ,s.re<Real.log (2*ε)→¬(n:ℤ)∣j-i→w j s≠w i s :=
    fun i j s hs hij=>mark_ne (hData s hs).1 hij
  have hturn : ∀ i,∀ s : ℂ,s.re<Real.log (2*ε)→w i (s+2*Real.pi*Complex.I)=w (i+h) s := by
    intro i s hs
    change w i (s+logTurn)=w (i+h) s
    rw [show w (i+h) s=orbitPoint Deg.d (C s) (w i s) h from mark_add_nat (hData s hs).1 i h]
    unfold w mark
    rw [(hData s hs).2.2.1,(hData s hs).2.2.2,←orbitPoint_add,←orbitPoint_add,add_comm]
  have hglue : ∀ i,w i (Real.log ε+Real.pi*Complex.I)=ω i (r:ℂ) := by
    intro i
    unfold w ω mark
    rw [hA,hOa]
  obtain ⟨a,hFw⟩ := hFw
  have hctr : ∀ i j,¬(n:ℤ)∣j-i→ ‖ω (i+h) 0-ω i 0‖≤C₀*‖ω j 0-ω i 0‖ := by
    intro i j hij
    have hh := hCenter F h hFh (i-a) (j-a) (by rw [hFn,show j-a-(i-a)=j-i by ring];exact hij)
    simp only [hFw] at hh
    rw [show i-a+(h:ℤ)+a=i+h by ring,sub_add_cancel,sub_add_cancel] at hh
    exact hh
  have hLim : ∀ i j,¬(n:ℤ)∣j-i→∃ l,Tendsto (fun s=>(w (i+h) s-w i s)/(w j s-w i s)) (comap re atBot) (𝓝 l) :=
    fun i j hij=>actual_log_phase_ratio_int Deg.hd hk hz hξ (by positivity) hC hZ hph hkh hData hCto hZto hij
  exact hQ n k h ω w (by omega) (by exact_mod_cast hkh) hper hωd hωne hwd hwne hturn hglue hctr hLim i j s hs.le hij

end GeneralMultibrot.UnboundedActualCycNearRatio
