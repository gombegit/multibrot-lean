/-
Private general-degree Multibrot development.
Descend the actual global marked satellite logarithmic charts to an
actual nondegenerate analytic power germ at the left end.
-/
module
public import GeneralMultibrot.UnboundedSatelliteGermNondegenerate
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualLogGerm
open UnboundedMarkedMultiplierCover UnboundedSatelliteGermNondegenerate
open ElementarySchottkyConsequences
set_option maxHeartbeats 1800000

lemma log_power_tends_zero {k : ℕ} (hk : 0<k) :
    Tendsto (fun s : ℂ=>Complex.exp (s/(k:ℂ))) (comap Complex.re atBot)
      (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,Eventually.of_forall (fun _=>Complex.exp_ne_zero _)⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE : ∀ᶠ s : ℂ in comap Complex.re atBot,s.re<(k:ℝ)*Real.log ε :=
    tendsto_comap.eventually_lt_atBot _
  filter_upwards [hE] with s hs
  rw [dist_zero_right,Complex.norm_exp,Complex.div_natCast_re,← Real.exp_log hε,Real.exp_lt_exp]
  exact (div_lt_iff₀ (by positivity : 0<(k:ℝ))).2 (by rwa [mul_comm])

theorem actual_log_germ_nondegenerate {d p k h : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {R : ℝ} (hR : 0<R) {C Z : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (logHalfPlane R)) (hZ : AnalyticOnNhd ℂ Z (logHalfPlane R))
    (hkh : p*k∣k*h)
    (hMark : ∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
      cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
      C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h)
    (hCto : Tendsto C (comap Complex.re atBot) (𝓝 c₀))
    (hZto : Tendsto Z (comap Complex.re atBot) (𝓝 z₀)) :
    ∃ c z : ℂ→ℂ,AnalyticAt ℂ c 0 ∧ AnalyticAt ℂ z 0 ∧ c 0=c₀ ∧ z 0=z₀ ∧
      deriv c 0=0 ∧ deriv z 0≠0 ∧
      ∀ s∈logHalfPlane R,c (Complex.exp (s/(k:ℂ)))=C s ∧ z (Complex.exp (s/(k:ℂ)))=Z s := by
  have hk0 : 0<k := by omega
  have hkC : (k:ℂ)≠0 := Nat.cast_ne_zero.2 hk0.ne'
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 hk0
  have hshift : ∀ (m : ℕ) (s : ℂ),s∈logHalfPlane R→s+logTurn*m∈logHalfPlane R := by
    intro m s hs
    change (s+logTurn*m).re<Real.log R
    change s.re<Real.log R at hs
    simpa [logTurn,Complex.mul_re,Complex.mul_im] using hs
  have hturn : ∀ (m : ℕ) (s : ℂ),s∈logHalfPlane R→
      C (s+logTurn*m)=C s ∧ Z (s+logTurn*m)=orbitPoint d (C s) (Z s) (m*h) := by
    intro m
    induction m with
    | zero => intro s hs;simp
    | succ m ih =>
      intro s hs
      have hs' := hshift m s hs
      have hh := hMark _ hs'
      have he : s+logTurn*(m+1:ℕ)=s+logTurn*m+logTurn := by push_cast;ring
      rw [he,hh.2.2.1,hh.2.2.2,(ih s hs).1,(ih s hs).2,←orbitPoint_add]
      rw [show h+m*h=(m+1)*h by ring]
      exact ⟨rfl,rfl⟩
  have hCper : ∀ s : ℂ,s.re<Real.log R→C (s+2*π*I*k)=C s := by
    intro s hs
    exact (hturn k s hs).1
  have hZper : ∀ s : ℂ,s.re<Real.log R→Z (s+2*π*I*k)=Z s := by
    intro s hs
    have hh := (hturn k s hs).2
    obtain ⟨m,hm⟩ := hkh
    rw [hm] at hh
    exact hh.trans ((show IsPeriodicPt (criticalIter d (C s)) (p*k) (Z s) from (hMark s hs).1.periodic.2).mul_const m)
  obtain ⟨c,hcd,hc0,hce⟩ := exists_cusp hk0 (Λ:=Real.log R)
    (fun s hs=>(hC s hs).differentiableAt) hCper hCto
  obtain ⟨z,hzd,hz0,hze⟩ := exists_cusp hk0 (Λ:=Real.log R)
    (fun s hs=>(hZ s hs).differentiableAt) hZper hZto
  let r := Real.exp (Real.log R/(k:ℝ))
  have hr : 0<r := Real.exp_pos _
  have hcA := hcd.analyticAt (ball_mem_nhds _ hr)
  have hzA := hzd.analyticAt (ball_mem_nhds _ hr)
  let ω := Complex.exp (logTurn/(k:ℂ))
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk0.ne'
  have hCoord : ∀ t∈ball (0:ℂ) r,t≠0→
      ∃ s∈logHalfPlane R,Complex.exp (s/(k:ℂ))=t ∧
        Complex.exp s=t^k ∧ Complex.exp ((s+logTurn)/(k:ℂ))=ω*t := by
    intro t ht ht0
    let s := (k:ℂ)*Complex.log t
    have hlog : Real.log ‖t‖<Real.log R/(k:ℝ) := by
      rw [←Real.log_exp (Real.log R/(k:ℝ))]
      exact Real.log_lt_log (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht)
    have hs : s∈logHalfPlane R := by
      change s.re<Real.log R
      unfold s
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.log_re]
      have hh := (lt_div_iff₀ hkR).1 hlog
      linarith
    have hS : s/(k:ℂ)=Complex.log t := by unfold s;field_simp
    have he : Complex.exp (s/(k:ℂ))=t := by rw [hS,Complex.exp_log ht0]
    refine ⟨s,hs,he,?_,?_⟩
    · rw [←he,←Complex.exp_nat_mul,show (k:ℂ)*(s/(k:ℂ))=s by field_simp]
    · rw [add_div,Complex.exp_add,he,mul_comm]
  have hGturn : ∀ᶠ t in 𝓝[≠] (0:ℂ),c (ω*t)=c t := by
    filter_upwards [(show ∀ᶠ t in 𝓝 (0:ℂ),t∈ball (0:ℂ) r from ball_mem_nhds _ hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
    obtain ⟨s,hs,he,_,he'⟩ := hCoord t ht ht0
    have hs' := hshift 1 s hs
    simp only [Nat.cast_one,mul_one] at hs'
    rw [←he',hce _ hs',(hMark s hs).2.2.1,←he,hce _ hs]
  have hGloc : ∀ᶠ t in 𝓝[≠] (0:ℂ),ExactPeriodicPoint d (c t) (z t) (p*k) ∧
      cycleMultiplier d (c t) (z t) (p*k)=1+t^k := by
    filter_upwards [(show ∀ᶠ t in 𝓝 (0:ℂ),t∈ball (0:ℂ) r from ball_mem_nhds _ hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
    obtain ⟨s,hs,he,he',_⟩ := hCoord t ht ht0
    have hCeq : c t=C s := by rw [←he,hce _ hs]
    have hZeq : z t=Z s := by rw [←he,hze _ hs]
    rw [hCeq,hZeq,←he']
    exact ⟨(hMark s hs).1,(hMark s hs).2.1⟩
  obtain ⟨hcder,hzder⟩ := actual_germ_derivative_nonzero hd hk hz hξ hω hcA hzA hc0 hz0 hGturn hGloc
  exact ⟨c,z,hcA,hzA,hc0,hz0,hcder,hzder,fun s hs=>⟨hce s hs,hze s hs⟩⟩

end GeneralMultibrot.UnboundedActualLogGerm
