/-
Private GeneralMultibrot research development.
Actual parent/child root derivative relation and uniform parent
logarithmic coordinate. The parent regular collar remains explicit.
-/
module
public import GeneralMultibrot.UnboundedParentLocalInverse
public import GeneralMultibrot.UnboundedRootUnconditional

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedParentChildStrip
open UnboundedParameterChart UnboundedSatelliteChildChart UnboundedParentLocalInverse
set_option maxHeartbeats 1400000

/-- Two germs agreeing on an inward cap at a unit point are the
same analytic germ. This also identifies their boundary values
and all derivatives. -/
theorem boundary_cap_germs_eq {ζ : ℂ} (hζ : ‖ζ‖=1) {f g : ℂ→ℂ}
    (hf : AnalyticAt ℂ f ζ) (hg : AnalyticAt ℂ g ζ)
    {r : ℝ} (hr : 0<r)
    (he : EqOn f g (ball ζ r∩ball 0 1)) : f=ᶠ[𝓝 ζ] g := by
  let l := 𝓝[ball (0:ℂ) 1] ζ
  have hcl : ζ∈closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]
    exact mem_closedBall_zero_iff.2 hζ.le
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hevent : f=ᶠ[l] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds ζ hr),
      self_mem_nhdsWithin (s:=ball (0:ℂ) 1) (a:=ζ)] with w hw hw'
    exact he ⟨hw,hw'⟩
  have hsub : ball (0:ℂ) 1⊆({ζ}:Set ℂ)ᶜ := by
    intro w hw hn
    rw [mem_singleton_iff] at hn
    subst w
    exact (not_lt_of_ge hζ.ge) (mem_ball_zero_iff.1 hw)
  exact (hf.frequently_eq_iff_eventually_eq hg).1
    (hevent.frequently.filter_mono (nhdsWithin_mono ζ hsub))

/-- Exact genuine satellite derivative relation in the normalized
parent coordinate ζ and the TRUE child multiplier μ. All branches
are identified with the attracting marks of the actual components
on their inward caps. -/
theorem actual_satellite_chart_deriv_relation {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {cPar cChild : ℂ}
    (hcPar : cPar∈attractingPeriodLocus d p) (hcChild : cChild∈attractingPeriodLocus d (p*k))
    (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild)
    {FPar FChild : ℂ→ℂ}
    (hFPar : ContinuousOn FPar (closedBall (0:ℂ) 1)) (hEqPar : EqOn FPar APar.ψ (ball (0:ℂ) 1))
    (hFChild : ContinuousOn FChild (closedBall (0:ℂ) 1)) (hEqChild : EqOn FChild AChild.ψ (ball (0:ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hξ : IsPrimitiveRoot (ζ^(d-1)) k) (hAttach : FChild 1=FPar ζ)
    {Ψ P : ℂ→ℂ} (hΨ : AnalyticAt ℂ Ψ ζ)
    {rPar rChild : ℝ} (hrPar : 0<rPar) (hrChild : 0<rChild)
    (hΨEq : EqOn Ψ APar.ψ (ball ζ rPar∩ball 0 1))
    (hP : AnalyticAt ℂ P 1) (hPEq : EqOn (fun w : ℂ=>P (w^(d-1))) AChild.ψ (ball 1 rChild∩ball 0 1)) :
    Ψ ζ=FPar ζ ∧ P 1=FChild 1 ∧
      (k:ℂ)^2*((d-1:ℕ):ℂ)*deriv P 1= -ζ*deriv Ψ ζ := by
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    have hv := hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hv)
  let ξ := ζ^(d-1)
  have hξne : ξ≠0 := hξ.ne_zero (by omega)
  have hm : 0<d-1 := by omega
  have hmne : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨z,γ,Q,r,hr,hz,hγ0,hγ,hper,hLd,hQ0,hQd,hQ,hmul,hQMatch⟩ :=
    nonparabolic_boundary_analytic_extension hd hcPar APar hFPar hEqPar hζ hξ1
  let L := fun a=>cycleMultiplier d a (γ a) p
  have hL : AnalyticAt ℂ L (FPar ζ) := analyticAt_branch_multiplier hγ
  have hL0 : L (FPar ζ)=ξ := by
    have h := hmul ζ (mem_ball_self hr)
    simpa only [hQ0] using h
  have hμ : IsPrimitiveRoot (cycleMultiplier d (FPar ζ) z p) k := by
    have h := hL0
    unfold L at h
    rw [hγ0] at h
    exact h.symm ▸ hξ
  have hEQ : Ψ=ᶠ[𝓝 ζ] Q := boundary_cap_germs_eq hζ hΨ (hQ ζ (mem_ball_self hr))
    (lt_min hrPar hr)
    (fun w hw=>(hΨEq ⟨ball_subset_ball (min_le_left _ _) hw.1,hw.2⟩).trans
      (hQMatch ⟨ball_subset_ball (min_le_right _ _) hw.1,hw.2⟩).symm)
  have hΨ0 : Ψ ζ=FPar ζ := hEQ.self_of_nhds.trans hQ0
  have hParDer :
      deriv L (FPar ζ)*deriv Ψ ζ=((d-1:ℕ):ℂ)*ζ^(d-1-1) := by
    have he : (L ∘ Q)=ᶠ[𝓝 ζ] (fun w : ℂ=>w^(d-1)) :=
      (isOpen_ball.eventually_mem (mem_ball_self hr)).mono hmul
    have hL' : HasDerivAt L (deriv L (FPar ζ)) (Q ζ) := hQ0.symm ▸ hL.differentiableAt.hasDerivAt
    have hdL := (hL'.comp ζ (hQ ζ (mem_ball_self hr)).differentiableAt.hasDerivAt).congr_of_eventuallyEq he.symm
    rw [hEQ.deriv_eq]
    exact hdL.deriv.symm.trans (hasDerivAt_pow _ _).deriv
  have hParScaled : deriv L (FPar ζ)*deriv Ψ ζ*ζ=((d-1:ℕ):ℂ)*ξ := by
    rw [hParDer,mul_assoc,← pow_succ,show d-1-1+1=d-1 by omega]
  obtain ⟨M,QChild,s,hs,hM,hM0,hMd,hQChild0,hQChild,hQChildd,hMChild,hQChildMatch,hSat⟩ :=
    actual_satellite_child_chart_matches hd hk hz hμ hγ0 hγ (hper.mono (fun _ h=>h.periodic.2))
      hcChild AChild hFChild hEqChild hAttach
  let B := fun w : ℂ=>P (w^(d-1))
  have hB : AnalyticAt ℂ B 1 := hP.comp_of_eq (analyticAt_id.fun_pow (d-1)) (by simp)
  have hCB : B=ᶠ[𝓝 (1:ℂ)] QChild := boundary_cap_germs_eq norm_one hB
    (hQChild 1 (mem_ball_self hs)) (lt_min hrChild hs)
    (fun w hw=>(hPEq ⟨ball_subset_ball (min_le_left _ _) hw.1,hw.2⟩).trans
      (hQChildMatch ⟨ball_subset_ball (min_le_right _ _) hw.1,hw.2⟩).symm)
  have hP0 : P 1=FChild 1 := by
    have h := hCB.self_of_nhds.trans hQChild0
    simpa [B,hAttach] using h
  have hBder : deriv QChild 1=deriv P 1*((d-1:ℕ):ℂ) := by
    rw [← hCB.deriv_eq]
    have hdP : HasDerivAt P (deriv P 1) ((1:ℂ)^(d-1)) := by simpa using hP.differentiableAt.hasDerivAt
    have hdp : HasDerivAt (fun w : ℂ=>w^(d-1)) ((d-1:ℕ):ℂ) 1 := by
      simpa using hasDerivAt_pow (d-1) (1:ℂ)
    exact (hdP.comp 1 hdp).deriv
  have hmξ : cycleMultiplier d (FPar ζ) z p=ξ := by unfold L at hL0; rwa [hγ0] at hL0
  change (k:ℂ)^2*(deriv L (FPar ζ)*deriv QChild 1)/(cycleMultiplier d (FPar ζ) z p*((d-1:ℕ):ℂ))=-1 at hSat
  rw [hBder,hmξ] at hSat
  have hS := (div_eq_iff (mul_ne_zero hξne hmne)).1 hSat
  have hSat' : (k:ℂ)^2*deriv L (FPar ζ)*deriv P 1= -ξ := by
    apply mul_right_cancel₀ hmne
    linear_combination hS
  refine ⟨hΨ0,hP0,?_⟩
  apply mul_left_cancel₀ hLd
  linear_combination ((d-1:ℕ):ℂ)*hSat' + hParScaled


/-- Uniform local logarithmic coordinate of the *parent chart*
read from the true child multiplier μ. The estimate is uniform
in every parent period and every attachment denominator k≥2. -/
theorem uniform_parent_log_transfer {m : ℕ} (hm : 0<m)
    {δ l M t : ℝ} (hδ : 0<δ) (hl : 0<l) (hM : 0<M) (ht : 0<t) :
    ∃ η C : ℝ,0<η ∧ 0<C ∧ η≤t ∧
      ∀ (k : ℕ),2≤k→∀ (ζ : ℂ),‖ζ‖=1→
      ∀ Ψ P I : ℂ→ℂ,∀ S : ℝ,0<S →
      AnalyticAt ℂ Ψ ζ → deriv Ψ ζ≠0 → P 1=Ψ ζ →
      AnalyticOnNhd ℂ P (ball (1:ℂ) t) →
      (∀ μ∈closedBall (1:ℂ) t,‖P μ-P 1‖≤M*S*‖μ-1‖) →
      l*S≤‖deriv P 1‖ →
      (k:ℂ)^2*(m:ℂ)*deriv P 1= -ζ*deriv Ψ ζ →
      AnalyticOnNhd ℂ I (ball (Ψ ζ) (δ*‖deriv Ψ ζ‖/(4*k))) →
      I (Ψ ζ)=ζ →
      (∀ a∈ball (Ψ ζ) (δ*‖deriv Ψ ζ‖/(4*k)),
        Ψ (I a)=a ∧ ‖I a-ζ‖≤2*‖a-Ψ ζ‖/‖deriv Ψ ζ‖) →
      (∀ᶠ w in 𝓝 ζ,I (Ψ w)=w) →
      ∃ Z : ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 1 η) ∧ Z 1=0 ∧ deriv Z 1= -1 ∧
        (∀ μ∈ball (1:ℂ) η,
          Ψ (I (P μ))=P μ ∧
          Z μ=(m:ℂ)*(k:ℂ)^2*Complex.log (I (P μ)/ζ) ∧
          ‖Z μ‖≤C*‖μ-1‖ ∧
          (Z μ).re=(m:ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖) := by
  let A := M/l
  have hA : 0<A := div_pos hM hl
  let η := min t (min (δ/(8*A)) (1/(4*A)))
  have hη : 0<η := lt_min ht (lt_min (by positivity) (by positivity))
  have hηt : η≤t := min_le_left _ _
  have hη1 : η≤δ/(8*A) := (min_le_right t _).trans (min_le_left _ _)
  have hη2 : η≤1/(4*A) := (min_le_right t _).trans (min_le_right _ _)
  let C := 3*(m:ℝ)*A
  have hC : 0<C := by dsimp [C];have hm' : 0<(m:ℝ) := Nat.cast_pos.2 hm;positivity
  refine ⟨η,C,hη,hC,hηt,?_⟩
  intro k hk ζ hζ Ψ P I S hS hΨ hΨne hP0 hP hLip hL hSat hI hI0 hInv hIL
  let E := ‖deriv Ψ ζ‖
  have hE : 0<E := norm_pos_iff.2 hΨne
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 (by omega)
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hmR : 1≤(m:ℝ) := by exact_mod_cast hm
  have hmRpos : 0<(m:ℝ) := zero_lt_one.trans_le hmR
  have hζne : ζ≠0 := norm_ne_zero_iff.1 (hζ ▸ one_ne_zero)
  have hSatN := congrArg norm hSat
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,norm_mul,norm_neg,hζ,one_mul] at hSatN
  change (k:ℝ)^2*(m:ℝ)*‖deriv P 1‖=E at hSatN
  have hscale : (k:ℝ)^2*(l*S)≤E := by
    have hh : ‖deriv P 1‖≤(m:ℝ)*‖deriv P 1‖ := by nlinarith [mul_nonneg (sub_nonneg.2 hmR) (norm_nonneg (deriv P 1))]
    calc
      _≤(k:ℝ)^2*((m:ℝ)*‖deriv P 1‖) := mul_le_mul_of_nonneg_left (hL.trans hh) (sq_nonneg _)
      _=E := by rw [← hSatN];ring
  have hratio : M*S≤A*E/(k:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hkR)).2
    dsimp [A]
    -- Normalize by the positive l.
    have hh := mul_le_mul_of_nonneg_left hscale hM.le
    calc
      M*S*(k:ℝ)^2=(M*((k:ℝ)^2*(l*S)))/l := by field_simp <;> ring
      _≤(M*E)/l := div_le_div_of_nonneg_right hh hl.le
      _=M/l*E := by ring
  let V := ball (Ψ ζ) (δ*E/(4*k))
  have hVr : 0<δ*E/(4*(k:ℝ)) := by positivity
  have hV : ∀ μ∈ball (1:ℂ) η,P μ∈V := by
    intro μ hμ
    have hμn := mem_ball_iff_norm.1 hμ
    have hμt : μ∈closedBall (1:ℂ) t := ball_subset_closedBall (ball_subset_ball hηt hμ)
    have hh := hLip μ hμt
    rw [hP0] at hh
    apply mem_ball_iff_norm.2
    calc
      _≤M*S*‖μ-1‖ := hh
      _≤(A*E/(k:ℝ)^2)*‖μ-1‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _<(A*E/(k:ℝ)^2)*(δ/(8*A)) :=
        mul_lt_mul_of_pos_left (hμn.trans_le hη1) (by positivity)
      _=δ*E/(8*(k:ℝ)^2) := by field_simp <;> ring
      _≤δ*E/(4*(k:ℝ)) := by
        exact div_le_div_of_nonneg_left (by positivity)
          (by positivity : 0<4*(k:ℝ)) (by nlinarith [mul_nonneg hkR.le (sub_nonneg.2 hk1)])
  let Q := fun μ=>I (P μ)/ζ
  have hQ : AnalyticOnNhd ℂ Q (ball (1:ℂ) η) := fun μ hμ=>
    ((hI (P μ) (hV μ hμ)).comp (hP μ (ball_subset_ball hηt hμ))).fun_div analyticAt_const hζne
  have hQ0 : Q 1=1 := by dsimp [Q];rw [hP0,hI0,div_self hζne]
  have hQbound : ∀ μ∈ball (1:ℂ) η,‖Q μ-1‖≤2*A*‖μ-1‖/(k:ℝ)^2 := by
    intro μ hμ
    have hμt : μ∈closedBall (1:ℂ) t := ball_subset_closedBall (ball_subset_ball hηt hμ)
    have hB := (hInv (P μ) (hV μ hμ)).2
    have hh := hLip μ hμt
    rw [hP0] at hh
    dsimp [Q]
    rw [show I (P μ)/ζ-1=(I (P μ)-ζ)/ζ by field_simp,norm_div,hζ,div_one]
    calc
      _≤2*‖P μ-Ψ ζ‖/E := hB
      _≤2*(M*S*‖μ-1‖)/E := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hE.le
      _≤2*((A*E/(k:ℝ)^2)*‖μ-1‖)/E :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)) (by norm_num)) hE.le
      _=2*A*‖μ-1‖/(k:ℝ)^2 := by field_simp
  have hQhalf : ∀ μ∈ball (1:ℂ) η,‖Q μ-1‖≤1/2 := by
    intro μ hμ
    have hh := (mem_ball_iff_norm.1 hμ).le.trans hη2
    have hK2 : 1≤(k:ℝ)^2 := by nlinarith
    calc
      _≤2*A*‖μ-1‖/(k:ℝ)^2 := hQbound μ hμ
      _≤2*A*‖μ-1‖ := div_le_self (by positivity) hK2
      _≤2*A*(1/(4*A)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _=1/2 := by field_simp <;> ring
  have hQslit : ∀ μ∈ball (1:ℂ) η,Q μ∈Complex.slitPlane := by
    intro μ hμ
    have hre := Complex.abs_re_le_norm (Q μ-1)
    rw [Complex.sub_re,Complex.one_re] at hre
    exact Or.inl (by linarith [neg_le_abs ((Q μ).re-1),hQhalf μ hμ])
  let Z := fun μ=>(m:ℂ)*(k:ℂ)^2*Complex.log (Q μ)
  have hZ : AnalyticOnNhd ℂ Z (ball (1:ℂ) η) := fun μ hμ=>
    analyticAt_const.fun_mul ((hQ μ hμ).clog (hQslit μ hμ))
  have hZ0 : Z 1=0 := by dsimp [Z];rw [hQ0,Complex.log_one,mul_zero]
  have hIa : AnalyticAt ℂ I (Ψ ζ) := hI _ (mem_ball_self hVr)
  have hId : deriv I (Ψ ζ)*deriv Ψ ζ=1 := by
    have he : I ∘ Ψ =ᶠ[𝓝 ζ] (id:ℂ→ℂ) := hIL
    have h := ((hIa.differentiableAt.hasDerivAt.comp ζ hΨ.differentiableAt.hasDerivAt).congr_of_eventuallyEq he.symm).deriv
    simpa using h.symm
  have hQd' : HasDerivAt Q (deriv I (Ψ ζ)*deriv P 1/ζ) 1 := by
    have hI' : HasDerivAt I (deriv I (Ψ ζ)) (P 1) := hP0.symm ▸ hIa.differentiableAt.hasDerivAt
    exact (hI'.comp 1 (hP 1 (mem_ball_self ht)).differentiableAt.hasDerivAt).div_const ζ
  have hlog : HasDerivAt Complex.log 1 (Q 1) := by
    rw [hQ0]
    simpa using Complex.hasDerivAt_log (show (1:ℂ)∈Complex.slitPlane from Or.inl (by norm_num))
  have hZd := ((hlog.comp 1 hQd').const_mul ((m:ℂ)*(k:ℂ)^2)).deriv
  have hZd' : deriv Z 1= -1 := by
    change deriv Z 1=((m:ℂ)*(k:ℂ)^2)*(1*(deriv I (Ψ ζ)*deriv P 1/ζ)) at hZd
    rw [hZd,one_mul,← mul_div_assoc]
    apply (div_eq_iff hζne).2
    have h := congrArg (fun x : ℂ=>deriv I (Ψ ζ)*x) hSat
    linear_combination h - ζ*hId
  refine ⟨Z,hZ,hZ0,hZd',?_⟩
  intro μ hμ
  have hInv' := (hInv (P μ) (hV μ hμ)).1
  refine ⟨hInv',rfl,?_,?_⟩
  · have hlogBound : ‖Complex.log (Q μ)‖≤(3/2:ℝ)*‖Q μ-1‖ := by
      have h := Complex.norm_log_one_add_half_le_self (hQhalf μ hμ)
      rw [show 1+(Q μ-1)=Q μ by ring] at h
      exact h
    dsimp [Z]
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    calc
      _≤((m:ℝ)*(k:ℝ)^2)*((3/2:ℝ)*‖Q μ-1‖) :=
        mul_le_mul_of_nonneg_left hlogBound (by positivity)
      _≤((m:ℝ)*(k:ℝ)^2)*((3/2:ℝ)*(2*A*‖μ-1‖/(k:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQbound μ hμ) (by norm_num)) (by positivity)
      _=C*‖μ-1‖ := by dsimp [C];field_simp <;> ring
  · dsimp [Z,Q]
    have hre : (((m:ℂ)*(k:ℂ)^2):ℂ).re=(m:ℝ)*(k:ℝ)^2 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    have him : (((m:ℂ)*(k:ℂ)^2):ℂ).im=0 := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_im]
    rw [Complex.mul_re,hre,him,zero_mul,sub_zero,Complex.log_re,norm_div,hζ,div_one]


/-- Quantitative strip in T=2πi/log μ, deduced from the
actual parent and child component coordinates. The parent interior
test is in the normalized (d−1)-st root chart, not an unrestricted
choice of parent multiplier root. -/
theorem uniform_logarithmic_parameter_strip {d : ℕ} (hd : 2≤d)
    {η C s : ℝ} (hη : 0<η) (hC : 0<C) (hs : 0<s) :
    ∃ r B : ℝ,0<r ∧ 0<B ∧
      ∀ (p k : ℕ) (cPar cChild : ℂ)
      (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild)
      (Ψ P I Z : ℂ→ℂ),
      EqOn Ψ APar.ψ (ball 0 1) →
      EqOn (fun w : ℂ=>P (w^(d-1))) AChild.ψ (ball 1 s∩ball 0 1) →
      AnalyticOnNhd ℂ Z (ball (1:ℂ) η) →
      Z 1=0 → deriv Z 1= -1 →
      (∀ μ∈ball (1:ℂ) η,
        Ψ (I (P μ))=P μ ∧
        ‖Z μ‖≤C*‖μ-1‖ ∧
        (Z μ).re=((d-1:ℕ):ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖) →
      ∀ w∈ball (0:ℂ) r,w≠0 →
      P (Complex.exp w)∉connectedComponentIn (hyperbolicLocus d) cPar →
      P (Complex.exp w)∉connectedComponentIn (hyperbolicLocus d) cChild →
      0≤(T w).im ∧ (T w).im≤B := by
  let E := fun w : ℂ=>Complex.exp (w/((d-1:ℕ):ℂ))
  have hE0 : E 0=1 := by simp [E]
  have hE : Continuous E := by unfold E;fun_prop
  have hExp0 : Complex.exp 0=1 := Complex.exp_zero
  have hNear : ∀ᶠ w in 𝓝 (0:ℂ),Complex.exp w∈ball (1:ℂ) η ∧ E w∈ball (1:ℂ) s :=
    (Complex.continuous_exp.continuousAt.eventually (hExp0.symm ▸ ball_mem_nhds 1 hη)).and
      (hE.continuousAt.eventually (hE0.symm ▸ ball_mem_nhds 1 hs))
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.1 hNear
  let B := 2*Real.pi*((C*η+r)/r^2)
  have hB : 0<B := by dsimp [B];positivity
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hDR : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega)
  refine ⟨r,B,hr,hB,?_⟩
  intro p k cPar cChild APar AChild Ψ P I Z hΨEq hPEq hZ hZ0 hZd hZB w hw hw0 hPar hChild
  let W := Z ∘ Complex.exp
  have hWa : AnalyticOnNhd ℂ W (ball (0:ℂ) r) := fun v hv=>
    (hZ (Complex.exp v) (hnear v hv).1).comp analyticAt_id.cexp
  have hW0 : W 0=0 := by dsimp [W];rw [Complex.exp_zero,hZ0]
  have hWder : deriv W 0= -1 := by
    have hz : HasDerivAt Z (deriv Z 1) (Complex.exp 0) := by
      rw [Complex.exp_zero];exact (hZ 1 (mem_ball_self hη)).differentiableAt.hasDerivAt
    have hh := (hz.comp 0 (Complex.hasDerivAt_exp 0)).deriv
    simpa [W,hZd] using hh
  have hWbound : ∀ v∈ball (0:ℂ) r,‖W v‖≤C*η := fun v hv=>
    ((hZB (Complex.exp v) (hnear v hv).1).2.1).trans
      (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 (hnear v hv).1).le hC.le)
  have hrem := holomorphic_quadratic_remainder hr hWa.differentiableOn hW0 hWder hWbound hw
  have hWre : 0≤(W w).re := by
    have h := hZB (Complex.exp w) (hnear w hw).1
    change 0≤(Z (Complex.exp w)).re
    rw [h.2.2]
    have hn : 1≤‖I (P (Complex.exp w))‖ := by
      by_contra! hlt
      have hm : I (P (Complex.exp w))∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 hlt
      have he := hΨEq hm
      rw [h.1] at he
      exact hPar (he ▸ APar.ψ_maps hm)
    exact mul_nonneg (mul_nonneg hDR.le (sq_nonneg _)) (Real.log_nonneg hn)
  have hwre : 0≤w.re := by
    by_contra! hn
    have hEn : ‖E w‖<1 := by
      unfold E
      rw [exponential_root_norm hd]
      exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos hn hDR)
    have hEw : E w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 hEn
    have he := hPEq ⟨(hnear w hw).2,hEw⟩
    have hpow : (E w)^(d-1)=Complex.exp w := by
      unfold E
      rw [← Complex.exp_nat_mul]
      congr 1
      exact mul_div_cancel₀ _ hD
    change P ((E w)^(d-1))=AChild.ψ (E w) at he
    rw [hpow] at he
    exact hChild (he ▸ AChild.ψ_maps hEw)
  have hWre' : w.re≤((C*η+r)/r^2)*‖w‖^2 := by
    have hh := Complex.abs_re_le_norm (W w+w)
    rw [Complex.add_re] at hh
    linarith [le_abs_self ((W w).re+w.re)]
  rw [T_im hw0]
  have hden : 0<‖w‖^2 := pow_pos (norm_pos_iff.2 hw0) _
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) hwre) hden.le
  · apply (div_le_iff₀ hden).2
    dsimp [B]
    nlinarith [mul_nonneg (show 0≤2*Real.pi by positivity) (sub_nonneg.2 hWre')]

open UnboundedGlobalCollar in
/-- Uniform actual two-component strip for arbitrary satellite
attachment rotations and parent periods. All quantitative chart,
degree root and marked bifurcation interfaces are constructed from
the single named global annular noncriticality field and the
unconditional near-one theorem. -/
theorem actual_uniform_satellite_parameter_strip {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) :
    ∃ r B η C : ℝ,0<r ∧ 0<B ∧ 0<η ∧ 0<C ∧
      ∀ p k : ℕ,2≤k →∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k) →
      ∀ (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild),
      ∀ (FPar FChild : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn FChild (closedBall (0:ℂ) 1) → EqOn FChild AChild.ψ (ball 0 1) →
      ∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ∃ Ψ P I Z : ℂ→ℂ,Ψ ζ=FPar ζ ∧ P 1=FChild 1 ∧
        EqOn Ψ APar.ψ (ball 0 1) ∧ AnalyticOnNhd ℂ P (ball 1 η) ∧
        AnalyticOnNhd ℂ Z (ball 1 η) ∧ Z 1=0 ∧ deriv Z 1= -1 ∧
        (∀ μ∈ball (1:ℂ) η,
          Ψ (I (P μ))=P μ ∧
          Z μ=((d-1:ℕ):ℂ)*(k:ℂ)^2*Complex.log (I (P μ)/ζ) ∧
          ‖Z μ‖≤C*‖μ-1‖ ∧
          (Z μ).re=((d-1:ℕ):ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖) ∧
        (∀ w∈ball (0:ℂ) r,w≠0 →
          P (Complex.exp w)∉connectedComponentIn (hyperbolicLocus d) cPar →
          P (Complex.exp w)∉connectedComponentIn (hyperbolicLocus d) cChild →
          0≤(T w).im ∧ (T w).im≤B) := by
  have hm : 0<d-1 := by omega
  obtain ⟨ε,D,hε,hD,hGlobal⟩ := actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd hAnn
  let N := max 1 (4*D/ε)
  obtain ⟨δ,l0,hδ,hl0,hInv⟩ := uniform_attachment_local_inverse hm hε (le_max_left 1 (4*D/ε))
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let s := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs : 0<s := by dsimp [s];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  obtain ⟨η,C,hη,hC,hηt,hTransfer⟩ := uniform_parent_log_transfer hm hδ hl hM ht
  obtain ⟨r,B,hr,hB,hStrip⟩ := uniform_logarithmic_parameter_strip hd hη hC hs
  refine ⟨r,B,η,C,hr,hB,hη,hC,?_⟩
  intro p k hk cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ζ hζ hξ hAttach
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    have hv := hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hv)
  obtain ⟨z,hz,hmz,_⟩ := boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hξ1
  have hμ : IsPrimitiveRoot (cycleMultiplier d (FPar ζ) z p) k := hmz.symm ▸ hξ
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨDer,hΨDiam,hΨZero⟩ := hGlobal p cPar hcPar APar
  have hΨζ : ζ∈ball (0:ℂ) (1+ε) := mem_ball_zero_iff.2 (hζ.trans_lt (by linarith))
  have hΨA := hΨ ζ hΨζ
  have hΨD0eq : deriv Ψ 0=deriv APar.ψ 0 := by
    have he : Ψ=ᶠ[𝓝 (0:ℂ)] APar.ψ := (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono hΨEq
    exact he.deriv_eq
  have hΨD0 : deriv Ψ 0≠0 := by rw [hΨD0eq];exact APar.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDb : ∀ w∈closedBall (0:ℂ) (1+ε/2),‖deriv Ψ w‖≤N*‖deriv Ψ 0‖ := by
    intro w hw
    rw [hΨD0eq]
    exact (hΨDer w (mem_closedBall_zero_iff.1 hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨hLow,I,hI,hI0,hIback,hIleft⟩ :=
    hInv Ψ hΨ hΨD0 hDb hΨZero k hk ζ hζ hξ
  have hΨdn : deriv Ψ ζ≠0 := fun h=>
    hξ1 (hΨZero ζ hΨζ h).1
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p k hk (FPar ζ) z hz hμ
    cChild hcChild AChild FChild hFChild hEqChild hAttach
  have hP1A := hP 1 (mem_ball_self hR)
  obtain ⟨hΨ0,hPRoot,hSat⟩ := actual_satellite_chart_deriv_relation hd hk hcPar hcChild APar AChild
    hFPar hEqPar hFChild hEqChild hζ hξ hAttach hΨA hε hs
    (hΨEq.mono inter_subset_right) hP1A hPEq
  let S := ‖deriv AChild.ψ 0‖
  have hS : 0<S := norm_pos_iff.2 (AChild.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hP_t : AnalyticOnNhd ℂ P (ball (1:ℂ) t) := hP.mono (ball_subset_ball (by linarith))
  have hLip : ∀ μ∈closedBall (1:ℂ) t,‖P μ-P 1‖≤M*S*‖μ-1‖ := fun μ hμ=>
    (hPSec μ hμ 1 (mem_closedBall_self ht.le)).2
  have hL : l*S≤‖deriv P 1‖ := (hPDer 1 (by simp;positivity)).1
  obtain ⟨Z,hZ,hZ0,hZd,hZB⟩ := hTransfer k hk ζ hζ Ψ P I S hS hΨA hΨdn
    (hP0.trans hΨ0.symm) hP_t hLip hL hSat hI hI0
    (fun a ha=>⟨(hIback a ha).1,(hIback a ha).2.2⟩) hIleft
  refine ⟨Ψ,P,I,Z,hΨ0,hPRoot,hΨEq,hP_t.mono (ball_subset_ball hηt),hZ,hZ0,hZd,hZB,?_⟩
  exact hStrip p k cPar cChild APar AChild Ψ P I Z hΨEq hPEq hZ hZ0 hZd
    (fun μ hμ=>⟨(hZB μ hμ).1,(hZB μ hμ).2.2⟩)

end GeneralMultibrot.UnboundedParentChildStrip
