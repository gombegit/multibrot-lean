/-
Length-area for the actual logarithmic dynamical charts. Adapted from
Kaarel Kurik, mandelbrot-mlc commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/TnNB.lean and Contain.lean, Apache-2.0. No degree-two feature is used.
-/
module
public import GeneralMultibrot.CutPointSemicircleZeros
public import GeneralMultibrot.RationalRayLanding
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Area
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder

namespace GeneralMultibrot.ActualCutPointShortSemicircle
set_option maxHeartbeats 1500000

lemma cs {f : ℝ → ℝ≥0∞} (hf : Measurable f) {ε : ℝ≥0∞} {S : Set ℝ} (hS : S ⊆ Ioo (-π) π) (h : ε ≤ ∫⁻ θ in S, f θ) :
    ε ^ 2 ≤ ENNReal.ofReal (2 * π) * ∫⁻ θ in S, f θ ^ 2 := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at h1
  have h2 : volume S ≤ ENNReal.ofReal (2 * π) := (measure_mono hS).trans (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have h3 := h.trans h1
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / (2 : ℝ))) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ε ^ 2 ≤ ((∫⁻ θ in S, f θ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * volume S ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = (∫⁻ θ in S, f θ ^ (2 : ℝ)) * volume S := by rw [mul_pow, hsq, hsq]
    _ ≤ (∫⁻ θ in S, f θ ^ (2 : ℝ)) * ENNReal.ofReal (2 * π) := by gcongr
    _ = _ := by
      rw [mul_comm]; congr 1
      refine lintegral_congr fun θ => ?_
      rw [← ENNReal.rpow_natCast]; norm_num


/-- The actual exterior area in a small Green collar tends to zero.
No zero-area assertion about the filled Julia set is assumed. -/
theorem area_small {d : ℕ} (hd : 2≤d) (c : ℂ) {δ : ℝ≥0∞} (hδ : 0<δ) :
    ∃ S : ℝ,volume {z : ℂ | 0<greenPotential d c z ∧ greenPotential d c z<Real.exp S}<δ := by
  have hg : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  let D : ℕ→Set ℂ := fun n=>{z | 0<greenPotential d c z ∧ greenPotential d c z<Real.exp (-(n:ℝ))}
  have h1 : Tendsto (fun n=>volume (D n)) atTop (𝓝 (volume (⋂ n,D n))) := by
    refine tendsto_measure_iInter_atTop
      (fun n=>((isOpen_lt continuous_const hg).inter (isOpen_lt hg continuous_const)).measurableSet.nullMeasurableSet)
      (fun n m h z hz=>⟨hz.1,hz.2.trans_le (Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast h : (n:ℝ)≤m)))⟩) ⟨0,?_⟩
    refine ((measure_mono ?_).trans_lt
      (isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc).measure_lt_top).ne
    intro z hz
    refine ⟨hz.1.le,?_⟩
    have hh := hz.2
    change greenPotential d c z<Real.exp (-((0:ℕ):ℝ)) at hh
    simpa only [Nat.cast_zero,neg_zero,Real.exp_zero] using hh.le
  have he : ⋂ n,D n=∅ := by
    ext z
    simp only [mem_iInter,mem_empty_iff_false,iff_false]
    intro hz
    have hG := (hz 0).1
    obtain ⟨n,hn⟩ := exists_nat_gt (-Real.log (greenPotential d c z))
    have ht := (hz n).2
    rw [← Real.log_lt_iff_lt_exp hG] at ht
    linarith
  rw [he,measure_empty] at h1
  obtain ⟨n,hn⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
  exact ⟨-(n:ℝ),hn⟩

theorem exp_injectiveOn_logStrip : InjOn Complex.exp logStrip := by
  intro z hz w hw he
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hIm := congrArg Complex.im hk
  simp only [add_im,mul_im,mul_re,ofReal_re,ofReal_im,I_re,I_im,intCast_re,intCast_im,
    zero_mul,mul_zero,one_mul,add_zero,sub_zero,mul_one] at hIm
  norm_num at hIm
  change |z.im|<Real.pi/2 at hz
  change |w.im|<Real.pi/2 at hw
  have h0 : -(Real.pi/2)<z.im := (abs_lt.1 hz).1
  have h1 : z.im<Real.pi/2 := (abs_lt.1 hz).2
  have h2 : -(Real.pi/2)<w.im := (abs_lt.1 hw).1
  have h3 : w.im<Real.pi/2 := (abs_lt.1 hw).2
  have hπ : 0<2*π := by positivity
  have hM0 : (2*π)*(-1:ℝ)<(2*π)*(k:ℝ) := by nlinarith [Real.pi_pos]
  have hM1 : (2*π)*(k:ℝ)<(2*π)*1 := by nlinarith [Real.pi_pos]
  have hk0 : (-1:ℝ)<k := lt_of_mul_lt_mul_left hM0 hπ.le
  have hk1 : (k:ℝ)<1 := lt_of_mul_lt_mul_left hM1 hπ.le
  have hki0 : -1<k := by exact_mod_cast hk0
  have hki1 : k<1 := by exact_mod_cast hk1
  have hkz : k=0 := by omega
  simpa [hkz] using hk

/-- Injectivity of the actual log-ray chart on the left log-strip,
where the second exponential cannot wind through a deck period. -/
theorem logRay_injOn_left {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {u : ℂ} (hu : ‖u‖=1) :
    InjOn (logRay (fun p=>globalChi d hd p.1 p.2) c u)
      ({z | z.re<0} ∩ logStrip) := by
  let C := globalChart d hd
  have hu0 : u≠0 := norm_ne_zero_iff.1 (by rw [hu];norm_num)
  intro z hz w hw he
  have he' := congrArg (globalPhi d hd c) he
  unfold logRay at he'
  have hZ := C.phi_chi (c,Complex.exp (Complex.exp z)*u) (logRay_target hd hc hu hz.2)
  have hW := C.phi_chi (c,Complex.exp (Complex.exp w)*u) (logRay_target hd hc hu hw.2)
  change globalPhi d hd c (globalChi d hd c (Complex.exp (Complex.exp z)*u))=_ at hZ
  change globalPhi d hd c (globalChi d hd c (Complex.exp (Complex.exp w)*u))=_ at hW
  rw [hZ,hW] at he'
  have he'' := mul_right_cancel₀ hu0 he'
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he''
  have hdiff : Complex.exp z-Complex.exp w=k*(2*π*I) := by linear_combination hk
  have hnz : ‖Complex.exp z‖<1 := by rw [norm_exp];exact Real.exp_lt_one_iff.2 hz.1
  have hnw : ‖Complex.exp w‖<1 := by rw [norm_exp];exact Real.exp_lt_one_iff.2 hw.1
  have hnorm : ‖Complex.exp z-Complex.exp w‖<2 := (norm_sub_le _ _).trans_lt (by linarith)
  have hk0 : k=0 := by
    by_contra hkne
    rw [hdiff,norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_real,
      Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat,norm_intCast] at hnorm
    have hkabs : (1:ℝ)≤|(k:ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    nlinarith [Real.pi_gt_three]
  rw [hk0,Int.cast_zero,zero_mul,sub_eq_zero] at hdiff
  exact exp_injectiveOn_logStrip hz.2 hw.2 hdiff

/-- In every short sufficiently low real-log interval there is a
vertical line whose entire image across the log-strip has small diameter. -/
theorem short_logRay_vertical {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {ε : ℝ} (hε : 0<ε) :
    ∃ S≤(-1:ℝ),∀ u : ℂ,‖u‖=1→∀ s≤S,∃ s'∈Ioo s (s+1),∀ a b : ℝ,
      |a|<π/2→|b|<π/2→
      ‖logRay (fun p=>globalChi d hd p.1 p.2) c u ⟨s',a⟩ -
        logRay (fun p=>globalChi d hd p.1 p.2) c u ⟨s',b⟩‖≤ε := by
  let C := globalChart d hd
  have hPos : 0<(ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal ε^2 :=
    ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (pow_ne_zero _ (ENNReal.ofReal_pos.2 hε).ne')
  obtain ⟨S,hS⟩ := area_small hd c hPos
  refine ⟨min (S-1) (-1),min_le_right _ _,fun u hu s hs=>?_⟩
  have hs1 : s≤S-1 := hs.trans (min_le_left _ _)
  have hs2 : s≤-1 := hs.trans (min_le_right _ _)
  let ψ := logRay (fun p=>globalChi d hd p.1 p.2) c u
  let R : Set ℂ := {w | w.re∈Ioo s (s+1)}∩logStrip
  have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter isOpen_logStrip
  have hD : DifferentiableOn ℂ ψ R := (logRay_differentiableOn hd C hc hu).mono inter_subset_right
  have hRLeft : R⊆({z : ℂ | z.re<0} ∩ logStrip) := by
    intro z hz
    exact ⟨hz.1.2.trans_le (by linarith),hz.2⟩
  have hI : InjOn ψ R := (logRay_injOn_left hd hc hu).mono hRLeft
  have hArea : ∫⁻ w in R,ENNReal.ofReal (‖deriv ψ w‖^2) <
      (ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal ε^2 := by
    have he := TauCeti.volume_image_eq_lintegral_enorm_deriv_sq
      (fun w hw=>(hD.differentiableAt (hRo.mem_nhds hw))) hRo.measurableSet.nullMeasurableSet hI
    have he' : (∫⁻ w in R,ENNReal.ofReal (‖deriv ψ w‖^2))=volume (ψ '' R) := by
      rw [he]
      exact lintegral_congr (fun w=>by rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm])
    rw [he']
    refine (measure_mono ?_).trans_lt hS
    rintro _ ⟨w,hw,rfl⟩
    change 0<greenPotential d c (ψ w) ∧ greenPotential d c (ψ w)<Real.exp S
    rw [show greenPotential d c (ψ w)=(Complex.exp w).re from logRay_green hd C hc hu hw.2]
    refine ⟨?_,((re_le_norm _).trans_eq (norm_exp w)).trans_lt (Real.exp_lt_exp.2 (by linarith [hw.1.2]))⟩
    have h := exp_exp_norm_gt_one hw.2
    rwa [norm_exp,Real.one_lt_exp_iff] at h
  by_contra! hcon
  refine (not_lt_of_ge ?_) hArea
  have hm : Measurable fun w : ℂ=>ENNReal.ofReal ‖deriv ψ w‖ :=
    ENNReal.measurable_ofReal.comp (measurable_deriv ψ).norm
  let g : ℂ→ℝ≥0∞ := R.indicator fun w=>ENNReal.ofReal (‖deriv ψ w‖^2)
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp ((measurable_deriv ψ).norm.pow_const 2)).indicator hRo.measurableSet
  have e1 : (∫⁻ w in R,ENNReal.ofReal (‖deriv ψ w‖^2)) =
      ∫⁻ x : ℝ,∫⁻ y : ℝ,g ⟨x,y⟩ := by
    rw [← lintegral_indicator hRo.measurableSet,
      ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hgm,Measure.volume_eq_prod,
      lintegral_prod (fun q : ℝ×ℝ=>g (Complex.measurableEquivRealProd.symm q))
        (hgm.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
    rfl
  have hmk (x : ℝ) : Continuous (fun y : ℝ=>(⟨x,y⟩:ℂ)) := by
    have he : (fun y : ℝ=>(⟨x,y⟩:ℂ))=fun y : ℝ=>(x:ℂ)+y*I := funext fun y=>Complex.mk_eq_add_mul_I _ _
    rw [he];fun_prop
  rw [e1]
  have e2 : (ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal ε^2 =
      ∫⁻ x in Ioo s (s+1),(ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal ε^2 := by
    rw [setLIntegral_const,Real.volume_Ioo,add_sub_cancel_left,ENNReal.ofReal_one,mul_one]
  rw [e2]
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx=>?_).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨a,b,ha,hb,hab⟩ := hcon x hx
  have hmR (t : ℝ) (ht : t∈Ioo (-(π/2)) (π/2)) : (⟨x,t⟩:ℂ)∈R :=
    ⟨hx,abs_lt.2 ht⟩
  have hLen : ENNReal.ofReal ε≤∫⁻ t in Ioo (-(π/2)) (π/2),ENNReal.ofReal ‖deriv ψ ⟨x,t⟩‖ := by
    have hsub : uIcc b a ⊆ Ioo (-(π/2)) (π/2) :=
      ordConnected_Ioo.uIcc_subset (abs_lt.1 hb) (abs_lt.1 ha)
    have hDA (t : ℝ) (ht : t∈Ioo (-(π/2)) (π/2)) :
        HasDerivAt (fun t : ℝ=>ψ ⟨x,t⟩) (deriv ψ ⟨x,t⟩*I) t := by
      have h1 : HasDerivAt (fun t : ℝ=>(⟨x,t⟩:ℂ)) I t := by
        have h2 := ((ofRealCLM.hasDerivAt (x:=t)).mul_const I).const_add (x:ℂ)
        rw [show ofRealCLM (1:ℝ)=(1:ℂ) by simp,one_mul] at h2
        exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y=>Complex.mk_eq_add_mul_I _ _)
      exact HasDerivAt.comp (h₂:=ψ) t (hD.differentiableAt (hRo.mem_nhds (hmR t ht))).hasDerivAt h1
    have hDC : ContinuousOn (fun t : ℝ=>deriv ψ ⟨x,t⟩*I) (Ioo (-(π/2)) (π/2)) :=
      ((hD.deriv hRo).continuousOn.comp (hmk x).continuousOn hmR).mul continuousOn_const
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=b) (b:=a)
      (fun t ht=>hDA t (hsub ht)) (hDC.mono hsub).intervalIntegrable
    have h2 := eNorm_integral_le_lintegral_eNorm (μ:=volume.restrict (uIoc b a))
      (fun t : ℝ=>deriv ψ ⟨x,t⟩*I)
    have h3 : ENNReal.ofReal ‖ψ ⟨x,a⟩-ψ ⟨x,b⟩‖≤
        ∫⁻ t in uIoc b a,‖deriv ψ ⟨x,t⟩*I‖ₑ := by
      rw [← h1,intervalIntegral.norm_intervalIntegral_eq,ofReal_norm];exact h2
    refine (ENNReal.ofReal_le_ofReal hab.le).trans (h3.trans ?_)
    refine le_trans (le_of_eq (lintegral_congr fun t=>?_)) (lintegral_mono_set (uIoc_subset_uIcc.trans hsub))
    rw [← ofReal_norm,norm_mul,norm_I,mul_one]
  have hCS := cs (f:=fun t : ℝ=>ENNReal.ofReal ‖deriv ψ ⟨x,t⟩‖)
    (hm.comp (hmk x).measurable) (S:=Ioo (-(π/2)) (π/2))
    (Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hLen
  have h2π : ENNReal.ofReal (2*π)≠0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc (ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal ε^2 ≤
      (ENNReal.ofReal (2*π))⁻¹*(ENNReal.ofReal (2*π)*
        ∫⁻ t in Ioo (-(π/2)) (π/2),ENNReal.ofReal ‖deriv ψ ⟨x,t⟩‖^2) := by gcongr
    _ = ∫⁻ t in Ioo (-(π/2)) (π/2),ENNReal.ofReal ‖deriv ψ ⟨x,t⟩‖^2 := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel h2π ENNReal.ofReal_ne_top,one_mul]
    _ ≤ ∫⁻ t in Ioo (-(π/2)) (π/2),g ⟨x,t⟩ :=
      setLIntegral_mono' measurableSet_Ioo (fun t ht=>by rw [show g _=R.indicator _ _ from rfl,
        indicator_of_mem (hmR t ht),ENNReal.ofReal_pow (norm_nonneg _)])
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Uniformly tiny real-log translations of length ≤1 have tiny physical
images, using the checked small-derivative estimate. -/
theorem logRay_real_interval_small {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {ε : ℝ} (hε : 0<ε) {u : ℂ} (hu : ‖u‖=1) :
    ∃ S : ℝ,∀ s≤S,∀ t∈Icc s (s+1),
      ‖logRay (fun p=>globalChi d hd p.1 p.2) c u (s:ℂ)-
        logRay (fun p=>globalChi d hd p.1 p.2) c u (t:ℂ)‖<ε := by
  let C := globalChart d hd
  let ψ := logRay (fun p=>globalChi d hd p.1 p.2) c u
  let p : ℝ→ℂ := fun s=>ψ (s:ℂ)
  have hpDer (s : ℝ) : HasDerivAt p (deriv ψ (s:ℂ)) s := by
    have hs : (s:ℂ)∈logStrip := ball_real_subset_logStrip s (mem_ball_self (by positivity : 0<π/4))
    exact ((logRay_differentiableOn hd C hc hu).differentiableAt (isOpen_logStrip.mem_nhds hs)).hasDerivAt.comp_ofReal
  obtain ⟨S,hS⟩ := eventually_atBot.1 (logRay_deriv_small hd C hc hu (ε:=ε/2) (half_pos hε))
  refine ⟨S-1,fun s hs t ht=>?_⟩
  have hstep := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
    (s:=Iic S) (f:=p) (fun q _=>(hpDer q).differentiableAt)
    (fun q hq=>by rw [(hpDer q).deriv];exact (hS q hq).le)
    (convex_Iic S) (show t∈Iic S by change t≤S;linarith [ht.2]) (show s∈Iic S by change s≤S;linarith)
  change ‖p s-p t‖≤(ε/2)*‖s-t‖ at hstep
  have hnorm : ‖s-t‖≤1 := by rw [Real.norm_eq_abs,abs_le];exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact hstep.trans_lt ((mul_le_of_le_one_right (half_pos hε).le hnorm).trans_lt (half_lt_self hε))

end GeneralMultibrot.ActualCutPointShortSemicircle
