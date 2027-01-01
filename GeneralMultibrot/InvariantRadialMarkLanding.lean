/- Landing at a periodic boundary point for the actual invariant
real radius of a bounded univalent disk chart. No Julia local
connectivity is assumed. -/
module
public import GeneralMultibrot.InvariantProfileEndpoints
public import GeneralMultibrot.BoundaryMarkMultiplier

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.InvariantProfileEndpoints GeneralMultibrot.RationalRayLanding
namespace GeneralMultibrot.InvariantRadialMarkLanding
set_option maxHeartbeats 1000000

/-- The analytic logistic radius parametrizes the negative half of
the unit disk along the real axis. -/
def logistic (w:ℂ) : ℂ := -1/(1+Complex.exp w)
def radiusAt (s:ℝ) : ℝ := -1/(1+Real.exp s)

lemma logistic_real (s:ℝ) : logistic (s:ℂ)=(radiusAt s:ℂ) := by
  simp [logistic,radiusAt,Complex.ofReal_exp]

lemma radiusAt_mem (s:ℝ) : radiusAt s∈Ioo (-1:ℝ) 0 := by
  have h := Real.exp_pos s
  unfold radiusAt
  constructor
  · apply (lt_div_iff₀ (by positivity : 0<1+Real.exp s)).mpr
    linarith
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma logistic_maps : MapsTo logistic logStrip (ball (0:ℂ) 1) := by
  intro w hw
  have hre : 0<(Complex.exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))
  have hRe : 1<(1+Complex.exp w).re := by simpa using hre
  have hnorm : 1<‖1+Complex.exp w‖ := hRe.trans_le (Complex.re_le_norm _)
  rw [mem_ball_zero_iff,logistic,norm_div,norm_neg,norm_one]
  exact (div_lt_one (by linarith)).mpr hnorm

lemma logistic_holo : DifferentiableOn ℂ logistic logStrip := by
  unfold logistic
  have hn : DifferentiableOn ℂ (fun _:ℂ=>(-1:ℂ)) logStrip := differentiableOn_const _
  have hd : DifferentiableOn ℂ (fun w:ℂ=>1+Complex.exp w) logStrip := 
    Complex.differentiable_exp.differentiableOn.const_add 1
  apply hn.div hd
  intro w hw h
  have hre : 0<(Complex.exp w).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))
  have h' := congrArg Complex.re h
  simp at h'
  linarith

lemma logistic_inj : InjOn logistic logStrip := by
  intro x hx y hy he
  have hden (z:ℂ) (hz:z∈logStrip) : 1+Complex.exp z≠0 := by
    intro h
    have hre : 0<(Complex.exp z).re := by rw [Complex.exp_re];exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  unfold logistic at he
  have he' := (div_eq_div_iff (hden x hx) (hden y hy)).mp he
  have he'' : Complex.exp x=Complex.exp y := by linear_combination he'
  change |x.im|<Real.pi/2 at hx
  change |y.im|<Real.pi/2 at hy
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith [(abs_lt.mp hx).1,Real.pi_pos]) (by linarith [(abs_lt.mp hx).2,Real.pi_pos])
    (by linarith [(abs_lt.mp hy).1,Real.pi_pos]) (by linarith [(abs_lt.mp hy).2,Real.pi_pos]) he''

lemma radiusAt_tendsto : Tendsto radiusAt atBot (𝓝 (-1)) := by
  have h := (tendsto_const_nhds (x:=(-1:ℝ))).div
    (Real.tendsto_exp_atBot.const_add 1) (by norm_num)
  convert h using 1
  · funext x;rfl
  · norm_num

def inverseRadius (x:ℝ) : ℝ := Real.log ((1+x)/(-x))

lemma radius_inverse {x:ℝ} (hx:x∈Ioo (-1:ℝ) 0) : radiusAt (inverseRadius x)=x := by
  unfold radiusAt inverseRadius
  rw [Real.exp_log (div_pos (by linarith [hx.1]) (by linarith [hx.2]))]
  have hx0 : x≠0 := ne_of_lt hx.2
  have hden : 1+x≠0 := by linarith [hx.1]
  field_simp
  <;> ring

lemma inverse_radius (s:ℝ) : inverseRadius (radiusAt s)=s := by
  unfold inverseRadius radiusAt
  rw [show (1+(-1/(1+Real.exp s)))/(-(-1/(1+Real.exp s)))=Real.exp s by
    field_simp [show 1+Real.exp s≠0 by positivity];ring,Real.log_exp]

lemma inverseRadius_tendsto : Tendsto inverseRadius (𝓝[>] (-1:ℝ)) atBot := by
  let q := fun x:ℝ=>(1+x)/(-x)
  have hq : Tendsto q (𝓝[>] (-1:ℝ)) (𝓝 0) := by
    have h1 : ContinuousAt (fun x:ℝ=>1+x) (-1:ℝ) := by fun_prop
    have h2 : ContinuousAt (fun x:ℝ=> -x) (-1:ℝ) := by fun_prop
    have h := h1.div h2 (by norm_num)
    have ht : Tendsto (fun x:ℝ=>(1+x)/(-x)) (𝓝 (-1:ℝ)) (𝓝 0) := by
      convert h.tendsto using 1 <;> norm_num
    exact ht.mono_left nhdsWithin_le_nhds
  have hq' : Tendsto q (𝓝[>] (-1:ℝ)) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hq,by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
      exact div_pos (by linarith [show -1<x from hx]) (by linarith [show x<0 from hx'])⟩
  exact Real.tendsto_log_nhdsGT_zero.comp hq'

/-- For any real fixed mark with finite positive boundary derivative,
the induced displacement in logarithmic radius stays bounded. -/
lemma inverse_radius_displacement {B:ℝ→ℝ} {L:ℝ}
    (hB0:B (-1)= -1) (hB:HasDerivAt B L (-1)) (hL:0<L) :
    ∃ M>0,∀ᶠ s:ℝ in atBot, B (radiusAt s)∈Ioo (-1:ℝ) 0 ∧
      |inverseRadius (B (radiusAt s))-s|≤M := by
  have hX : Tendsto radiusAt atBot (𝓝[>] (-1:ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨radiusAt_tendsto,Eventually.of_forall fun s=>(radiusAt_mem s).1⟩
  have hslope : Tendsto (fun s:ℝ=>slope B (-1) (radiusAt s)) atBot (𝓝 L) :=
    hB.tendsto_slope.comp (hX.mono_right (nhdsWithin_mono _ fun _ h=>ne_of_gt h))
  have hslopeEq (s:ℝ) : slope B (-1) (radiusAt s)=(1+B (radiusAt s))/(1+radiusAt s) := by
    simp [slope,smul_eq_mul,vsub_eq_sub,hB0,div_eq_inv_mul,add_comm]
  have hBX : Tendsto (fun s=>B (radiusAt s)) atBot (𝓝 (-1)) := by simpa [hB0,Function.comp_def] using hB.continuousAt.tendsto.comp radiusAt_tendsto
  have hRat : Tendsto (fun s=> (1+B (radiusAt s))/(1+radiusAt s) * ((-radiusAt s)/(-B (radiusAt s)))) atBot (𝓝 L) := by
    simpa [hslopeEq,hB0] using hslope.mul ((radiusAt_tendsto.neg.div hBX.neg (by norm_num)))
  have hIn : ∀ᶠ s in atBot,B (radiusAt s)∈Ioo (-1:ℝ) 0 := by
    filter_upwards [hslope.eventually_lt_const (show L<L+1 by linarith),hslope.eventually_const_lt (show L/2<L by linarith),hBX.eventually_lt_const (show (-1:ℝ)<0 by norm_num)] with s _ hs hb
    rw [hslopeEq] at hs
    have hpos : 0<1+radiusAt s := by linarith [(radiusAt_mem s).1]
    have h := (lt_div_iff₀ hpos).mp hs
    exact ⟨by nlinarith [mul_pos (half_pos hL) hpos],hb⟩
  have hlog := (Real.continuousAt_log hL.ne').tendsto.comp hRat
  have hlogEq : ∀ᶠ s in atBot,Real.log ((1+B (radiusAt s))/(1+radiusAt s) * ((-radiusAt s)/(-B (radiusAt s))))=
      inverseRadius (B (radiusAt s))-s := by
    filter_upwards [hIn] with s hs
    have hx := radiusAt_mem s
    calc
      _= inverseRadius (B (radiusAt s))-inverseRadius (radiusAt s) := by
        unfold inverseRadius
        have h1 : 0<(1+B (radiusAt s))/(-B (radiusAt s)) := div_pos (by linarith [hs.1]) (by linarith [hs.2])
        have h2 : 0<(1+radiusAt s)/(-radiusAt s) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
        rw [←Real.log_div h1.ne' h2.ne']
        congr 1
        field_simp
        <;> ring
      _= _ := by rw [inverse_radius]
  have hL' := hlog.congr' hlogEq
  refine ⟨|Real.log L|+1,by positivity,?_⟩
  filter_upwards [hIn,Metric.tendsto_nhds.mp hL' 1 one_pos] with s hs hd
  refine ⟨hs,?_⟩
  rw [Real.dist_eq] at hd
  have h := abs_sub_abs_le_abs_sub (inverseRadius (B (radiusAt s))-s) (Real.log L)
  linarith

/-- The actual invariant negative radius lands at a fixed physical
point of the specified polynomial return; no global boundary map and
no local connectivity of the filled set is an input. -/
theorem radial_mark_lands {d q:ℕ} (hd:2≤d) (hq:0<q) {c:ℂ}
    {f:ℂ→ℂ} (hf:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (hm:MapsTo f (ball 0 1) (filledJuliaSet d c))
    {B:ℝ→ℝ} {L:ℝ} (hB0:B (-1)= -1)
    (hBD:HasDerivAt B L (-1)) (hL:0<L)
    (hConj:∀ x∈Ioo (-1:ℝ) 0,(criticalIter d c)^[q] (f (x:ℂ))=f (B x:ℂ)) :
    ∃ z:ℂ, (criticalIter d c)^[q] z=z ∧
      z∉f '' ball 0 1 ∧ Tendsto (fun x:ℝ=>f (x:ℂ)) (𝓝[>] (-1)) (𝓝 z) := by
  let ψ := f∘logistic
  let p := fun s:ℝ=>ψ (s:ℂ)
  let K := filledJuliaSet d c
  let F := (criticalIter d c)^[q]
  have hK : IsCompact K := isCompact_filledJuliaSet hd c
  have hψ : DifferentiableOn ℂ ψ logStrip := hf.comp logistic_holo logistic_maps
  have hψi : InjOn ψ logStrip := hi.comp logistic_inj logistic_maps
  have hReal (s:ℝ) : (s:ℂ)∈logStrip := ball_real_subset_logStrip s (mem_ball_self (by positivity:0<Real.pi/4))
  have hpK (s:ℝ) : p s∈K := hm (logistic_maps (hReal s))
  have hpc : Continuous p := hψ.continuousOn.comp_continuous Complex.continuous_ofReal hReal
  have hpd (s:ℝ) : HasDerivAt p (deriv ψ (s:ℂ)) s :=
    ((hψ.differentiableAt (isOpen_logStrip.mem_nhds (hReal s))).hasDerivAt.comp_ofReal)
  obtain ⟨M,hM,hdispl⟩ := inverse_radius_displacement hB0 hBD hL
  let T := fun s:ℝ=>inverseRadius (B (radiusAt s))
  have hSmall : Tendsto (fun s=>‖F (p s)-p s‖) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := strip_deriv_small hψ hψi hK hpK (show 0<ε/(2*M) by positivity)
    filter_upwards [hdispl,eventually_le_atBot (-max S 0-M)] with s hs hs'
    have hT : |T s-s|≤M := hs.2
    have hTre : radiusAt (T s)=B (radiusAt s) := radius_inverse hs.1
    have hEq : F (p s)=p (T s) := by
      change F (f (logistic (s:ℂ)))=f (logistic (T s:ℂ))
      rw [logistic_real,logistic_real,hTre]
      exact hConj _ (radiusAt_mem s)
    have hD : ∀ z∈Icc (min s (T s)) (max s (T s)),‖deriv p z‖≤ε/(2*M) := by
      intro z hz
      rw [(hpd z).deriv]
      apply (hS z ?_).le
      have hTs : T s≤s+M := by linarith [(abs_le.mp hT).2]
      have hsM : s≤s+M := by linarith
      have hz' := hz.2.trans (max_le hsM hTs)
      rw [abs_of_nonpos (by linarith [le_max_right S 0])]
      linarith [le_max_left S 0]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun z _=>(hpd z).differentiableAt) hD (convex_Icc (min s (T s)) (max s (T s)))
      (show s∈Icc (min s (T s)) (max s (T s)) from ⟨min_le_left _ _,le_max_left _ _⟩)
      (show T s∈Icc (min s (T s)) (max s (T s)) from ⟨min_le_right _ _,le_max_right _ _⟩)
    rw [Real.norm_eq_abs] at h
    have hle := h.trans (mul_le_mul_of_nonneg_left hT (by positivity : 0≤ε/(2*M)))
    have he : ε/(2*M)*M=ε/2 := by field_simp
    rw [he] at hle
    rw [hEq]
    simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hle.trans_lt (half_lt_self hε)
  let Z := {z:ℂ|F z=z}
  have hZ : Z.Finite := finite_fixed_iterate hd c hq
  have hF : Continuous F := by unfold F criticalIter;fun_prop
  have hDisp : Continuous (fun z:ℂ=>‖F z-z‖) := (hF.sub continuous_id).norm
  have hnear (ε:ℝ) (hε:0<ε) : ∀ᶠ s in atBot,∃ z∈Z,‖p s-z‖<ε := by
    let C := K∩{w:ℂ|∀ z∈Z,ε≤‖w-z‖}
    have hcl : IsClosed {w:ℂ|∀ z∈Z,ε≤‖w-z‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_le continuous_const (by fun_prop)
    have hC := hK.inter_right hcl
    obtain ⟨δ,hδ,hmin⟩ : ∃ δ>0,∀ w∈C,δ≤‖F w-w‖ := by
      rcases C.eq_empty_or_nonempty with he | hn
      · exact ⟨1,one_pos,fun w hw=>(Set.notMem_empty w (he ▸ hw)).elim⟩
      · obtain ⟨w,hw,hmin⟩ := hC.exists_isMinOn hn hDisp.continuousOn
        refine ⟨_,norm_pos_iff.mpr ?_,hmin⟩
        intro hz
        have hZw : w∈Z := sub_eq_zero.mp hz
        have he := hw.2 w hZw
        rw [sub_self,norm_zero] at he
        linarith
    filter_upwards [hSmall.eventually_lt_const hδ] with s hs
    by_contra! hn
    exact not_le_of_gt hs (hmin _ ⟨hpK s,hn⟩)
  obtain ⟨z,hz,hzlim⟩ := tendsto_of_finite hpc hZ hnear
  have hZlim : Tendsto (fun x:ℝ=>f (x:ℂ)) (𝓝[>] (-1)) (𝓝 z) := by
    have h := hzlim.comp inverseRadius_tendsto
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    change f (logistic (inverseRadius x:ℂ))=f (x:ℂ)
    rw [logistic_real,radius_inverse ⟨hx,hx'⟩]
  have hOut : z∉f '' ball 0 1 := by
    rintro ⟨w,hw,hew⟩
    have hρ : 0<1-‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    have hsub : ball w (1-‖w‖)⊆ball (0:ℂ) 1 := by
      intro a ha
      rw [mem_ball_iff_norm] at ha
      rw [mem_ball_zero_iff]
      have hn := norm_add_le (a-w) w
      rw [sub_add_cancel] at hn
      exact hn.trans_lt (by linarith)
    have hq := KoebeQuarter.quarter' hρ (hf.mono hsub) (hi.mono hsub)
    have hder : 0<‖deriv f w‖ := norm_pos_iff.2
      (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hi hw)
    have hR : 0<(1-‖w‖)*‖deriv f w‖/4 := by positivity
    have hne : f w=z := hew
    let ρ := min ((1-‖w‖)/2) ((1-‖w‖)*‖deriv f w‖/4)
    -- Apply Koebe to a smaller disk around w. The actual inverse
    -- near z is then bounded away from the boundary point −1.
    have hρ' : 0<(1-‖w‖)/2 := by positivity
    have hsmallSub : ball w ((1-‖w‖)/2)⊆ball (0:ℂ) 1 :=
      (ball_subset_ball (by linarith)).trans hsub
    have hq' := KoebeQuarter.quarter' hρ' (hf.mono hsmallSub) (hi.mono hsmallSub)
    have hev := (Metric.tendsto_nhds.mp hzlim _ (by positivity:0<((1-‖w‖)/2)*‖deriv f w‖/4))
    have hnormLim : Tendsto (fun s:ℝ=>‖(radiusAt s:ℂ)‖) atBot (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp radiusAt_tendsto).norm
    obtain ⟨s,hs,hs'⟩ := (hev.and (hnormLim.eventually_const_lt (show ‖w‖+(1-‖w‖)/2<1 by linarith))).exists
    have hsBall : p s∈ball (f w) (((1-‖w‖)/2)*‖deriv f w‖/4) := by rwa [hne]
    obtain ⟨v,hv,he⟩ := hq' hsBall
    have heq := hi (hsmallSub hv) (logistic_maps (hReal s)) he
    rw [heq,logistic_real,mem_ball_iff_norm] at hv
    have hnorm := norm_add_le ((radiusAt s:ℂ)-w) w
    rw [sub_add_cancel] at hnorm
    linarith
  exact ⟨z,hz,hOut,hZlim⟩

end GeneralMultibrot.InvariantRadialMarkLanding
