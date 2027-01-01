/- Explicit degree-d unicritical normalized disk maps and their
physical annular inverse sections. The two logarithms are taken
on the actual right half-plane, since the critical value is
strictly inside the target inner boundary. -/
module
public import GeneralMultibrot.UnboundedA2DiskAutomorphisms
public import GeneralMultibrot.TauCeti.Analysis.Complex.BranchLogRoot

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedA2
namespace GeneralMultibrot.ActualAKLSBlaschkeCollar
set_option maxHeartbeats 3000000

def markedBlaschke (d:ℕ)(u η:ℂ)(z:ℂ):ℂ:=
  η^d*Pick.φ ((-u)^d) ((Pick.φ u z)^d)

abbrev collarDomain (d:ℕ)(ρ:ℝ):Set ℂ:={w:ℂ|ρ < ‖w‖^d∧‖w‖ < 1}

def collarPowerRoot (d:ℕ)(u η w:ℂ):ℂ:=
  (w/η)*exp ((log (1+(-u)^d/(w/η)^d)-log (1+conj ((-u)^d)*(w/η)^d))/(d:ℂ))

def markedCollar (d:ℕ)(u η w:ℂ):ℂ:=Pick.φ (-u) (collarPowerRoot d u η w)

lemma markedBlaschke_zero (d:ℕ)(u η:ℂ):markedBlaschke d u η 0=0:=by
  simp [markedBlaschke,Pick.φ]

lemma markedBlaschke_value_at_critical {d:ℕ}(hd:0 < d)(u η:ℂ):
    markedBlaschke d u η u=-(η^d*(-u)^d):=by
  simp [markedBlaschke,Pick.φ,zero_pow hd.ne',mul_neg]

lemma markedBlaschke_holo {d:ℕ}(hd:0 < d){u η:ℂ}(hu:‖u‖ < 1):
    DifferentiableOn ℂ (markedBlaschke d u η) (ball (0:ℂ) 1):=by
  have ha:‖(-u)^d‖ < 1:=by rw [norm_pow,norm_neg];exact pow_lt_one₀ (norm_nonneg _) hu hd.ne'
  have hMap:MapsTo (fun z=>(Pick.φ u z)^d) (ball (0:ℂ) 1) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Pick.φ_lt hu (mem_ball_zero_iff.1 hz)) hd.ne'
  exact ((Pick.φ_diff ha).comp ((Pick.φ_diff hu).pow d) hMap).const_mul _

lemma markedBlaschke_maps {d:ℕ}(hd:0 < d){u η:ℂ}(hu:‖u‖ < 1)(hη:‖η‖=1):
    MapsTo (markedBlaschke d u η) (ball (0:ℂ) 1) (ball 0 1):=by
  intro z hz
  have ha:‖(-u)^d‖ < 1:=by rw [norm_pow,norm_neg];exact pow_lt_one₀ (norm_nonneg _) hu hd.ne'
  have hz':‖(Pick.φ u z)^d‖ < 1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (Pick.φ_lt hu (mem_ball_zero_iff.1 hz)) hd.ne'
  rw [mem_ball_zero_iff,markedBlaschke,norm_mul,norm_pow,hη,one_pow,one_mul]
  exact Pick.φ_lt ha hz'

theorem actual_marked_collar_power {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1)
    {w:ℂ}(hw:w∈collarDomain d ρ):
    collarPowerRoot d u η w ≠ 0∧‖collarPowerRoot d u η w‖ < 1∧
    (collarPowerRoot d u η w)^d=Pick.φ (-((-u)^d)) ((w/η)^d):=by
  let a:=(-u)^d
  let s:=(w/η)^d
  let X:=1+a/s
  let Y:=1+conj a*s
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  have hsn:‖s‖=‖w‖^d:=by dsimp [s];rw [norm_pow,norm_div,hη,div_one]
  have han:‖a‖ ≤ ρ:=by dsimp [a];simpa only [norm_pow,norm_neg] using hu
  have hs:ρ < ‖s‖:=hsn.symm ▸ hw.1
  have hs₁:‖s‖ < 1:=by rw [hsn];exact pow_lt_one₀ (norm_nonneg _) hw.2 hd.ne'
  have hs0:s ≠ 0:=norm_ne_zero_iff.1 (ne_of_gt (hρ.trans_lt hs))
  have hA:‖a/s‖ < 1:=by rw [norm_div,div_lt_one (norm_pos_iff.2 hs0)];exact han.trans_lt hs
  have hB:‖conj a*s‖ < 1:=by
    rw [norm_mul,norm_conj]
    calc
      _ ≤ ‖a‖*1:=mul_le_mul_of_nonneg_left hs₁.le (norm_nonneg _)
      _ < 1:=by simpa using han.trans_lt hρ₁
  have hX:0 < X.re:=by
    have h:=abs_re_le_norm (a/s)
    have h':-‖a/s‖ ≤ (a/s).re:=(neg_le_neg h).trans (neg_abs_le _)
    change 0 < 1+(a/s).re
    linarith
  have hY:0 < Y.re:=by
    have h:=abs_re_le_norm (conj a*s)
    have h':-‖conj a*s‖ ≤ (conj a*s).re:=(neg_le_neg h).trans (neg_abs_le _)
    change 0 < 1+(conj a*s).re
    linarith
  have hX0:X ≠ 0:=fun e=>by rw [e,zero_re] at hX;exact lt_irrefl _ hX
  have hY0:Y ≠ 0:=fun e=>by rw [e,zero_re] at hY;exact lt_irrefl _ hY
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  have hPow:(collarPowerRoot d u η w)^d=Pick.φ (-a) s:=by
    change ((w/η)*exp ((log X-log Y)/(d:ℂ)))^d=_
    rw [mul_pow,←exp_nat_mul,show (d:ℂ)*((log X-log Y)/(d:ℂ))=log X-log Y by field_simp,
      exp_sub,exp_log hX0,exp_log hY0]
    change s*(X/Y)=_
    rw [Pick.φ,map_neg,sub_neg_eq_add]
    change s*((1+a/s)/Y)=(s+a)/(1- -conj a*s)
    rw [show 1- -conj a*s=Y by dsimp [Y];ring]
    field_simp [hs0,hY0]
    <;> ring
  have hnorm:‖collarPowerRoot d u η w‖^d=‖Pick.φ (-a) s‖:=by rw [←norm_pow,hPow]
  have hLT:‖Pick.φ (-a) s‖ < 1:=Pick.φ_lt (by rw [norm_neg];exact han.trans_lt hρ₁) hs₁
  have hRootLT:‖collarPowerRoot d u η w‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge (one_le_pow₀ h (n:=d)) (hnorm.trans_lt hLT)
  have hw0:w ≠ 0:=fun e=>by
    have hh:=hw.1
    rw [e,norm_zero,zero_pow hd.ne'] at hh
    exact (not_lt_of_ge hρ) hh
  refine ⟨mul_ne_zero (div_ne_zero hw0 hη0) (exp_ne_zero _),hRootLT,hPow⟩

theorem actual_marked_collar_equation {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1)
    {w:ℂ}(hw:w∈collarDomain d ρ):
    ‖markedCollar d u η w‖ < 1∧markedBlaschke d u η (markedCollar d u η w)=w^d:=by
  obtain ⟨_,hRoot,hPow⟩:=actual_marked_collar_power hd hρ hρ₁ hu hη hw
  have hu₁:‖u‖ < 1:=by
    by_contra! he
    exact not_lt_of_ge ((one_le_pow₀ he (n:=d)).trans hu) hρ₁
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  have ha:‖(-u)^d‖ < 1:=by rw [norm_pow,norm_neg];exact hu.trans_lt hρ₁
  have hs:‖(w/η)^d‖ < 1:=by rw [norm_pow,norm_div,hη,div_one];exact pow_lt_one₀ (norm_nonneg _) hw.2 hd.ne'
  refine ⟨Pick.φ_lt (by rwa [norm_neg]) hRoot,?_⟩
  unfold markedBlaschke markedCollar
  have hInvU:Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η w))=collarPowerRoot d u η w:=by
    simpa only [neg_neg] using Pick.φ_neg (a:=-u) (z:=collarPowerRoot d u η w) (by rwa [norm_neg]) hRoot
  rw [hInvU,hPow]
  have hInvA:Pick.φ ((-u)^d) (Pick.φ (-((-u)^d)) ((w/η)^d))=(w/η)^d:=by
    simpa only [neg_neg] using Pick.φ_neg (a:=-((-u)^d)) (z:=(w/η)^d) (by rwa [norm_neg]) hs
  rw [hInvA,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hη0)]

theorem actual_marked_collar_injective {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1):
    InjOn (markedCollar d u η) (collarDomain d ρ):=by
  intro w hw v hv he
  have hPow:w^d=v^d:=by
    calc
      _=markedBlaschke d u η (markedCollar d u η w):=(actual_marked_collar_equation hd hρ hρ₁ hu hη hw).2.symm
      _=markedBlaschke d u η (markedCollar d u η v):=congrArg _ he
      _=_:=(actual_marked_collar_equation hd hρ hρ₁ hu hη hv).2
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  have hR₁:‖collarPowerRoot d u η w‖ < 1:=(actual_marked_collar_power hd hρ hρ₁ hu hη hw).2.1
  have hR₂:‖collarPowerRoot d u η v‖ < 1:=(actual_marked_collar_power hd hρ hρ₁ hu hη hv).2.1
  have heR:collarPowerRoot d u η w=collarPowerRoot d u η v:=by
    unfold markedCollar at he
    have h:=congrArg (Pick.φ u) he
    simpa only [show Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η w))=collarPowerRoot d u η w from
      by simpa only [neg_neg] using Pick.φ_neg (a:=-u) (by rwa [norm_neg]) hR₁,
      show Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η v))=collarPowerRoot d u η v from
      by simpa only [neg_neg] using Pick.φ_neg (a:=-u) (by rwa [norm_neg]) hR₂] using h
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  unfold collarPowerRoot at heR
  simp only [div_pow,hPow] at heR
  exact (div_left_inj' hη0).mp (mul_right_cancel₀ (exp_ne_zero _) heR)

lemma one_add_re_pos_of_norm_lt {z:ℂ}(h:‖z‖ < 1):0 < (1+z).re:=by
  have hh:|z.re| ≤ ‖z‖:=abs_re_le_norm _
  have hL:-‖z‖ ≤ z.re:=(neg_le_neg hh).trans (neg_abs_le _)
  simp only [add_re,one_re]
  linarith

theorem actual_marked_collar_holomorphic {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1):
    DifferentiableOn ℂ (markedCollar d u η) (collarDomain d ρ):=by
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  let a:=(-u)^d
  let s:ℂ→ℂ:=fun w=>(w/η)^d
  have hsD:Differentiable ℂ s:=(differentiable_id.div_const η).pow d
  have ha:‖a‖ ≤ ρ:=by dsimp [a];simpa only [norm_pow,norm_neg] using hu
  have hsn(w:ℂ):‖s w‖=‖w‖^d:=by dsimp [s];rw [norm_pow,norm_div,hη,div_one]
  have hs0(w:ℂ)(hw:w∈collarDomain d ρ):s w ≠ 0:=
    norm_ne_zero_iff.1 (ne_of_gt ((hρ.trans_lt hw.1).trans_eq (hsn w).symm))
  have hArg(w:ℂ)(hw:w∈collarDomain d ρ):
      (1+a/s w)∈slitPlane∧(1+conj a*s w)∈slitPlane:=by
    constructor <;> apply Or.inl <;> apply one_add_re_pos_of_norm_lt
    · rw [norm_div,div_lt_one (norm_pos_iff.2 (hs0 w hw)),hsn]
      exact ha.trans_lt hw.1
    · rw [norm_mul,norm_conj]
      have hLT:‖s w‖ < 1:=by rw [hsn];exact pow_lt_one₀ (norm_nonneg _) hw.2 hd.ne'
      calc _ ≤ ‖a‖*1:=mul_le_mul_of_nonneg_left hLT.le (norm_nonneg _)
           _ < 1:=by simpa using ha.trans_lt hρ₁
  have hRoot:DifferentiableOn ℂ (collarPowerRoot d u η) (collarDomain d ρ):=by
    intro w hw
    have hX:DifferentiableAt ℂ (fun x=>1+a/s x) w:=
      (differentiableAt_const (c:=(1:ℂ))).add
        ((differentiableAt_const (c:=a)).div (hsD w) (hs0 w hw))
    have hY:DifferentiableAt ℂ (fun x=>1+conj a*s x) w:=
      (differentiableAt_const (c:=(1:ℂ))).add ((hsD w).const_mul _)
    have hL:=((differentiableAt_log (hArg w hw).1).comp w hX).sub
      ((differentiableAt_log (hArg w hw).2).comp w hY)
    have h: DifferentiableAt ℂ (collarPowerRoot d u η) w:=
      (differentiableAt_id.div_const η).mul ((hL.div_const (d:ℂ)).cexp)
    exact h.differentiableWithinAt
  exact (Pick.φ_diff (a:=-u) (by rwa [norm_neg])).comp hRoot (fun w hw=>
    mem_ball_zero_iff.2 (actual_marked_collar_power hd hρ hρ₁ hu hη hw).2.1)

theorem actual_markedBlaschke_critical_derivative {d:ℕ}(hd:2 ≤ d)
    {u η:ℂ}(hu:‖u‖ < 1):deriv (markedBlaschke d u η) u=0:=by
  let a:=(-u)^d
  let g:=Pick.φ u
  have huD:u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hu
  have ha:‖a‖ < 1:=by dsimp [a];rw [norm_pow,norm_neg];exact pow_lt_one₀ (norm_nonneg _) hu (by omega)
  have hg0:g u=0:=by simp [g,Pick.φ]
  have hg:HasDerivAt g (deriv g u) u:=((Pick.φ_diff hu).differentiableAt (isOpen_ball.mem_nhds huD)).hasDerivAt
  have hG:=hg.pow d
  have hG0:(g u)^d=0:=by rw [hg0,zero_pow (by omega:d ≠ 0)]
  have hD0:(d:ℂ)*(g u)^(d-1)*deriv g u=0:=by rw [hg0,zero_pow (by omega:d-1 ≠ 0),mul_zero,zero_mul]
  rw [hD0] at hG
  have hA:HasDerivAt (Pick.φ a) (deriv (Pick.φ a) ((g u)^d)) ((g u)^d):=
    ((Pick.φ_diff ha).differentiableAt (isOpen_ball.mem_nhds (by rw [hG0];exact mem_ball_self one_pos))).hasDerivAt
  have hComp:HasDerivAt (markedBlaschke d u η) 0 u:=by
    have hh:HasDerivAt (fun z=>η^d*Pick.φ a ((g z)^d)) (η^d*(deriv (Pick.φ a) ((g u)^d)*0)) u:=
      (hA.comp u hG).const_mul (η^d)
    unfold markedBlaschke
    simpa only [a,g,mul_zero] using hh
  exact hComp.deriv

/-- Actual strict Schwarz radius contraction for each degree at least two. -/
theorem actual_markedBlaschke_norm_lt {d:ℕ}(hd:2 ≤ d)
    {u η z:ℂ}(hu:‖u‖ < 1)(hη:‖η‖=1)(hz:‖z‖ < 1)(hz0:z ≠ 0):
    ‖markedBlaschke d u η z‖ < ‖z‖:=by
  let g:=markedBlaschke d u η
  have hg:DifferentiableOn ℂ g (ball (0:ℂ) 1):=markedBlaschke_holo (show 0 < d by omega) (η:=η) hu
  have hMap:MapsTo g (ball (0:ℂ) 1) (ball (0:ℂ) 1):=markedBlaschke_maps (show 0 < d by omega) hu hη
  have hg0:g 0=0:=markedBlaschke_zero d u η
  have hZ:z∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hz
  have hLE:‖g z‖ ≤ ‖z‖:=norm_le_norm_of_mapsTo_ball hg (hMap.mono_right ball_subset_closedBall) hg0 hz
  refine lt_of_le_of_ne hLE ?_
  intro he
  have hZnorm:‖z‖ ≠ 0:=norm_ne_zero_iff.2 hz0
  obtain ⟨k,hk,hEq⟩:=affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂:=1)
    hg (by rw [hg0];exact hMap.mono_right ball_subset_closedBall)
      ⟨z,hZ,by rw [dslope_of_ne _ hz0,slope_def_field,hg0,sub_zero,sub_zero,norm_div,he,
        div_self hZnorm,div_one]⟩
  have huD:u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hu
  have hLoc:g=ᶠ[𝓝 u] (fun w:ℂ=>w*k):=by
    filter_upwards [isOpen_ball.mem_nhds huD] with w hw
    have hh:=hEq hw
    simp only [hg0,sub_zero,zero_add,smul_eq_mul] at hh
    exact hh
  have hDer:deriv g u=k:=by
    rw [hLoc.deriv_eq]
    simpa using ((hasDerivAt_id' u).mul_const k).deriv
  have hZero:deriv g u=0:=actual_markedBlaschke_critical_derivative hd (η:=η) hu
  rw [hZero] at hDer
  rw [←hDer,norm_zero] at hk
  norm_num at hk

end GeneralMultibrot.ActualAKLSBlaschkeCollar
