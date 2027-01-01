/- True critical-coordinate ratios needed for all-old-cycle
multiplier lower bound. Fixed small modulus yields a small
return difference; fixed radial child deficit yields distance
to every other actual phase. -/
module
public import GeneralMultibrot.UnboundedAreaCriticalModel
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaCriticalModel GeneralMultibrot.UnboundedDelayBasinRatio
open GeneralMultibrot.UnboundedKoebeGrowth
namespace GeneralMultibrot.UnboundedAreaCriticalRatios
set_option maxHeartbeats 2000000

lemma secant_lower_local {g:ℂ → ℂ}(hg:DifferentiableOn ℂ g (ball 0 1))(hi:InjOn g (ball 0 1))
    {u w:ℂ}(hw:w∈ball (0:ℂ) 1)(hsub:ball u ‖w-u‖⊆ball 0 1):
    ‖w-u‖*‖deriv g u‖/4≤‖g w-g u‖:=by
  by_cases he:w=u
  · rw [he,sub_self,norm_zero,zero_mul,zero_div,sub_self,norm_zero]
  · have hR:0<‖w-u‖:=norm_pos_iff.2 (sub_ne_zero.2 he)
    by_contra! h
    obtain ⟨v,hv,hEq⟩:=KoebeQuarter.quarter' hR (hg.mono hsub) (hi.mono hsub)
      (show g w∈ball (g u) (‖w-u‖*‖deriv g u‖/4) by rw [mem_ball_iff_norm];exact h)
    have hh:=hi (hsub hv) hw hEq
    rw [hh,mem_ball_iff_norm] at hv
    exact (lt_irrefl _ hv)

theorem Crit.small_return_ratio {d p:ℕ}{c:ℂ}{lam:ℝ}(hd:2≤d)(M:Crit d p c lam)
    (hlam:0≤lam)(hr:‖M.u‖≤1/4)(k:ℕ)(hk:0<k):
    ‖orbitPoint d c 0 (p*k)-orbitPoint d c 0 (p*(k+1))‖≤512*lam*‖orbitPoint d c 0 (p*k)‖:=by
  let r:=‖M.u‖
  let R:=‖deriv M.g 0‖
  let w:=M.B^[k] M.u
  let v:=M.B^[k+1] M.u
  have hR:0<R:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball M.gd M.gi (mem_ball_self one_pos))
  have hr0:0≤r:=norm_nonneg _
  have hr1:r≤1/4:=hr
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨hw,hwn,heW⟩:=M.orbit hd j
  obtain ⟨hv,hvn,heV⟩:=M.orbit hd (j+1)
  change w∈ball (0:ℂ) 1 at hw
  change v∈ball (0:ℂ) 1 at hv
  change ‖w‖≤r^d at hwn
  change ‖v‖≤r^d at hvn
  change orbitPoint d c 0 (p*(j+1))=M.g w at heW
  change orbitPoint d c 0 (p*(j+1+1))=M.g v at heV
  have hrP:r^d≤r/4:=by
    have h:r^d≤r^2:=pow_le_pow_of_le_one hr0 (by linarith) hd
    exact h.trans (by nlinarith [mul_nonneg hr0 (show 0≤1/4-r by linarith)])
  have hw2:‖w‖≤1/2:=hwn.trans (hrP.trans (by linarith))
  have hv2:‖v‖≤1/2:=hvn.trans (hrP.trans (by linarith))
  have hGrow(z:ℂ)(hz:‖z‖≤1/2)(hZ:‖z‖≤r^d):‖M.g z-M.g 0‖≤4*R*r^d:=by
    have h:=growth M.gd M.gi (hz.trans_lt (by norm_num))
    change ‖M.g z-M.g 0‖≤R*‖z‖/(1-‖z‖)^2 at h
    refine h.trans ?_
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < 1-‖z‖ by linarith))).2
    have hSq:(1/2:ℝ)^2≤(1-‖z‖)^2:=pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h1:R*‖z‖≤R*r^d:=mul_le_mul_of_nonneg_left hZ hR.le
    have h2:=mul_le_mul_of_nonneg_left hSq (show 0≤4*R*r^d by positivity)
    nlinarith
  have hNumer:‖M.g w-M.g v‖≤8*R*r^d:=by
    have h:=norm_sub_le (M.g w-M.g 0) (M.g v-M.g 0)
    rw [sub_sub_sub_cancel_right] at h
    linarith [hGrow w hw2 hwn,hGrow v hv2 hvn]
  have hDist:r/2≤‖w-M.u‖:=by
    have h:=norm_sub_norm_le M.u w
    rw [norm_sub_rev] at h
    change r-‖w‖≤‖w-M.u‖ at h
    linarith [hwn.trans hrP]
  have hWD:‖w-M.u‖≤5*r/4:=by
    have h:=norm_sub_le w M.u
    change ‖w-M.u‖≤‖w‖+r at h
    linarith [hwn.trans hrP]
  have hSub:ball M.u ‖w-M.u‖⊆ball (0:ℂ) 1:=by
    intro y hy
    rw [mem_ball_iff_norm] at hy
    rw [mem_ball_zero_iff]
    have h:=norm_add_le (y-M.u) M.u
    rw [sub_add_cancel] at h
    change ‖y‖≤‖y-M.u‖+r at h
    linarith
  have hDer:R/8≤‖deriv M.g M.u‖:=by
    have h: R*(1-r)/(1+r)^3≤‖deriv M.g M.u‖:=(distortion M.gd M.gi M.hu).2
    refine le_trans ?_ h
    apply (le_div_iff₀ (by positivity)).2
    have h1:(1+r)^3≤(3/2:ℝ)^3:=pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤R/8 by positivity)
    nlinarith [mul_nonneg hR.le (show 0≤1/2-r by linarith)]
  have hDen:R*r/64≤‖M.g w‖:=by
    have h:=secant_lower_local M.gd M.gi hw hSub
    rw [M.gu,sub_zero] at h
    have hD:=mul_le_mul hDist hDer (by positivity) (norm_nonneg _)
    nlinarith
  have hMult:=M.multiplier_lower hd hlam
  change r^(d-1)≤lam at hMult
  have h1:r^d≤lam*r:=by
    rw [show d=d-1+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right hMult hr0
  have h2:8*R*r^d≤512*lam*‖M.g w‖:=by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0≤8*R by positivity),
      mul_le_mul_of_nonneg_left hDen (show 0≤512*lam by positivity)]
  rw [heW,heV]
  exact hNumer.trans h2

/-- For the genuine child attracting basin at a fixed multiplier
deficit, the first return of 0 cannot be too close to a different
phase relative to its own distance to 0. -/
theorem Crit.other_phase_ratio {d p:ℕ}{c:ℂ}{lam e:ℝ}(hd:2≤d)(M:Crit d p c lam)
    (hl:1/2≤lam)(he:0<e)(hDef:e≤1-lam){i:ℕ}(hi:¬p∣i):
    ‖orbitPoint d c 0 p‖≤(128*(d:ℝ)^4/e^4)*‖orbitPoint d c 0 p-orbitPoint d c 0 i‖:=by
  let r:=‖M.u‖
  let R:=‖deriv M.g 0‖
  let a:=e/(d:ℝ)
  have hR:0<R:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball M.gd M.gi (mem_ball_self one_pos))
  have hr0:0≤r:=norm_nonneg _
  have hr1:r<1:=M.hu
  have ha:0<a:=by dsimp[a];positivity
  have hDefR:a≤1-r:=by
    have h:1-lam≤(d:ℝ)*(1-r):=(modulus_from_return_multiplier hd hr0 hr1 hl M.mult).2
    dsimp[a];rw [div_le_iff₀ (by positivity)];simpa only [mul_comm (1-r) (d:ℝ)] using hDef.trans h
  have ha1:a≤1:=by linarith
  let w:=M.B M.u
  have hw:‖w‖≤r:=M.shrink _ (mem_ball_zero_iff.2 M.hu)
  have hw1:‖w‖<1:=hw.trans_lt hr1
  have hRet:orbitPoint d c 0 p=M.g w:=by simpa [w,M.gu] using M.conj M.u (mem_ball_zero_iff.2 M.hu)
  have hGrow(z:ℂ)(hz:‖z‖≤r):‖M.g z-M.g 0‖≤R/a^2:=by
    have h:=growth M.gd M.gi (hz.trans_lt hr1)
    change ‖M.g z-M.g 0‖≤R*‖z‖/(1-‖z‖)^2 at h
    refine h.trans ?_
    apply (div_le_div_iff₀ (sq_pos_of_pos (show 0 < 1-‖z‖ by linarith)) (sq_pos_of_pos ha)).2
    have hSq:a^2≤(1-‖z‖)^2:=pow_le_pow_left₀ ha.le (by linarith) _
    calc R*‖z‖*a^2≤R*1*a^2:=by gcongr;linarith
      _≤R*(1-‖z‖)^2:=by rw [mul_one];gcongr
  have hNumer:‖M.g w‖≤2*R/a^2:=by
    have h:=norm_sub_le (M.g w-M.g 0) (M.g M.u-M.g 0)
    rw [sub_sub_sub_cancel_right,M.gu,sub_zero] at h
    calc
      _≤‖M.g w-M.g 0‖+‖M.g M.u-M.g 0‖:=by simpa only [M.gu] using h
      _≤R/a^2+R/a^2:=add_le_add (hGrow w hw) (hGrow M.u le_rfl)
      _=_:=by rw [←add_div];ring
  have hSub:ball w (a/2)⊆ball (0:ℂ) 1:=by
    intro y hy
    rw [mem_ball_iff_norm] at hy
    rw [mem_ball_zero_iff]
    have h:=norm_add_le (y-w) w
    rw [sub_add_cancel] at h
    linarith
  have hDer:R*a/8≤‖deriv M.g w‖:=by
    have h: R*(1-‖w‖)/(1+‖w‖)^3≤‖deriv M.g w‖:=(distortion M.gd M.gi hw1).2
    refine le_trans ?_ h
    apply (le_div_iff₀ (by positivity)).2
    have h1:(1+‖w‖)^3≤(2:ℝ)^3:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _≤R*a/8*2^3:=by gcongr
      _=R*a:=by ring
      _≤_:=by gcongr;linarith
  have hDen:R*a^2/64≤‖M.g w-orbitPoint d c 0 i‖:=by
    by_contra! h
    have h1:R*a^2/64≤(a/2)*‖deriv M.g w‖/4:=by
      nlinarith only [mul_le_mul_of_nonneg_left hDer ha.le]
    obtain ⟨z,hz,heq⟩:=KoebeQuarter.quarter' (show 0<a/2 by positivity) (M.gd.mono hSub) (M.gi.mono hSub)
      (show orbitPoint d c 0 i∈ball (M.g w) ((a/2)*‖deriv M.g w‖/4) by
        rw [mem_ball_iff_norm,norm_sub_rev];exact h.trans_le h1)
    exact M.out i hi ⟨z,hSub hz,heq⟩
  have hFinal:2*R/a^2≤(128/a^4)*‖M.g w-orbitPoint d c 0 i‖:=by
    apply (div_le_iff₀ (by positivity)).2
    have h:=mul_le_mul_of_nonneg_left hDen (show 0≤128/a^4 by positivity)
    have he':(128/a^4)*(R*a^2/64)*a^2=2*R:=by field_simp;ring
    rw [←he']
    gcongr
  rw [hRet]
  refine hNumer.trans (hFinal.trans_eq ?_)
  dsimp[a];rw [div_pow];field_simp <;> ring
end GeneralMultibrot.UnboundedAreaCriticalRatios
