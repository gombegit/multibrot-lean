/- Genuine unrotated moving critical-value disk return, with
joint continuous derivative in an actual neighborhood of each
circle point. The inverse-branch geometry must not assume a
boundary-convergent Fatou chart. -/
module
public import GeneralMultibrot.UnboundedActualSiblingMarkedProduct
public import GeneralMultibrot.UnboundedSiblingBlaschkeCircle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open CriticalValueBlaschkeMotion ActualBasinBlaschke UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 2000000

def Family.returnMap {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H)(z:ℂ):ℂ:=
  m (-F.v s) (F.χ s*(m (F.u s) z)^d)

def mobiusDer (a z:ℂ):ℂ:=(1-(starRingEnd ℂ) a*a)/(1-(starRingEnd ℂ) a*z)^2

lemma mobius_hasDeriv_nonpole {a z:ℂ} (h:1-(starRingEnd ℂ) a*z≠0):
    HasDerivAt (m a) (mobiusDer a z) z:=by
  have hN:HasDerivAt (fun w:ℂ =>w-a) 1 z:=(hasDerivAt_id z).sub_const a
  have hD:HasDerivAt (fun w:ℂ =>1-(starRingEnd ℂ) a*w) (-(starRingEnd ℂ) a) z:=by
    simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)).const_sub (1:ℂ)
  convert hN.div hD h using 1
  · funext w; rfl
  · unfold mobiusDer
    congr 1
    ring

def Family.returnDer {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H)(z:ℂ):ℂ:=
  mobiusDer (-F.v s) (F.χ s*(m (F.u s) z)^d)*
    (F.χ s*((d:ℂ)*(m (F.u s) z)^(d-1)*mobiusDer (F.u s) z))

lemma Family.circle_return {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H){z:ℂ}(hz:‖z‖=1):
    ‖F.returnMap s z‖=1:=by
  have h:=F.data s
  have hIn:=moebius_circle_norm h.1 hz
  unfold Family.returnMap
  apply moebius_circle_norm
  · simpa using h.2.1
  rw [norm_mul,h.2.2.1,norm_pow,hIn,one_pow,mul_one]

lemma Family.circle_iterate {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H){z:ℂ}(hz:‖z‖=1)(q:ℕ):
    ‖(F.returnMap s)^[q] z‖=1:=by
  induction q with
  | zero=>exact hz
  | succ q ih=>rw [iterate_succ_apply'];exact F.circle_return s ih

theorem Family.return_joint_local {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)
    (s:H) {z:ℂ} (hz:‖z‖=1):
    ContinuousAt (fun p:H × ℂ =>F.returnMap p.1 p.2) (s,z) ∧
    ContinuousAt (fun p:H × ℂ =>F.returnDer p.1 p.2) (s,z) ∧
    ∀ᶠ p in 𝓝 (s,z),HasDerivAt (F.returnMap p.1) (F.returnDer p.1 p.2) p.2 ∧
      (1<‖p.2‖→1<‖F.returnMap p.1 p.2‖) := by
  let U:H × ℂ→ℂ:=fun p =>F.u p.1
  let V:H × ℂ→ℂ:=fun p => -F.v p.1
  let χ:H × ℂ→ℂ:=fun p =>F.χ p.1
  have hUc:Continuous U:=(F.u_continuous hd).comp continuous_fst
  have hVc:Continuous V:=((F.v_continuous hd).comp continuous_fst).neg
  have hχc:Continuous χ:=(F.χ_continuous hd).comp continuous_fst
  have hsU:‖U (s,z)‖<1:=(F.data s).1
  have hsV:‖V (s,z)‖<1:=by simpa [V] using (F.data s).2.1
  have hD1:1-(starRingEnd ℂ) (U (s,z))*z≠0:=moebius_den_ne hsU hz.le
  let X:H × ℂ→ℂ:=fun p =>m (U p) p.2
  have hXc:ContinuousAt X (s,z):=by
    unfold X m
    exact (continuous_snd.sub hUc).continuousAt.div
      (continuous_const.sub (hUc.star.mul continuous_snd)).continuousAt hD1
  let Y:H × ℂ→ℂ:=fun p =>χ p*(X p)^d
  have hYc:ContinuousAt Y (s,z):=hχc.continuousAt.mul (hXc.pow d)
  have hYN:‖Y (s,z)‖=1:=by
    unfold Y χ X
    rw [norm_mul,(F.data s).2.2.1,norm_pow,moebius_circle_norm hsU hz,one_pow,mul_one]
  have hD2:1-(starRingEnd ℂ) (V (s,z))*Y (s,z)≠0:=moebius_den_ne hsV hYN.le
  have hM:ContinuousAt (fun p:H × ℂ =>F.returnMap p.1 p.2) (s,z):=by
    change ContinuousAt (fun p =>m (V p) (Y p)) (s,z)
    unfold m
    exact (hYc.sub hVc.continuousAt).div
      (continuousAt_const.sub (hVc.continuousAt.star.mul hYc)) hD2
  have hD1c:ContinuousAt (fun p:H × ℂ =>1-(starRingEnd ℂ) (U p)*p.2) (s,z):=
    (continuous_const.sub (hUc.star.mul continuous_snd)).continuousAt
  have hD2c:ContinuousAt (fun p:H × ℂ =>1-(starRingEnd ℂ) (V p)*Y p) (s,z):=
    continuousAt_const.sub (hVc.continuousAt.star.mul hYc)
  have hE1:ContinuousAt (fun p:H × ℂ =>mobiusDer (U p) p.2) (s,z):=by
    unfold mobiusDer
    exact ((continuous_const.sub (hUc.star.mul hUc)).continuousAt).div (hD1c.pow 2) (pow_ne_zero _ hD1)
  have hE2:ContinuousAt (fun p:H × ℂ =>mobiusDer (V p) (Y p)) (s,z):=by
    unfold mobiusDer
    exact ((continuous_const.sub (hVc.star.mul hVc)).continuousAt).div (hD2c.pow 2) (pow_ne_zero _ hD2)
  have hDer:ContinuousAt (fun p:H × ℂ =>F.returnDer p.1 p.2) (s,z):=
    hE2.mul (hχc.continuousAt.mul ((continuousAt_const.mul (hXc.pow (d-1))).mul hE1))
  refine ⟨hM,hDer,?_⟩
  filter_upwards [hD1c.eventually_ne hD1,hD2c.eventually_ne hD2] with p h1 h2
  have hIn:=mobius_hasDeriv_nonpole h1
  have hP:=((hIn.pow d).const_mul (χ p))
  have hOut:=mobius_hasDeriv_nonpole h2
  constructor
  · have he:=hOut.comp p.2 hP
    convert he using 1 <;> rfl
  · intro hlt
    have hIn':1<‖X p‖:=moebius_outside_norm (F.data p.1).1 hlt h1
    have hY':1<‖Y p‖:=by unfold Y χ;rw [norm_mul,(F.data p.1).2.2.1,one_mul,norm_pow];exact one_lt_pow₀ hIn' (by omega)
    exact moebius_outside_norm (by simpa [V] using (F.data p.1).2.1) hY' h2

end GeneralMultibrot.CriticalValueBlaschkeMotion
