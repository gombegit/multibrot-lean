/- Genuine based internal chart on the open log-halfplane, exact
hyperbolic metric comparison and uniform arm-start / deck costs. -/
module
public import GeneralMultibrot.UnboundedShortenDiskAdapter
public import GeneralMultibrot.UnboundedActualFrameSideSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree Univ differentiableOn_of_lift)
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
namespace GeneralMultibrot.UnboundedActualArmHalfplane
set_option maxHeartbeats 2000000


lemma actual_based_arm_hol {d n:ℕ} {c:ℂ} (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j≤n)
    {Q A:ℂ→ℂ} (hQ:Univ (GeneralMultibrot.UnboundedActualCenterWind.centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y))):
    DifferentiableOn ℂ A {y|0<y.re}:=by
  have hO:IsOpen {y:ℂ|0<y.re}:=isOpen_lt continuous_const continuous_re
  have hSub:{y:ℂ|0<y.re}⊆H:=fun y hy=>show 0≤y.re from le_of_lt hy
  obtain ⟨B,hB⟩:=G.chart j hj
  have hBd:DifferentiableOn ℂ (G.H j) (ball 0 1):=hB.symm ▸ B.holo
  refine differentiableOn_of_lift hO (hBd.comp (by fun_prop) (fun y hy=>?_)) (hAc.mono hSub) (fun y hy=>hAe _ (hSub hy)) ?_
  · rw [mem_ball_zero_iff,norm_exp,neg_re,Real.exp_lt_one_iff]
    exact neg_neg_of_pos hy
  · intro y hy
    have hAy:=mem_ball1.2 (hAm _ (hSub hy))
    exact ⟨deriv Q (A y),hQ.deriv_ne _ hAy,((hQ.diff.analyticAt (isOpen_ball.mem_nhds hAy)).hasStrictDerivAt)⟩

def logHp (z:ℂ):ℂ:=-(2*(π:ℂ)*I)*z
lemma logHp_re (z:ℂ):(logHp z).re=2*π*z.im:=by unfold logHp;simp [mul_re,mul_im]
lemma logHp_H {z:ℂ} (hz:0<z.im):logHp z∈H:=by
  change 0≤(logHp z).re
  rw [logHp_re]
  positivity

def phasePt (φ t:ℝ) (ht:0<t):ℍ:=⟨(φ:ℂ)+(t:ℂ)*I,by simp [ht]⟩
lemma phasePt_re (φ t:ℝ) (ht:0<t):(phasePt φ t ht).re=φ:=by simp [phasePt]
lemma phasePt_im (φ t:ℝ) (ht:0<t):(phasePt φ t ht).im=t:=by simp [phasePt]

lemma logHp_phasePt (φ t:ℝ) (ht:0<t):
    logHp (phasePt φ t ht:ℂ)=((2*π*t:ℝ):ℂ)+angleLog φ:=by
  unfold logHp phasePt angleLog
  push_cast
  ring_nf
  simp

/-- The actual lifted internal map is Schwarz-Pick from the genuine
logarithmic half-plane to the based disk. -/
theorem dd_arm_log [Deg:DynamicsDegree] {A:ℂ→ℂ}
    (hAd:DifferentiableOn ℂ A {y|0<y.re}) (hAm:∀y∈H,‖A y‖<1) (z w:ℍ):
    dd (A (logHp z)) (A (logHp w))≤dist z w:=by
  let M:ℂ→ℂ:=fun u=>A (logHp (cay z u))
  have hPos:∀u∈ball (0:ℂ) 1,0<(logHp (cay z u)).re:=by
    intro u hu
    rw [logHp_re]
    have h:=cay_im z (mem_ball1.1 hu)
    positivity
  have hH:∀u∈ball (0:ℂ) 1,logHp (cay z u)∈H:=fun u hu=>(hPos u hu).le
  have hMd:DifferentiableOn ℂ M (ball 0 1):=
    hAd.comp ((show Differentiable ℂ logHp by unfold logHp;fun_prop).differentiableOn.comp
      (fun u hu=>(diff_cay z (mem_ball1.1 hu)).differentiableWithinAt) (fun u _=>mem_univ _)) hPos
  have hMm:MapsTo M (ball 0 1) (ball 0 1):=fun u hu=>mem_ball1.2 (hAm _ (hH _ hu))
  have h:=dd_map hMd hMm (a:=0) (b:=ycay z w) (by simp) (norm_ycay_lt _ _)
  dsimp [M] at h
  rwa [cay_zero,cay_ycay,dd_zero_ycay,dist_comm w z] at h

lemma armMidHeight_pos:0<Real.log 2/(2*π):=by positivity

/-- Uniform hyperbolic horizontal link at fixed internal modulus
1/2, including any bounded integer deck shift. -/
theorem dd_arm_horizontal [Deg:DynamicsDegree] {A:ℂ→ℂ}
    (hAd:DifferentiableOn ℂ A {y|0<y.re}) (hAm:∀y∈H,‖A y‖<1) (α β:ℝ):
    dd (A ((Real.log 2:ℂ)+angleLog α)) (A ((Real.log 2:ℂ)+angleLog β))≤
      (2*π/Real.log 2)*|α-β|:=by
  let t:=Real.log 2/(2*π)
  have ht:0<t:=armMidHeight_pos
  let z:=phasePt α t ht
  let w:=phasePt β t ht
  have he:2*π*t=Real.log 2:=by dsimp [t];field_simp
  have h:=dd_arm_log hAd hAm z w
  dsimp [z,w] at h
  rw [logHp_phasePt,logHp_phasePt,he] at h
  apply h.trans
  have hDist:=UpperHalfPlane.dist_le_dist_coe_div_sqrt z w
  have hNorm:dist (z:ℂ) (w:ℂ)=|α-β|:=by
    rw [dist_eq_norm]
    change ‖((α:ℂ)+(t:ℂ)*I)-((β:ℂ)+(t:ℂ)*I)‖=_
    rw [show ((α:ℂ)+(t:ℂ)*I)-((β:ℂ)+(t:ℂ)*I)=((α-β:ℝ):ℂ) by push_cast;ring,norm_real,Real.norm_eq_abs]
  rw [hNorm,show z.im=t from phasePt_im _ _ _,show w.im=t from phasePt_im _ _ _,←sq,Real.sqrt_sq ht.le] at hDist
  calc _ ≤ |α-β|/t:=hDist
    _ = (2*π/Real.log 2)*|α-β|:=by dsimp [t];field_simp

/-- Uniform vertical link at the same actual phase/logarithmic angle. -/
theorem dd_arm_vertical [Deg:DynamicsDegree] {A:ℂ→ℂ}
    (hAd:DifferentiableOn ℂ A {y|0<y.re}) (hAm:∀y∈H,‖A y‖<1) (α:ℝ)
    {t u:ℝ} (ht:0<t) (hu:0<u):
    dd (A ((t:ℂ)+angleLog α)) (A ((u:ℂ)+angleLog α))≤|Real.log t-Real.log u|:=by
  let t':ℝ:=t/(2*π)
  let u':ℝ:=u/(2*π)
  have ht':0<t':=by dsimp [t'];positivity
  have hu':0<u':=by dsimp [u'];positivity
  let z:=phasePt α t' ht'
  let w:=phasePt α u' hu'
  have he1:2*π*t'=t:=by dsimp [t'];field_simp
  have he2:2*π*u'=u:=by dsimp [u'];field_simp
  have he3:z.re=w.re:=by simp [z,w,phasePt_re]
  have h:=dd_arm_log hAd hAm z w
  dsimp [z,w] at h
  rw [logHp_phasePt,logHp_phasePt,he1,he2] at h
  apply h.trans
  rw [UpperHalfPlane.dist_of_re_eq he3,Real.dist_eq]
  rw [show z.im=t' from phasePt_im _ _ _,show w.im=u' from phasePt_im _ _ _]
  rw [show t'=t/(2*π) from rfl,show u'=u/(2*π) from rfl,Real.log_div ht.ne' (by positivity),Real.log_div hu.ne' (by positivity)]
  ring_nf
  exact le_rfl

section physical
variable [Deg:CuspDegree]

/-- Genuine half-internal-radius base arm cost. -/
theorem actual_frame_midpoint_distance {C:ℝ} (hC:1≤C):
    ∃ B:ℝ,0<B∧∀ F:Frame C,∀ c:ℂ,∀ (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀i,dd 0 ((T i).A (Real.log 2))≤Real.log F.k+B:=by
  obtain ⟨C',hCC,hD⟩:=data_of_frame hC
  obtain ⟨C₉,hC₉,h69⟩:=lemma_6_9a (hC.trans hCC)
  refine ⟨Real.log (2*C₉),Real.log_pos (by linarith),?_⟩
  intro F c G T hT hTau i
  obtain ⟨D,A,hk,_,_,_,_,hη,hy,hτ,hx,_⟩:=hD F
  have hx':(T i).A (Real.log 2)=D.x i:=by
    rw [hx]
    have he:2*π*GeneralMultibrot.UnboundedCenterAreaDegree.s₀=Real.log 2:=by
      unfold GeneralMultibrot.UnboundedCenterAreaDegree.s₀;field_simp
    have hh:=(hT i).A_real _ GeneralMultibrot.UnboundedCenterAreaDegree.s₀_pos
    rw [(hTau i).1,(hTau i).2.1,(hTau i).2.2] at hh
    simpa [Frame.x,he] using hh
  have hDef:1/(C₉*F.k)≤1-‖(T i).A (Real.log 2)‖:=by simpa [←hx',hk] using (h69 D A i).1
  have hn:‖(T i).A (Real.log 2)‖<1:=(hT i).A_maps _ (by change 0≤((Real.log 2:ℝ):ℂ).re;rw [Complex.ofReal_re];exact Real.log_nonneg one_le_two)
  apply Real.exp_le_exp.1
  have hk0:0<(F.k:ℝ):=by exact_mod_cast (show 0<F.k by have := F.two_le; omega)
  rw [exp_dd_zero hn,Real.exp_add,Real.exp_log hk0,Real.exp_log (by positivity)]
  unfold Pick.E
  rw [div_le_iff₀ (by linarith)]
  have hh:=mul_le_mul_of_nonneg_left hDef (show 0≤2*C₉*(F.k:ℝ) by positivity)
  have hE:2*C₉*(F.k:ℝ)*(1/(C₉*F.k))=2:=by field_simp
  rw [hE] at hh
  nlinarith

end physical
end GeneralMultibrot.UnboundedActualArmHalfplane
