/- Exact product factorization of the rotating unicritical return
and actual prescribed zeros. -/
module
public import GeneralMultibrot.UnboundedSiblingRootProduct
public import GeneralMultibrot.UnboundedActualComplexBasinFactor
public import GeneralMultibrot.UnboundedSiblingBlaschkeCircle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkeModel
open UnboundedSiblingRootProduct UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.ActualBasinBlaschke (m)
open GeneralMultibrot.UnboundedComplexTransfer
open GeneralMultibrot.ActualDynamicalRayOrder
set_option maxHeartbeats 2800000

def rootZero (t:ℝ) (w:ℂ):ℂ := (t-t*w)/(1-(t:ℂ)^2*w)
def rootPhase (t:ℝ) (w:ℂ):ℂ := ((starRingEnd ℂ) w-(t:ℂ)^2)/(1-(t:ℂ)^2*(starRingEnd ℂ) w)

lemma rootZero_maps {t:ℝ} (ht:0≤t) (ht1:t<1) {w:ℂ} (hw:‖w‖=1):
    ‖rootZero t w‖<1 := by
  have he:rootZero t w= -m (t:ℂ) ((t:ℂ)*w):=by
    unfold rootZero m
    rw [show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp,←neg_div]
    congr 1 <;> ring
  rw [he,norm_neg]
  exact mem_ball_zero_iff.1 (GeneralMultibrot.ActualBasinBlaschke.m_maps
    (by rw [norm_real,Real.norm_of_nonneg ht];exact ht1)
    (mem_ball_zero_iff.2 (by rw [norm_mul,norm_real,Real.norm_of_nonneg ht,hw,mul_one];exact ht1)))

lemma rootPhase_norm {t:ℝ} (ht:0≤t) (ht1:t<1) {w:ℂ} (hw:‖w‖=1):
    ‖rootPhase t w‖=1 := by
  have he:rootPhase t w=m ((t^2:ℝ):ℂ) ((starRingEnd ℂ) w):=by
    unfold rootPhase m
    rw [show (starRingEnd ℂ) ((t^2:ℝ):ℂ)=((t^2:ℝ):ℂ) by simp]
    push_cast
    rfl
  rw [he]
  apply moebius_circle_norm (by rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];nlinarith)
  rw [Complex.norm_conj,hw]

lemma rootZero_ne {t:ℝ} (ht:0<t) (ht1:t<1) {w:ℂ} (hw:‖w‖=1) (hw1:w≠1):
    rootZero t w≠0 := by
  unfold rootZero
  have hD:1-(t:ℂ)^2*w≠0:=by
    have h:=moebius_den_ne (a:=((t^2:ℝ):ℂ)) (z:=w)
      (by rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];nlinarith) hw.le
    simpa using h
  apply div_ne_zero _ hD
  intro h
  have he:t*(1-w)=0:=by linear_combination h
  exact hw1 (by have hh:1-w=0:=(mul_eq_zero.1 he).resolve_left (by exact_mod_cast ht.ne');exact (sub_eq_zero.1 hh).symm)

lemma mobius_real_closed {t:ℝ} (ht:0≤t) (ht1:t<1) {z:ℂ} (hz:‖z‖≤1):
    ‖mobius (t:ℂ) z‖≤1 := by
  have he:mobius (t:ℂ) z= -m (t:ℂ) z:=by
    unfold mobius m;rw [show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp,←neg_div];congr 1;ring
  rw [he,norm_neg]
  have htC:‖(t:ℂ)‖<1:=by rw [norm_real,Real.norm_of_nonneg ht];exact ht1
  rcases hz.lt_or_eq with h|h
  · exact (mem_ball_zero_iff.1 (GeneralMultibrot.ActualBasinBlaschke.m_maps htC (mem_ball_zero_iff.2 h))).le
  · rw [moebius_circle_norm htC h]

/-- Literal single unit-root factor is the actual Möbius factor
with its prescribed zero and unit phase. -/
theorem rotated_mobius_factor {t:ℝ} (ht:0≤t) (ht1:t<1) {w z:ℂ} (hw:‖w‖=1) (hz:‖z‖≤1):
    mobius (t:ℂ) ((starRingEnd ℂ) w*mobius (t:ℂ) z)=rootPhase t w*m (rootZero t w) z := by
  let T:ℂ:=(t:ℂ)
  let e:ℂ:=(starRingEnd ℂ) w
  let a:=rootZero t w
  let c:=1-T^2*e
  let p:=e-T^2
  have hT:(starRingEnd ℂ) T=T:=by simp [T]
  have hE:e*w=1:=by dsimp [e];rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw];norm_num
  have hc:c≠0:=by
    have h:=moebius_den_ne (a:=((t^2:ℝ):ℂ)) (z:=e)
      (by rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];nlinarith)
      (by dsimp [e];rw [Complex.norm_conj,hw])
    simpa [c,T] using h
  have hc':1-T^2*w≠0:=by
    have h:=moebius_den_ne (a:=((t^2:ℝ):ℂ)) (z:=w)
      (by rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];nlinarith) hw.le
    simpa [T] using h
  have hp:p=e*(1-T^2*w):=by dsimp [p];linear_combination T^2*hE
  have haEq:p*a=T*(e-1):=by
    rw [hp]
    change e*(1-T^2*w)*((T-T*w)/(1-T^2*w))=T*(e-1)
    rw [mul_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ hc']
    linear_combination -T*hE
  have hConjA:c*(starRingEnd ℂ) a=T*(1-e):=by
    dsimp [a,rootZero,c,e,T]
    rw [map_div₀,map_sub,map_mul,map_sub,map_mul,map_pow]
    simp only [map_one,Complex.conj_ofReal]
    change c*((T-T*e)/c)=T*(1-e)
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hc]
    ring
  have hNum:T*(1-T*z)-e*(T-z)=p*(z-a):=by dsimp [p] at haEq ⊢;linear_combination haEq
  have hDen:(1-T*z)-T*e*(T-z)=c*(1-(starRingEnd ℂ) a*z):=by
    dsimp [c] at hConjA ⊢
    linear_combination z*hConjA
  have hzD:1-T*z≠0:=by
    have h:=moebius_den_ne (a:=T) (z:=z) (by dsimp [T];rw [norm_real,Real.norm_of_nonneg ht];exact ht1) hz
    rwa [hT] at h
  have hBig:1-T*(e*mobius T z)≠0:=by
    have hNom:‖e*mobius T z‖≤1:=by dsimp [e];rw [norm_mul,Complex.norm_conj,hw,one_mul];exact mobius_real_closed ht ht1 hz
    have h:=moebius_den_ne (a:=T) (z:=e*mobius T z) (by dsimp [T];rw [norm_real,Real.norm_of_nonneg ht];exact ht1) hNom
    rwa [hT] at h
  have haD:1-(starRingEnd ℂ) a*z≠0:=moebius_den_ne (rootZero_maps ht ht1 hw) hz
  have hAlg:mobius T (e*mobius T z)=
    (T*(1-T*z)-e*(T-z))/((1-T*z)-T*e*(T-z)):=by
    have hd2:((1-T*z)-T*e*(T-z))≠0:=by rw [hDen];exact mul_ne_zero hc haD
    unfold mobius at hBig ⊢
    field_simp [hzD,hd2,hBig]
  rw [hAlg,hNum,hDen]
  change p*(z-a)/(c*(1-(starRingEnd ℂ) a*z))=(p/c)*((z-a)/(1-(starRingEnd ℂ) a*z))
  rw [mul_div_mul_comm]

/-- The whole actual rotating unicritical return is literally a
finite Blaschke product, with d−1 explicit nonzero additional zeros. -/
theorem actual_product_model {k:ℕ} (hk:0<k) {t:ℝ} (ht:0<t) (ht1:t<1)
    {κ:ℂ} (hκ:‖κ‖=1):
    ∃ P:Product k,(∀ j,P.a j=rootZero t (ω j.succ)) ∧
      ∀ z∈closedBall (0:ℂ) 1,P.B z=κ*complexReturn (k+1) (t:ℂ) z := by
  let a:=fun j:Fin k=>rootZero t (ω j.succ)
  let eta:=κ*∏ j:Fin k,rootPhase t (ω j.succ)
  have hW(j:Fin (k+1)):‖ω j‖=1:=norm_phaseAngle _
  have hω0:ω (0:Fin (k+1))=1:=by simp [ω,phaseAngle]
  have hNo(j:Fin k):ω j.succ≠1:=by
    intro h
    have e:=congrArg Fin.val (ω_inj (by omega) (h.trans hω0.symm))
    simpa using e
  have hEta:‖eta‖=1:=by
    dsimp [eta]
    rw [norm_mul,hκ,norm_prod,one_mul]
    exact Finset.prod_eq_one fun j _=>rootPhase_norm ht.le ht1 (hW _)
  let P:Product k:=⟨a,eta,hEta,fun j=>rootZero_maps ht.le ht1 (hW _),fun j=>rootZero_ne ht ht1 (hW _) (hNo _)⟩
  refine ⟨P,fun _=>rfl,?_⟩
  intro z hz
  let Y:=mobius (t:ℂ) z
  have hzN:‖z‖≤1:=mem_closedBall_zero_iff.1 hz
  have hY:‖Y‖≤1:=mobius_real_closed ht.le ht1 hzN
  have hProd (x y:ℂ):(∏ j : Fin (k+1), (x-(starRingEnd ℂ) (ω j)*y))=x^(k+1)-y^(k+1):=by
    have he:=congrArg (starRingEnd ℂ) (root_product_homogeneous (d:=k+1) (by omega) ((starRingEnd ℂ) x) ((starRingEnd ℂ) y))
    simpa [map_prod] using he
  have hF:∏ j:Fin (k+1),mobius (t:ℂ) ((starRingEnd ℂ) (ω j)*Y)=complexReturn (k+1) (t:ℂ) z:=by
    change (∏ j : Fin (k+1), ((t:ℂ)-(starRingEnd ℂ) (ω j)*Y)/(1-(t:ℂ)*((starRingEnd ℂ) (ω j)*Y)))=_
    have he(j:Fin (k+1)):1-(t:ℂ)*((starRingEnd ℂ) (ω j)*Y)=1-(starRingEnd ℂ) (ω j)*((t:ℂ)*Y):=by ring
    simp_rw [he]
    rw [Finset.prod_div_distrib,hProd,hProd]
    simp [complexReturn,mobius,Y,one_pow,mul_pow]
  have hF' := hF
  simp_rw [show ∀ j:Fin (k+1),mobius (t:ℂ) ((starRingEnd ℂ) (ω j)*Y)=rootPhase t (ω j)*m (rootZero t (ω j)) z from
    fun j=>rotated_mobius_factor ht.le ht1 (hW j) hzN] at hF'
  rw [Fin.prod_univ_succ] at hF'
  have hPhase0:rootPhase t 1=1:=by unfold rootPhase;simp;exact_mod_cast (show 1-(t:ℝ)^2≠0 by nlinarith)
  have hZero0:rootZero t 1=0:=by simp [rootZero]
  rw [hω0,hPhase0,hZero0,one_mul] at hF'
  simp only [m, map_zero,zero_mul,sub_zero,div_one] at hF'
  unfold Product.B
  dsimp [P,eta,a]
  rw [←hF',Finset.prod_mul_distrib]
  ring

end GeneralMultibrot.UnboundedSiblingBlaschkeModel
