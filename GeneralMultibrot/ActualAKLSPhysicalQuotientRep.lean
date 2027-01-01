/- A literal quotient representative in an open fundamental annulus
has continuous dependence on the original punctured coordinate; no
principal-log discontinuity is assumed away. Every projected marked
contour is exactly a true physical periodic ray in the local
linearizing disk (backshift first, then use the actual return). -/
module
public import GeneralMultibrot.ActualAKLSAccessContourCalibration

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnboundedPLYLin GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualAKLSContactQuotientGeometry GeneralMultibrot.ActualAKLSAccessQuotient
namespace GeneralMultibrot.ActualAKLSPhysicalQuotientRep
set_option maxHeartbeats 4500000

def represents (v:ℂ)(A:Set ℂ)(p w:ℂ):Prop:=
  w∈A∧∃z:ℂ,exp z=p∧quotient v z=w

def repDomain (v:ℂ)(A:Set ℂ):Set ℂ:={p|∃!w,represents v A p w}

def representative (v:ℂ)(A:Set ℂ)(p:ℂ):ℂ:=
  open Classical in if h:∃!w,represents v A p w then h.exists.choose else 0

theorem representative_has {v:ℂ}{A:Set ℂ}{p:ℂ}(hp:p∈repDomain v A):
    represents v A p (representative v A p):=by
  unfold representative
  have h:∃!w,represents v A p w:=hp
  rw [dif_pos h]
  exact h.exists.choose_spec

theorem representative_eq {v:ℂ}{A:Set ℂ}{p w:ℂ}(hp:p∈repDomain v A)
    (hw:represents v A p w):representative v A p=w:=
  ExistsUnique.unique hp (representative_has hp) hw

theorem actual_rep_domain_of_unique_translates {v:ℂ}{A:Set ℂ}{p w:ℂ}
    {u:ℂ}(hu:exp u=p)(hw:quotient v u=w)
    (hUnique:∃!k:ℤ,transverse v^k*w∈A):
    p∈repDomain v A:=by
  obtain ⟨k,hk,hkUnique⟩:=hUnique
  refine ⟨transverse v^k*w,⟨hk,u+(k:ℂ)*angularDeck,?_,?_⟩,?_⟩
  · rw [exp_add,hu,show exp ((k:ℂ)*angularDeck)=1 from exp_eq_one_iff.2 ⟨k,by unfold angularDeck;ring⟩,mul_one]
  · rw [quotient_int_add,hw];exact mul_comm _ _
  · rintro z ⟨hz,l,hl,hq⟩
    obtain ⟨j,hj⟩:=exp_eq_exp_iff_exists_int.1 (hl.trans hu.symm)
    change l=u+(j:ℂ)*angularDeck at hj
    rw [hj,quotient_int_add,hw,mul_comm] at hq
    have hA':transverse v^j*w∈A:=by change quotient v angularDeck^j*w∈A; rw [hq];exact hz
    have he:=hkUnique j hA'
    change transverse v^j*w=z at hq
    rw [he] at hq
    exact hq.symm

theorem actual_representative_continuousOn {v:ℂ}{A:Set ℂ}(hA:IsOpen A):
    ContinuousOn (representative v A) (repDomain v A):=by
  intro p hp
  obtain ⟨hw,z,hz,hQ⟩:=representative_has hp
  obtain ⟨g,hg,hg0,_,_,hR⟩:=exists_local_inverse (show AnalyticAt ℂ exp z by fun_prop)
    hz (hasDerivAt_exp z) (exp_ne_zero z)
  have hG:ContinuousAt (quotient v∘g) p:=(quotient_continuous v).continuousAt.comp hg.continuousAt
  have hP:∀ᶠ w in 𝓝 p,quotient v (g w)∈A:=hG.eventually (hA.mem_nhds (by rw [Function.comp_apply,hg0,hQ];exact hw))
  have hEq:representative v A=ᶠ[𝓝[repDomain v A] p]quotient v∘g:=by
    filter_upwards [hP.filter_mono nhdsWithin_le_nhds,hR.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hA' he hw'
    exact representative_eq hw' ⟨hA',g w,he,rfl⟩
  exact hG.continuousWithinAt.congr_of_eventuallyEq hEq (by change representative v A p=quotient v (g p);rw [hg0,hQ])

theorem actual_quotient_contour_implies_physical_ray {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a u v:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)(hPer:u^(d^n)=u)(hv:0<v.re)
    {r:ℝ}(hr:0<r){χ:ℂ→ℂ}
    (hLin:∀w∈ball (0:ℂ) r,(criticalIter d a)^[n] (χ ((exp v)⁻¹*w))=χ w)
    {L:ℝ→ℂ}(hSL:∀t,L (t+1)=L t+v)
    {T:ℝ}(hRay:∀t≤T,χ (exp (L t))=realRayTime d hd a u n t)
    {z l:ℂ}(hz:z∈ball (0:ℂ) r)(hl:exp l=z){t:ℝ}{m:ℤ}
    (hEq:quotient v l=transverse v^m*quotient v (L t)):
    ∃s:ℝ,χ z=realRayTime d hd a u n s:=by
  have hv0:v≠0:=fun h=>by rw [h,zero_re] at hv;exact (lt_irrefl _ hv)
  have he:quotient v l=quotient v (L t+(m:ℂ)*angularDeck):=by
    rw [quotient_int_add];exact hEq.trans (mul_comm _ _)
  obtain ⟨j,hj⟩:∃j:ℤ,l=L t+(m:ℂ)*angularDeck+(j:ℂ)*v:=(quotient_eq_iff hv0).1 he
  have hS:=real_deck_shift hSL j t
  have hzEq:z=exp (L (t+(j:ℝ))):=by
    rw [←hl,hj,hS,exp_add,exp_add,exp_add,
      show exp ((m:ℂ)*angularDeck)=1 from exp_eq_one_iff.2 ⟨m,by unfold angularDeck;ring⟩,mul_one]
  let lam:=exp v
  have hlam:1<‖lam‖:=by dsimp [lam];rw [norm_exp,Real.one_lt_exp_iff];exact hv
  have hlam0:lam≠0:=exp_ne_zero _
  have hBall(k:ℕ):(lam⁻¹)^k*z∈ball (0:ℂ) r:=by
    rw [mem_ball_zero_iff,norm_mul,norm_pow,norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg z)
      (pow_le_one₀ (inv_nonneg.2 (norm_nonneg _)) (inv_le_one_of_one_le₀ hlam.le))).trans_lt (mem_ball_zero_iff.1 hz)
  have hIter(k:ℕ):(((criticalIter d a)^[n]))^[k] (χ ((lam⁻¹)^k*z))=χ z:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [iterate_succ_apply,pow_succ',mul_assoc,hLin _ (hBall k),ih]
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hStep(s:ℝ):(criticalIter d a)^[n] (realRayTime d hd a u n s)=realRayTime d hd a u n (s+1):=by
    unfold realRayTime actualRay
    rw [map_iterate_ray hd (globalChart d hd) ha hu (Real.exp_pos _),hPer,add_mul,one_mul,Real.exp_add,
      Real.exp_log (zero_lt_one.trans hD),mul_comm]
  have hR(k:ℕ)(s:ℝ):(((criticalIter d a)^[n]))^[k] (realRayTime d hd a u n s)=realRayTime d hd a u n (s+(k:ℝ)):=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [iterate_succ_apply',ih,hStep];push_cast;ring_nf
  obtain ⟨N,hN⟩:=exists_nat_gt (t+(j:ℝ)-T)
  let s:=t+(j:ℝ)-(N:ℝ)
  have hs:s≤T:=by dsimp [s];linarith
  have hEqN:=real_deck_shift hSL (N:ℤ) s
  have hTime:s+(N:ℝ)=t+(j:ℝ):=by dsimp [s];ring
  push_cast at hEqN
  rw [hTime] at hEqN
  have hDown:(lam⁻¹)^N*z=exp (L s):=by
    rw [hzEq,hEqN,exp_add,exp_nat_mul]
    change (lam⁻¹)^N*(exp (L s)*lam^N)=exp (L s)
    rw [mul_comm (exp (L s)) (lam^N),←mul_assoc,←mul_pow,inv_mul_cancel₀ hlam0,one_pow,one_mul]
  have h:=hIter N
  rw [hDown,hRay s hs,hR] at h
  exact ⟨s+(N:ℝ),h.symm⟩

end GeneralMultibrot.ActualAKLSPhysicalQuotientRep
