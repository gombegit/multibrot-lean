/-
At a true satellite parabolic point, the finite angular orbit of
one periodic dynamic ray has exact numerator rotation. The local
petal-order index, not the complex argument of a repelling
multiplier inside the component, supplies the orientation.
-/
module
public import GeneralMultibrot.FiniteOrbitIndexOrdering
public import GeneralMultibrot.ActualRepellingSectorIndex
public import GeneralMultibrot.ActualParabolicRayDirection
public import GeneralMultibrot.SatelliteMultiplicityComplete

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRepellingSectorIndex GeneralMultibrot.FiniteOrbitIndexOrdering
open GeneralMultibrot.ActualParabolicRayDirection GeneralMultibrot.ParabolicPetal
open GeneralMultibrot.SatelliteMultiplicity GeneralMultibrot.UnboundedSatelliteBifurcation
namespace GeneralMultibrot.ActualSatelliteParabolicRotation
set_option maxHeartbeats 2400000

/-- The actual polynomial return factor has exactly k parabolic
repelling directions for primitive k-th root multiplier. -/
theorem actual_satellite_parabolic_factor {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    {c v:ℂ} (hv:ExactPeriodicPoint d c v p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d c v p) k):
    ∃ P:Polynomial ℂ,P.eval 0≠0 ∧
      ∀ w,orbitPoint d c (v+w) (p*k)=v+w+w^(k+1)*P.eval w:=by
  have hN:0<p*k:=Nat.mul_pos hv.1 (by omega)
  have hfix:PeriodicPointOfPeriod d c v (p*k):=⟨hN,
    (show IsPeriodicPt (criticalIter d c) p v from hv.periodic.2).mul_const k⟩
  have hμ:cycleMultiplier d c v (p*k)=1:=by rw [cycleMultiplier_multiple hv.periodic,hPrim.pow_eq_one]
  obtain ⟨j,P,hj,hP0,hfac⟩:=actual_parabolic_factor hd hN hfix.2 hμ
  have hP:AnalyticAt ℂ (fun w:ℂ=>P.eval w) 0:=analyticAt_poly_eval P 0
  have he:(fun w=>centeredReturn d (p*k) c v w-w)=
      (fun w:ℂ=>w^(j+1))*(fun w:ℂ=>P.eval w):=by
    funext w
    have hh:=hfac w
    change orbitPoint d c (v+w) (p*k)=_ at hh
    simp only [centeredReturn,Pi.mul_apply]
    rw [hh]
    ring
  have ho:=actual_satellite_return_order hd hk hv hPrim
  have hPow:AnalyticAt ℂ (fun w:ℂ=>w^(j+1)) 0:=by simpa using analyticAt_id.fun_pow (j+1)
  rw [he,analyticOrderAt_mul hPow hP] at ho
  have hpOrd:analyticOrderAt (fun w:ℂ=>P.eval w) 0=0:=by
    by_contra h
    exact hP0 (hP.analyticOrderAt_ne_zero.1 h)
  rw [hpOrd,add_zero] at ho
  have ho':analyticOrderAt (fun w:ℂ=>w^(j+1)) 0=((j+1:ℕ):ℕ∞):=by
    change analyticOrderAt ((id:ℂ→ℂ)^(j+1)) 0=_
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one]
  rw [ho'] at ho
  have hjk:j=k:=by
    have hEq:j+1=k+1:=by exact_mod_cast ho
    omega
  subst j
  exact ⟨P,hP0,hfac⟩

/-- Exact positive angle enumeration of a true satellite orbit.
All angles belong to the orbit of the given anchor, and the
positive cyclic shift under d^p is the prescribed numerator.
This statement can be instantiated simultaneously on the center
using the same actual phase orbit and on the parabolic root. -/
theorem actual_parabolic_orbit_rotation {d p k ν:ℕ} (hd:2≤d) (hk:2≤k)
    {c v:ℂ} (hc:c∈multibrotSet d) (hv:ExactPeriodicPoint d c v p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d c v p) k)
    (hXi:cycleMultiplier d c v p=phaseAngle ((ν:ℝ)/k))
    {ν':ℤ} (hInv:(k:ℤ)∣(ν:ℤ)*ν'-1)
    {a:ℝ} (ha:a∈landingAngles d hd c v)
    (haP:phaseAngle a^(d^(p*k))=phaseAngle a):
    ∃ θ:ℤ→ℝ,StrictMono θ ∧
      (∀r,∃ j<k,∃ b:ℤ,θ r=(d:ℝ)^(p*j)*a+b) ∧
      (∀r,θ (r+k)=θ r+1) ∧
      (∀r,∃ b:ℤ,(d:ℝ)^p*θ r=θ (r+ν)+b) ∧
      (∀r,θ r∈landingAngles d hd c v) := by
  classical
  let A:=fun j:ℕ=>(d:ℝ)^(p*j)*a
  let Θ:Set ℝ:={x|∃j<k,∃b:ℤ,x=A j+b}
  let D:ℝ:=(d:ℝ)^p
  have hk0:0<k:=by omega
  have hN:0<p*k:=Nat.mul_pos hv.1 hk0
  have hdP:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hvF:orbitPoint d c v p=v:=hv.periodic.2
  have hA_step:∀j,A (j+1)=D*A j:=by
    intro j
    dsimp [A,D]
    rw [Nat.mul_succ,pow_add]
    ring
  have hAl:∀j,A j∈landingAngles d hd c v:=by
    intro j
    induction j with
    | zero=>simpa [A] using ha
    | succ j ih=>rw [hA_step];exact landingAngles_mul hd hc hvF ih
  have hΘl:∀θ∈Θ,θ∈landingAngles d hd c v:=by
    rintro θ ⟨j,hj,b,rfl⟩
    exact landingAngles_add_int (hAl j) b
  have hΘs:∀x∈Θ,∀b:ℤ,x+b∈Θ:=by
    rintro x ⟨j,hj,n,rfl⟩ b
    exact ⟨j,hj,n+b,by push_cast;ring⟩
  have hAP:∀j,phaseAngle (A j)=(phaseAngle a)^(d^(p*j)):=by
    intro j
    unfold A
    rw [show (d:ℝ)^(p*j)=((d^(p*j):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hΘP:∀θ∈Θ,phaseAngle θ^(d^(p*k))=phaseAngle θ:=by
    rintro θ ⟨j,hj,b,rfl⟩
    rw [phaseAngle_add_int,hAP,←pow_mul,Nat.mul_comm (d^(p*j)) (d^(p*k)),pow_mul,haP]
  have hΘD:∀θ∈Θ,D*θ∈Θ:=by
    rintro θ ⟨j,hj,b,rfl⟩
    have hE:D*(A j+b)=A (j+1)+((d^p:ℕ):ℤ)*b:=by
      rw [hA_step];dsimp [D];push_cast;ring
    rw [hE]
    by_cases h:j+1<k
    · exact ⟨j+1,h,(d^p:ℕ)*b,by push_cast;ring⟩
    · have he:j+1=k:=by omega
      have hh:phaseAngle (A k)=phaseAngle (A 0):=by
        rw [hAP,hAP,show d^(p*0)=1 by simp,pow_one,haP]
      obtain ⟨n,hn⟩:=phaseAngle_eq_iff.1 hh
      have hA0:A k=A 0+(n:ℤ):=by exact hn
      rw [he,hA0]
      exact ⟨0,hk0,n+(d^p:ℕ)*b,by push_cast;ring⟩
  obtain ⟨P,hP0,hfac⟩:=actual_satellite_parabolic_factor hd hk hv hPrim
  have hLift:∀θ∈Θ,∃ L,Lift d hd c v θ L:=fun θ hθ=>exists_lift hd hc θ (hΘl θ hθ)
  choose LL hLL using hLift
  let L:=fun θ=>if h:θ∈Θ then LL θ h else (fun _=>0)
  have hL:∀θ∈Θ,Lift d hd c v θ (L θ):=by
    intro θ hθ
    simpa only [L,dite_eq_left hθ] using hLL θ hθ
  have hIdx:∀θ∈Θ,∃ j:ℤ,Idx (P.eval 0) k (L θ) j:=by
    intro θ hθ
    apply exists_idx hP0 (hL θ hθ).log.arc.cont
    have hdir:=actual_parabolic_ray_repelling_direction hd hN hc hk0 hP0 hfac (hΘl θ hθ) (hΘP θ hθ)
    simpa only [(hL θ hθ).log.eq] using hdir
  choose JJ hJJ using hIdx
  let J:=fun θ=>if h:θ∈Θ then JJ θ h else 0
  have hJ:∀θ∈Θ,Idx (P.eval 0) k (L θ) (J θ):=by
    intro θ hθ
    simpa only [J,dite_eq_left hθ] using hJJ θ hθ
  have hJm:MonotoneOn J Θ:=by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with h|rfl
    · exact (hJ x hx).mono (hJ y hy) (hL x hx).log.arc (hL y hy).log.arc
        ((hL x hx).dis hd hc (hL y hy) h.ne) ((hL x hx).below hd hc (hL y hy) h)
    · exact le_rfl
  have hJshift:∀x∈Θ,∀b:ℤ,J (x+b)=J x+k*b:=by
    intro x hx b
    have hL':L (x+b)=(fun s=>L x s+(2*Real.pi*b:ℝ)*I):=
      ((hL x hx).add b).unique (hL _ (hΘs _ hx b))
    have hI:Idx (P.eval 0) k (L (x+b)) (J x+k*b):=hL'.symm ▸ (hJ x hx).add b
    exact (hJ _ (hΘs _ hx b)).unique hI
  have hJstep:∀x∈Θ,(k:ℤ)∣J (D*x)-(J x+(ν:ℤ)):=by
    intro x hx
    have hDx:=hΘD x hx
    have hD:HasDerivAt ((criticalIter d c)^[p]) (phaseAngle ((ν:ℝ)/k)) v:=by
      rw [←hXi]
      exact hasDerivAt_orbitPoint d c v p
    have hE:∀s,exp (L (D*x) (s+Real.log D))=((criticalIter d c)^[p]) (v+exp (L x s))-v:=by
      intro s
      rw [(hL (D*x) hDx).log.eq,(hL x hx).log.eq]
      rw [show v+(pr d hd c x s-v)=pr d hd c x s by ring]
      change _=orbitPoint d c (pr d hd c x s) p-v
      rw [pr_iterate hd hc]
    obtain ⟨m,hm⟩:=idx_map hk0 hD hvF (hJ x hx) (hJ _ hDx) (hL x hx).log.arc hE
    exact ⟨m,by rw [hm];ring⟩
  have hA_mem:∀j<k,A j∈Θ:=fun j hj=>⟨j,hj,0,by simp⟩
  have hJorb:∀j<k,(k:ℤ)∣J (A j)-(J (A 0)+(ν:ℤ)*j):=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>
      intro hj
      obtain ⟨m,hm⟩:=ih (by omega)
      obtain ⟨n,hn⟩:=hJstep _ (hA_mem j (by omega))
      rw [hA_step]
      exact ⟨m+n,by push_cast;linear_combination hn+hm⟩
  obtain ⟨θ,hθM,hθJ,hθP,hθInv⟩:=exists_ordered_sector_enumeration hk0 hInv
    (Θ:=Θ) (A:=A) (J:=J) (fun _=>Iff.rfl) hJm hJshift hJorb
  have hIntPer:∀r b:ℤ,θ (r+(k:ℤ)*b)=θ r+b:=by
    intro r b
    induction b using Int.induction_on with
    | zero=>simp
    | succ b ih=>
      rw [show r+(k:ℤ)*(b+1)=r+k*b+k by ring,hθP,ih]
      push_cast;ring
    | pred b ih=>
      have hh:=hθP (r+k*(-b-1))
      rw [show r+(k:ℤ)*(-b-1)+k=r+k*(-b) by ring,ih] at hh
      push_cast at hh ⊢
      linarith
  refine ⟨θ,hθM,fun r=>(hθJ r).1,hθP,?_,fun r=>hΘl _ (hθJ r).1⟩
  intro r
  obtain ⟨b,hb⟩:=hJstep _ (hθJ r).1
  rw [(hθJ r).2] at hb
  have hEq:J (D*θ r)=r+ν+k*b:=by linarith
  have hBack:=hθInv _ (hΘD _ (hθJ r).1)
  rw [hEq,hIntPer] at hBack
  exact ⟨b,hBack.symm⟩

end GeneralMultibrot.ActualSatelliteParabolicRotation
