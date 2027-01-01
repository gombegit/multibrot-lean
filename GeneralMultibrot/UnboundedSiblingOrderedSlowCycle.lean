/- Select the minimal actual ray angle of the slow orbit and prove
all its positive phases are ordered inside the standard [0,1) cut.
The cyclic multiplier product is invariant under every genuine
phase shift, so the rotation estimate is not lost by this choice. -/
module
public import GeneralMultibrot.UnboundedSiblingPositiveRotation
public import GeneralMultibrot.ActualOrderedReturnRayOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingOrderedSlowCycle
open UnboundedSiblingBlaschkePolynomials UnboundedSiblingPositiveRotation
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualOrderedReturnRayOrbit
set_option maxHeartbeats 2000000

lemma Product.densityIter_shift {k:ℕ} (P:Product k) (z:ℂ) (q:ℕ):
    P.densityIter z (q+1)=P.densityIter (P.B z) q*P.density z:=by
  induction q with
  | zero=>simp [Product.densityIter]
  | succ q ih=>rw [Product.densityIter,iterate_succ_apply,ih,Product.densityIter];ring

lemma Product.densityIter_periodic_shift {k q:ℕ} (hk:0<k) (P:Product k)
    {z:ℂ} (hz:‖z‖=1) (hFix:P.B^[q] z=z):
    P.densityIter (P.B z) q=P.densityIter z q:=by
  have h:=Product.densityIter_shift P z q
  rw [Product.densityIter,hFix] at h
  have hD:0<P.density z:=zero_lt_one.trans (P.density_gt hk hz)
  apply mul_right_cancel₀ hD.ne'
  linarith

lemma Product.densityIter_periodic_iterate {k q:ℕ} (hk:0<k) (P:Product k)
    {z:ℂ} (hz:‖z‖=1) (hFix:P.B^[q] z=z) (i:ℕ):
    P.densityIter (P.B^[i] z) q=P.densityIter z q:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have he:P.B^[q] (P.B^[i] z)=P.B^[i] z:=by
      rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,hFix]
    rw [iterate_succ_apply',Product.densityIter_periodic_shift hk P (P.iterate_circle_norm hz i) he,ih]

lemma phase_repr_unique {x y:ℝ} (hx:x∈Ico 0 1) (hy:y∈Ico 0 1)
    (he:phaseAngle x=phaseAngle y):x=y:=by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
  have hL:(-1:ℝ)<(k:ℝ):=by linarith [hx.1,hy.2]
  have hH:(k:ℝ)<1:=by linarith [hx.2,hy.1]
  have hL':(-1:ℤ)<k:=by exact_mod_cast hL
  have hH':k<1:=by exact_mod_cast hH
  have hk0:k=0:=by omega
  simpa [hk0] using hk

theorem actual_ordered_slow_cycle {k q:ℕ} (hk:0<k) (hq:2≤q):
    ∃ ε>0,∀ (P:Product k) {b:ℂ} {δ:ℝ},‖b‖=1→P.B^[q] b=b→
      0≤δ→P.densityIter b q≤1+δ→
      (q:ℝ)*(k:ℝ)*Real.sqrt δ<ε/2→
      (∀ i<q,‖P.μ^i-phaseAngle ((i:ℝ)/q)‖<ε/2)→
      ∃ (a:ℂ) (x:ℕ→ℝ), (∃ j<q,a=P.B^[j] b) ∧
        P.B^[q] a=a ∧ ‖a‖=1 ∧ P.densityIter a q≤1+δ ∧
        (∀ i<q,x i∈Ico 0 1 ∧ phaseAngle (x i)=P.B^[i] a) ∧
        (∀ i j,i<j→j<q→x i<x j):=by
  obtain ⟨ε,hε,hPos⟩:=positive_lifts_near_rotation hq
  refine ⟨ε,hε,?_⟩
  intro P b δ hb hFix hδ hD hSmall hμ
  have hAngle(i:Fin q):∃y:ℝ,y∈Ico 0 1∧phaseAngle y=P.B^[i.val] b:=by
    obtain ⟨y,hy⟩:=exists_real_angle (P.iterate_circle_norm hb i.val)
    refine ⟨Int.fract y,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    rwa [phaseAngle_fract]
  choose y hY hYphase using hAngle
  have hne:(Finset.univ:Finset (Fin q)).Nonempty:=⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hMin⟩:=Finset.exists_min_image Finset.univ y hne
  let a:=P.B^[j.val] b
  have ha:‖a‖=1:=P.iterate_circle_norm hb _
  have haFix:P.B^[q] a=a:=by
    dsimp [a];rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,hFix]
  have haSlow:P.densityIter a q≤1+δ:= (Product.densityIter_periodic_iterate hk P hb hFix _).trans_le hD
  have hClose(i:ℕ)(hi:i<q):‖P.B^[i] a-phaseAngle ((i:ℝ)/q)*a‖<ε:=by
    have h1:=P.slow_orbit_rotation hk ha hδ haSlow (show i≤q by omega)
    have hiR:(i:ℝ)≤q:=by exact_mod_cast hi.le
    have h1':‖P.B^[i] a-P.μ^i*a‖<ε/2:=h1.trans_lt
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hiR (by positivity)) (Real.sqrt_nonneg _)).trans_lt hSmall)
    have h2:‖P.μ^i*a-phaseAngle ((i:ℝ)/q)*a‖<ε/2:=by rw [←sub_mul,norm_mul,ha,mul_one];exact hμ i hi
    have he:P.B^[i] a-phaseAngle ((i:ℝ)/q)*a=
      (P.B^[i] a-P.μ^i*a)+(P.μ^i*a-phaseAngle ((i:ℝ)/q)*a):=by ring
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨x,hx0,hPhase,hMono,hUpper⟩:=hPos (fun i=>P.B^[i] a) (y j)
    (by simpa [a] using hYphase j)
    (fun i hi=>P.iterate_circle_norm ha i) (by simpa using hClose)
  have hxRange(i:ℕ)(hi:i<q):x i∈Ico 0 1:=by
    have hx0L:0≤x 0:=by rw [hx0];exact (hY j).1
    have hxL:0≤x i:=by
      rcases eq_or_lt_of_le (Nat.zero_le i) with he|he
      · simpa [←he] using hx0L
      · exact hx0L.trans (hMono 0 i he hi).le
    refine ⟨hxL,?_⟩
    by_contra! hbad
    let l:Fin q:=⟨(i+j.val)%q,Nat.mod_lt _ (by omega)⟩
    have hPre:IsPeriodicPt P.B q b:=hFix
    have hPhaseEq:phaseAngle (x i-1)=phaseAngle (y l):=by
      rw [show x i-1=x i+((-1:ℤ):ℝ) by push_cast;ring,phaseAngle_add_int,hPhase i hi,hYphase l]
      dsimp [a,l]
      rw [←iterate_add_apply]
      exact (hPre.iterate_mod_apply _).symm
    have hlt:x i-1<y j:=by linarith [hUpper i hi]
    have hSmallRep:x i-1∈Ico (0:ℝ) 1:=⟨by linarith,by linarith [(hY j).2]⟩
    have he:=phase_repr_unique hSmallRep (hY l) hPhaseEq
    have hyMin:=hMin l (Finset.mem_univ _)
    rw [←he] at hyMin
    exact (not_lt_of_ge hyMin) hlt
  exact ⟨a,x,⟨j.val,j.isLt,rfl⟩,haFix,ha,haSlow,fun i hi=>⟨hxRange i hi,hPhase i hi⟩,hMono⟩

end GeneralMultibrot.UnboundedSiblingOrderedSlowCycle
