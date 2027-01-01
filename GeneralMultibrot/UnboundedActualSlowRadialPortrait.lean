/- One genuine canonical slow q-portrait persists along the actual
positive satellite multiplier radius. A finite-label pigeonhole and
exact physical derivative comparison produce the arbitrarily close
near-neutral physical branch visits. -/
module
public import GeneralMultibrot.UnboundedActualRadialSlowSelection
public import GeneralMultibrot.UnboundedActualRadialLabelAccess
public import GeneralMultibrot.UnboundedSiblingFiniteLabels
public import GeneralMultibrot.UnboundedActualAccessMultiplierTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedSiblingMovingAccess UnboundedSiblingCircleTracking UnboundedSiblingCircleLift
open UnboundedSiblingFiniteLabels UnboundedSiblingBlaschkePolynomials UnboundedSiblingOrderedSlowCycle
open UnboundedActualAccessMultiplierTransfer FatouComponentCover RationalRayLanding
open ActualDynamicalRayOrder
set_option maxHeartbeats 3000000

structure SlowRadialPortrait {k p q:ℕ} (hk:0<k) (hq:2≤q)
    {H:Set ℂ} (F:Family (k+1) p H) (C:Ico (0:ℝ) 1→H) where
  η : Ico (0:ℝ) 1→ℂ
  T : Ico (0:ℝ) 1→Ico (0:ℝ) 1
  K : ℕ→ℤ
  j : ℤ
  D : Fin q→Ico (0:ℝ) 1→Access
  ηcont : Continuous η
  ηnorm : ∀ s,‖η s‖=1
  ηmark : ∀ s:Ico (0:ℝ) 1,0<(s:ℝ)→η s=F.u (C s)/‖F.u (C s)‖
  Tcont : Continuous T
  Tnorm : ∀ s,(T s:ℝ)=‖F.u (C s)‖
  ηreturn : ∀ s:Ico (0:ℝ) 1,∀ z∈closedBall (0:ℂ) 1,F.returnMap (C s) (η s*z)=η s*phaseAngle (1/(q:ℝ))*
    UnboundedComplexTransfer.complexReturn (k+1) (‖F.u (C s)‖:ℂ) z
  Dcont : ∀ i,Continuous (fun s=>(D i s).z)
  Ddata : ∀ i s,(D i s).b=η s*phaseAngle (markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) (T s) (K i.val)) ∧
      (D i s).G=(F.returnMap (C s))^[q] ∧ (D i s).ψ=(F.G (C s)).ψ ∧
      (D i s).physical=(criticalIter (k+1) (C s:ℂ))^[p*q] ∧
      (D i s).physical (D i s).z=(D i s).z ∧
      1<‖cycleMultiplier (k+1) (C s:ℂ) (D i s).z (p*q)‖ ∧
      deriv (D i s).G (D i s).b=((D i s).β:ℂ) ∧
      (D i s).z∈closure (fatouComponent (k+1) (C s) (C s)) ∧
      (D i s).z∉fatouComponent (k+1) (C s) (C s)
  bin : ∀ u:Ico (0:ℝ) 1,
      (∀ i<q,markLift (d:=k+1) (q:=1) (by omega) one_pos (1/(q:ℝ)) u j <
        markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i) ∧
        markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i) <
        markLift (d:=k+1) (q:=1) (by omega) one_pos (1/(q:ℝ)) u (j+1)) ∧
      (∀ i l,i<l→l<q→markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i) <
        markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K l)) ∧
      (∀ i<q,phaseAngle (liftReturn (k+1) (1/(q:ℝ)) u
          (markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i))) =
        phaseAngle (markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K ((i+1)%q))))
  slow : ∀ ε τ:ℝ,0<ε→0<τ→∃ s:Ico (0:ℝ) 1,1-τ<(s:ℝ) ∧
      ∀ i:Fin q,‖cycleMultiplier (k+1) (C s:ℂ) (D i s).z (p*q)‖<1+ε

theorem Family.exists_slow_radial_portrait {k p q:ℕ} (hk:0<k) (hp:0<p) (hq:2≤q)
    {H:Set ℂ} (F:Family (k+1) p H) (C:Ico (0:ℝ) 1→H) (hC:Continuous C)
    (hμ:∀ s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (F.a (C s)) p=(s:ℝ)*phaseAngle (1/(q:ℝ))):
    Nonempty (SlowRadialPortrait hk hq F C) := by
  have hd:2≤k+1:=by omega
  have hq0:0<q:=by omega
  let θ:ℝ:=1/(q:ℝ)
  let δ:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by dsimp [δ];positivity
  classical
  have hPick(n:ℕ):=F.radial_slow_selection hk hq C hμ (hδ n) (hδ n)
  choose! s ηn P a K j hs0 hsProx hηN hηEq haN haFix haSlow hSemi t ht hRep hPhase hBin using hPick
  obtain ⟨B,hB⟩:=finite_labels_bound (k+1) q θ
  have hKBound:∀ᶠ n in (atTop:Filter ℕ),∀ i:Fin q,K n i.val∈Icc (-B) B:=Eventually.of_forall fun n i=>
    hB _ _ (hRep n i.val i.isLt) _ (markLift_eq hd hq0 θ (t n) (K n i.val))
  obtain ⟨K₀,hFreq⟩:=frequent_constant_labels (fun (n:ℕ) (i:Fin q)=>K n i.val) hKBound
  let KK:ℕ→ℤ:=fun i=>if hi:i<q then K₀ ⟨i,hi⟩ else 0
  have hSame(n:ℕ)(hn:(fun i:Fin q=>K n i.val)=K₀)(i:ℕ)(hi:i<q):K n i=KK i:=by
    dsimp [KK];rw [dif_pos hi]
    exact congrFun hn ⟨i,hi⟩
  obtain ⟨n₀,hn₀⟩:=hFreq.exists
  let J:=j n₀
  have hBinK(u:Ico (0:ℝ) 1):=hBin n₀ u
  obtain ⟨η,T,hηC,hηN',hηMark,hTC,hTnorm,hηReturn,hAccess⟩:=F.radial_label_access hk hp hq0 C hC θ hμ
  choose D hDcont hDdata using (fun i:Fin q=>hAccess (KK i.val))
  let Portrait:SlowRadialPortrait hk hq F C:={
    η:=η
    T:=T
    K:=KK
    j:=J
    D:=D
    ηcont:=hηC
    ηnorm:=hηN'
    ηmark:=hηMark
    Tcont:=hTC
    Tnorm:=hTnorm
    ηreturn:=hηReturn
    Dcont:=hDcont
    Ddata:=hDdata
    bin:=by
      intro u
      obtain ⟨hG,hOrd,hFwd⟩:=hBin n₀ u
      refine ⟨?_,?_,?_⟩
      · intro i hi
        rw [←hSame n₀ hn₀ i hi]
        exact hG i hi
      · intro i l hil hl
        rw [←hSame n₀ hn₀ i (hil.trans hl),←hSame n₀ hn₀ l hl]
        exact hOrd i l hil hl
      · intro i hi
        rw [←hSame n₀ hn₀ i hi,←hSame n₀ hn₀ ((i+1)%q) (Nat.mod_lt _ hq0)]
        exact hFwd i hi
    slow:=?_}
  refine ⟨Portrait⟩
  intro ε τ hε hτ
  have hδlim:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hPowLim:Tendsto (fun n=>(1+δ n)^5) atTop (𝓝 (1:ℝ)):=by simpa using (hδlim.const_add 1).pow 5
  obtain ⟨n,hn,hδτ,hδε⟩:=(hFreq.and_eventually ((hδlim.eventually_lt_const hτ).and
      (hPowLim.eventually_lt_const (by linarith : (1:ℝ)<1+ε)))).exists
  refine ⟨s n,by linarith [hsProx n],?_⟩
  intro i
  let z:=((P n).B^[i.val] (a n))
  have hz:‖z‖=1:=(P n).iterate_circle_norm (haN n) _
  have hzFix:(P n).B^[q] z=z:=by dsimp [z];rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,haFix]
  have hzSlow:(P n).densityIter z q<1+δ n:=by
    dsimp [z]
    rw [Product.densityIter_periodic_iterate hk (P n) (haN n) (haFix n)]
    exact haSlow n
  have hηE:η (s n)=ηn n:=(hηMark _ (hs0 n)).trans (hηEq n).symm
  have hTE:T (s n)=t n:=Subtype.ext ((hTnorm _).trans (ht n).symm)
  have hDE:(D i (s n)).b=ηn n*z:=by
    rw [(hDdata i (s n)).1,hηE,hTE,←hSame n hn i.val i.isLt,hPhase n i.val i.isLt]
  have hG:(D i (s n)).G=(F.returnMap (C (s n)))^[q]:=(hDdata i (s n)).2.1
  have hDerTrue:HasDerivAt (D i (s n)).G ((D i (s n)).β:ℂ) (ηn n*z):=by
    have hUnit:‖(D i (s n)).b‖=1:=(D i (s n)).bnorm
    have hJ:HasDerivAt ((F.returnMap (C (s n)))^[q]) (F.iterateDer (C (s n)) ((D i (s n)).b) q) ((D i (s n)).b):=
      (F.iterate_joint_local hd (C (s n)) hUnit q).2.2.self_of_nhds.1
    rw [←hG] at hJ
    have hDer:=hJ.deriv
    rw [(hDdata i (s n)).2.2.2.2.2.2.1] at hDer
    rw [hDer,←hDE]
    exact hJ
  have hRotate(l:ℕ)(w:ℂ)(hw:w∈closedBall (0:ℂ) 1):
      (F.returnMap (C (s n)))^[l] (ηn n*w)=ηn n*((P n).B^[l] w):=by
    induction l with
    | zero=>rfl
    | succ l ih=>
      rw [iterate_succ_apply',ih,iterate_succ_apply']
      exact hSemi n _ (mem_closedBall_zero_iff.2 ((P n).iterate_closed hk (mem_closedBall_zero_iff.1 hw) l))
  have hEq:((D i (s n)).β:ℂ)=((P n).densityIter z q:ℂ):=
    rotated_iterate_boundary_deriv hk (P n) (hηN n) hz hzFix hDerTrue
      (by rw [hG];exact hRotate q)
  have hEqR:(D i (s n)).β=(P n).densityIter z q:=by exact_mod_cast hEq
  have hψ:(D i (s n)).ψ=(F.G (C (s n))).ψ:=(hDdata i (s n)).2.2.1
  have hK:MapsTo (D i (s n)).ψ (ball 0 1) (filledJuliaSet (k+1) (C (s n):ℂ)):=by
    rw [hψ]
    intro w hw
    exact interior_subset (connectedComponentIn_subset _ _ ((F.G (C (s n))).ψbij.mapsTo hw))
  have hUpper:= Access.actual_multiplier_upper (D i (s n)) hd (Nat.mul_pos hp hq0)
    (hDdata i (s n)).2.2.2.1
    (by rw [hψ];exact (F.G (C (s n))).ψbij.injOn) hK
  rw [hEqR] at hUpper
  exact hUpper.trans_lt ((pow_lt_pow_left₀ hzSlow (zero_lt_one.trans ((P n).iterate_density_gt hk hz hq0)).le (by omega)).trans hδε)

end GeneralMultibrot.CriticalValueBlaschkeMotion
