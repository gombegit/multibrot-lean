/- A pair of already recovered periodic endpoints of a gap of the
actual ray family cannot have different intrinsic limiting phases:
one true preimage root strictly between the two intrinsic phases
would have a physical antecedent inside the alleged gap by global
hybrid circular order. Only dense regular rational lifts are used,
not a continuous extension of the whole circle. -/
module
public import GeneralMultibrot.ActualAKLSRelativeCircleOrder
public import GeneralMultibrot.ActualHybridMarkedPreimagePhases
@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels GeneralMultibrot.ActualAKLSRelativeCircleOrder
namespace GeneralMultibrot.ActualPrimitiveClosedAngleGapCollapse
set_option maxHeartbeats 2500000

lemma actual_dense_phase_roots_in_interval {d:ℕ}(hd:2≤d){v:ℂ}(hv:‖v‖=1)
    {P Q:ℝ}(hPQ:P<Q):∃m:ℕ,∃s∈Ioo P Q,(phaseAngle s)^(d^m)=v:=by
  obtain ⟨θ,hθ⟩:=exists_real_angle hv
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨m,hm⟩:=((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_gt_atTop (1/(Q-P))).exists
  let D:ℝ:=(d:ℝ)^m
  have hD:0<D:=by dsimp[D];positivity
  have hGap:1<D*(Q-P):=by
    rw[←div_lt_iff₀ (sub_pos.mpr hPQ)]
    simpa[D] using hm
  let k:ℤ:=⌊D*P-θ⌋+1
  let s:ℝ:=(θ+(k:ℝ))/D
  have hA:D*P-θ<(k:ℝ):=by dsimp[k];push_cast;exact Int.lt_floor_add_one _
  have hB:(k:ℝ)≤D*P-θ+1:=by
    dsimp[k];push_cast
    linarith[Int.floor_le (D*P-θ)]
  have hs:s∈Ioo P Q:=by
    constructor
    · change P<(θ+(k:ℝ))/D
      exact (lt_div_iff₀ hD).2 (by linarith)
    · change (θ+(k:ℝ))/D<Q
      exact (div_lt_iff₀ hD).2 (by nlinarith)
  refine ⟨m,s,hs,?_⟩
  rw[←hθ,←phaseAngle_pow]
  have he:(d:ℝ)^m*s=θ+(k:ℝ):=by
    change D*((θ+(k:ℝ))/D)=_
    field_simp [hD.ne']
  -- phaseAngle_pow is stated with a natural exponent; normalize its real cast.
  rw[show ((d^m:ℕ):ℝ)*s=θ+(k:ℝ) by push_cast;exact he,phaseAngle_add_int]

/-- No distinct model phase can occur at the two endpoints, when
every regular model root in every open subarc has a literal physical
antecedent in the declared actual family. The maps q and J are the
same actual chart transfers for all three rays. -/
theorem actual_primitive_gap_end_phases_equal {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d a)
    {J:ℂ→ℂ}(hJ:IsHomeomorph J)(hImg:J ''K=filledJuliaSet d c)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    {u v w:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(hw:‖w‖=1)
    (hU:Tendsto (fun t=>globalPhi d hd c (J (rayPt (fun q=>globalChi d hd q.1 q.2) a (phaseAngle A) t))) (𝓝[>]0) (𝓝 u))
    (hV:Tendsto (fun t=>globalPhi d hd c (J (rayPt (fun q=>globalChi d hd q.1 q.2) a (phaseAngle B) t))) (𝓝[>]0) (𝓝 v))
    {Ω:Set ℂ}(hGap:∀s∈Ioo A B,phaseAngle s∉Ω)
    (hRoots:∀m:ℕ,∀z:ℂ,z^(d^m)=w→∃r∈Ω,‖r‖=1∧
      Tendsto (fun t=>globalPhi d hd c (J (rayPt (fun q=>globalChi d hd q.1 q.2) a r t))) (𝓝[>]0) (𝓝 z)):
    u=v:=by
  by_contra hne
  obtain ⟨P,hP⟩:=exists_real_angle hu
  obtain ⟨Q,hQ,hQv⟩:=actual_angle_in_one_turn hv P
  have hPQ:P<Q:=lt_of_le_of_ne hQ.1 (fun h=>hne (by rw[←hP,←hQv,h]))
  obtain ⟨m,s,hs,hsp⟩:=actual_dense_phase_roots_in_interval hd hw hPQ
  obtain ⟨r,hr,hrN,hrL⟩:=hRoots m (phaseAngle s) hsp
  obtain ⟨T,hT,hTr⟩:=actual_angle_in_one_turn hrN A
  have hS1:s∈Ico P (P+1):=⟨hs.1.le,hs.2.trans hQ.2⟩
  have hNeU:phaseAngle s≠u:=by
    intro h
    have hEq:=actual_unique_angle_one_turn hS1 ⟨le_rfl,lt_add_one _⟩ (h.trans hP.symm)
    exact hs.1.ne hEq.symm
  have hNeV:phaseAngle s≠v:=by
    intro h
    have hEq:=actual_unique_angle_one_turn hS1 hQ (h.trans hQv.symm)
    exact hs.2.ne hEq
  have hTA:T≠A:=by
    intro e;rw[←hTr,e] at hrL
    exact hNeU (tendsto_nhds_unique hrL hU)
  have hTB:T≠B:=by
    intro e;rw[←hTr,e] at hrL
    exact hNeV (tendsto_nhds_unique hrL hV)
  have hAT:A<T:=lt_of_le_of_ne hT.1 (Ne.symm hTA)
  have hBT:B<T:=by
    by_contra! h
    exact hGap T ⟨hAT,lt_of_le_of_ne h hTB⟩ (hTr.symm ▸ hr)
  let a₀:Fin 3→ℝ:=![A,B,T]
  let q₀:Fin 3→ℂ:=![u,v,phaseAngle s]
  have haRange:∀i,a₀ i∈Ico A (A+1):=by
    intro i;fin_cases i <;> simp [a₀,hAB.le,hB1,hT]
  have haInj:Injective a₀:=by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [a₀]
  have hphInj:Injective (fun i=>phaseAngle (a₀ i)):=fun i j e=>
    haInj (actual_unique_angle_one_turn (haRange i) (haRange j) e)
  have hqInj:Injective q₀:=by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [q₀]
  have hqN:∀i,‖q₀ i‖=1:=by
    intro i;fin_cases i <;> simp [q₀,hu,hv,norm_phaseAngle]
  have hLim:∀i,Tendsto (fun t=>globalPhi d hd c (J (rayPt (fun q=>globalChi d hd q.1 q.2)
      a (phaseAngle (a₀ i)) t))) (𝓝[>]0) (𝓝 (q₀ i)):=by
    intro i
    fin_cases i
    · simpa [a₀,q₀] using hU
    · simpa [a₀,q₀] using hV
    · simpa [a₀,q₀,hTr] using hrL
  obtain ⟨b₀,hPhase,hOrd⟩:=actual_global_hybrid_circular_labels hd ha hc hK hJ hImg hα hInf
    a₀ q₀ hphInj hqInj hqN hLim
  have h01:=hOrd 0 1 (by simpa[a₀] using hAB) (by simpa[a₀] using hB1)
  have h02:=hOrd 0 2 (by simpa[a₀] using hAT) (by simpa[a₀] using hT.2)
  have h12:=hOrd 1 2 (by simpa[a₀] using hBT) (by simp[a₀];linarith[hT.2])
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 ((hPhase 0).trans (by simpa[q₀] using hP.symm))
  have hQB:Q+(k:ℝ)∈Ico (b₀ 0) (b₀ 0+1):=by rw[hk];constructor <;> linarith[hQ.1,hQ.2]
  have hSB:s+(k:ℝ)∈Ico (b₀ 0) (b₀ 0+1):=by rw[hk];constructor <;> linarith[hS1.1,hS1.2]
  have h1:phaseAngle (Q+(k:ℝ))=q₀ 1:=by
    change phaseAngle (Q+(k:ℝ))=v
    exact (phaseAngle_add_int Q k).trans hQv
  have h2:phaseAngle (s+(k:ℝ))=q₀ 2:=by
    change phaseAngle (s+(k:ℝ))=phaseAngle s
    exact phaseAngle_add_int s k
  have hB1':b₀ 1=Q+(k:ℝ):=actual_unique_angle_one_turn ⟨h01.1.le,h01.2⟩ hQB
    ((hPhase 1).trans h1.symm)
  have hB2':b₀ 2=s+(k:ℝ):=actual_unique_angle_one_turn ⟨h02.1.le,h02.2⟩ hSB
    ((hPhase 2).trans h2.symm)
  rw[hB1',hB2'] at h12
  linarith[hs.2,h12.1]

end GeneralMultibrot.ActualPrimitiveClosedAngleGapCollapse
