/- A simultaneous, positively cyclically ordered labeling of any
actual transferred ray family under a globally normalized hybrid chart.
The labels are real lifts of the true circular phase limits. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridRayOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSExteriorPathAngle GeneralMultibrot.ActualAKLSExteriorArcOrder
open GeneralMultibrot.ActualAKLSGlobalHybridRayOrder GeneralMultibrot.ArcOrder
namespace GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels
set_option maxHeartbeats 3200000

lemma phaseAngle_add (a b:ℝ):phaseAngle (a+b)=phaseAngle a*phaseAngle b:=by
  unfold phaseAngle
  rw [←exp_add]
  congr 1
  push_cast
  ring

/-- Real representatives of the true model phase labels preserve positive
cyclic order, even if the source rays land at distinct points. Distinct
source and target directions give strict inequalities. -/
theorem actual_global_hybrid_circular_labels {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d a)
    {J:ℂ→ℂ}(hJ:IsHomeomorph J)(hImg:J '' K=filledJuliaSet d c)
    {α:ℂ}(hα:α≠0)(hInf:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    {ι:Type*}(A:ι→ℝ)(q:ι→ℂ)
    (hA:Injective (fun i=>phaseAngle (A i)))(hq:Injective q)(hqNorm:∀i,‖q i‖=1)
    (hLim:∀i,Tendsto (fun t=>globalPhi d hd c
      (J (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (A i)) t))) (𝓝[>]0) (𝓝 (q i))):
    ∃B:ι→ℝ,(∀i,phaseAngle (B i)=q i)∧
      ∀i j,A i<A j→A j<A i+1→B i<B j∧B j<B i+1:=by
  have hαN:‖α/(‖α‖:ℂ)‖=1:=by
    rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 hα)]
  obtain ⟨θ,hθ⟩:=exists_real_angle hαN
  let W(i:ι):ℝ→ℂ:=hybridExteriorPath d hd a c J (phaseAngle (A i))
  have hW(i:ι):Continuous (W i)∧(∀s,1<‖W i s‖)∧
    Tendsto (fun s=>‖W i s‖) atTop atTop∧
    Tendsto (fun s=>W i s/(‖W i s‖:ℂ)) atTop (𝓝 (phaseAngle (A i+θ))):=by
    have h:=actual_global_hybrid_exterior_path hd ha hc hK hJ hImg hα hInf (norm_phaseAngle (A i))
    rw [←hθ,←phaseAngle_add,add_comm θ (A i)] at h
    exact h
  have hWB(i:ι):Tendsto (W i) atBot (𝓝 (q i)):=(hLim i).comp Real.tendsto_exp_atBot_nhdsGT
  choose L B hLc hLE hLP hLB hLT hIB hIT hB using fun i=>
    actual_exterior_path_log_with_outer_angle (hW i).1 (hW i).2.1
      (hqNorm i) (hWB i) (hW i).2.2.1 (hW i).2.2.2
  refine ⟨B,hB,?_⟩
  intro i j hij hji
  have hne:i≠j:=fun h=>hij.ne (congrArg A h)
  have hDis:Dis (L i) (L j):=by
    intro s t he
    have he':W i s=W j t:=by rw [←hLE i,←hLE j,he]
    exact actual_hybrid_exterior_paths_disjoint hd ha hc hK hJ hImg
      (norm_phaseAngle (A i)) (norm_phaseAngle (A j)) (fun he=>hne (hA he)) s t he'
  have hOrd:2*Real.pi*B i≤2*Real.pi*B j:=
    actual_exterior_log_arc_ends_order (hLc i) (hLc j) (hLP i) (hLP j) hDis
      (hLB i) (hLB j) (hLT i) (hLT j) (hIB i) (hIB j) (hIT i) (hIT j)
      (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)
  have hBOrd:B i≤B j:=le_of_mul_le_mul_left hOrd Real.two_pi_pos
  have hBne:B i≠B j:=fun he=>hne (hq (by rw [←hB i,←hB j,he]))
  let T:ℂ:=2*(Real.pi:ℂ)*I
  have hTR:T.re=0:=by simp [T,mul_re]
  have hTI:T.im=2*Real.pi:=by simp [T,mul_im,mul_re]
  have hTE:exp T=1:=exp_two_pi_mul_I
  let L':ℝ→ℂ:=fun s=>L i s+T
  have hL'c:Continuous L':=(hLc i).add continuous_const
  have hL'e(s:ℝ):exp (L' s)=W i s:=by
    change exp (L i s+T)=W i s
    rw [exp_add,hLE,hTE,mul_one]
  have hL'R(s:ℝ):(L' s).re=(L i s).re:=by simp [L',add_re,hTR]
  have hL'P(s:ℝ):0<(L' s).re:=by rw [hL'R];exact hLP i s
  have hL'B:Tendsto (fun s=>(L' s).re) atBot (𝓝 0):=(hLB i).congr (fun s=>(hL'R s).symm)
  have hL'T:Tendsto (fun s=>(L' s).re) atTop atTop:=(hLT i).congr (fun s=>(hL'R s).symm)
  have hL'I0:Tendsto (fun s=>(L' s).im) atBot (𝓝 (2*Real.pi*(B i+1))):=by
    simpa [L',add_im,hTI,mul_add] using (hIB i).add_const T.im
  have hL'I1:Tendsto (fun s=>(L' s).im) atTop (𝓝 (2*Real.pi*(A i+θ+1))):=by
    simpa [L',add_im,hTI,mul_add] using (hIT i).add_const T.im
  have hDis':Dis (L j) L':=by
    intro s t he
    have he':W i t=W j s:=by rw [←hL'e t,←hLE j s,he]
    exact actual_hybrid_exterior_paths_disjoint hd ha hc hK hJ hImg
      (norm_phaseAngle (A i)) (norm_phaseAngle (A j)) (fun he=>hne (hA he)) t s he'
  have hGap:2*Real.pi*B j≤2*Real.pi*(B i+1):=
    actual_exterior_log_arc_ends_order (hLc j) hL'c (hLP j) hL'P hDis'
      (hLB j) hL'B (hLT j) hL'T (hIB j) hL'I0 (hIT j) hL'I1
      (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)
  have hG:B j≤B i+1:=le_of_mul_le_mul_left hGap Real.two_pi_pos
  have hGne:B j≠B i+1:=fun he=>hne (hq (by
    rw [←hB i,←hB j,he]
    simpa only [Int.cast_one] using (phaseAngle_add_int (B i) 1).symm))
  exact ⟨lt_of_le_of_ne hBOrd hBne,lt_of_le_of_ne hG hGne⟩

end GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels
