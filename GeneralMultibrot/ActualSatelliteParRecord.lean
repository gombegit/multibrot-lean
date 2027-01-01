/- Private GeneralMultibrot research development.
True Par interface at any genuine satellite attachment: exact two
periodic parameter rays; strictly preperiodic rays excluded via the
actual parabolic phase theorem, not an assumed root portrait. -/
module
public import GeneralMultibrot.ActualParamRayProfileBridge
public import GeneralMultibrot.ActualSatelliteExactTwo
public import GeneralMultibrot.StrictPreperiodicParabolicExclusion
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualCharacteristicParameterWake

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.ActualParamRayProfileBridge GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.StrictPreperiodicParabolicExclusion GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualSatelliteParRecord
set_option maxHeartbeats 1000000
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

private theorem real_ray_lands_of_phase_lands {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {θ:ℝ} {c:ℂ} (h:Tendsto (ParameterRaysCore.rayPt E (phaseAngle θ)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (ParamRays.rayG Φ θ) (𝓝[>] 0) (𝓝 c) := by
  have hd0 : (0:ℝ)<Deg.d := by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  have hScale : Tendsto (fun G:ℝ=>G/(Deg.d:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · simpa using ((continuous_id.div_const (Deg.d:ℝ)).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with G hG
      exact div_pos hG hd0
  apply (h.comp hScale).congr'
  filter_upwards [self_mem_nhdsWithin] with G hG
  change ParameterRaysCore.rayPt E (phaseAngle θ) (G/(Deg.d:ℝ))=ParamRays.rayG Φ θ G
  rw [actual_param_rayG_eq_strip P E hE hG,parameterStrip_as_ray Deg.hd E]
  rw [strip_zero_phaseAngle]

private theorem actual_landed_eventual_phase_periodic {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {θ:ℝ} {c b:ℂ} {N:ℕ} (hc:c∈multibrotSet Deg.d) (hN:0<N)
    (hfix:orbitPoint Deg.d c b N=b) (hμ:cycleMultiplier Deg.d c b N=1)
    (hL:Tendsto (ParamRays.rayG Φ θ) (𝓝[>] 0) (𝓝 c))
    (hPer:∃ l n:ℕ,0<n ∧ ∃ m:ℤ,(Deg.d:ℝ)^(l+n)*θ=(Deg.d:ℝ)^l*θ+m) :
    PeriodicLanded E c (phaseAngle θ) := by
  have hStrip : Tendsto (fun G=>parameterStrip E (G,θ)) (𝓝[>] 0) (𝓝 c) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with G hG
    exact actual_param_rayG_eq_strip P E hE hG
  have hRay := rayPt_lands_of_parameterStrip_lands Deg.hd E hStrip
  rw [strip_zero_phaseAngle] at hRay
  let u := phaseAngle θ
  have hu : ‖u‖=1 := norm_phaseAngle θ
  have hcl : c∈closure (phaseParameters Deg.d (fun p=>globalPhi Deg.d Deg.hd p.1 p.2) u) := by
    rw [phaseParameters_eq_ray Deg.hd E hE hu]
    exact mem_closure_of_tendsto hRay (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_image_of_mem _ ht)
  obtain ⟨l,n,hn,m,hm⟩ := hPer
  have hex : ∃ j:ℕ,0<j ∧ u^(Deg.d^(l+j))=u^(Deg.d^l) := by
    refine ⟨n,hn,?_⟩
    dsimp [u]
    rw [←phaseAngle_pow,←phaseAngle_pow]
    push_cast
    rw [hm,phaseAngle_add_int]
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjmin : ∀ k:ℕ,0<k→k<j→u^(Deg.d^(l+k))≠u^(Deg.d^l) := by
    intro k hk hkj he
    exact (not_le_of_gt hkj) (Nat.find_min' hex ⟨hk,he⟩)
  have hp := actual_parabolic_cluster_phase_is_periodic Deg.hd (globalChart Deg.d Deg.hd)
    hc hu hcl hN hfix hμ hj.1 hj.2 hjmin
  exact ⟨hu,⟨j,hj.1,hp⟩,hRay⟩

private theorem phase_period_real_integer {θ:ℝ} {n:ℕ}
    (h:(phaseAngle θ)^(Deg.d^n)=phaseAngle θ) :
    ∃ m:ℤ,((Deg.d:ℝ)^n-1)*θ=m := by
  have he : phaseAngle ((Deg.d:ℝ)^n*θ)=phaseAngle θ := by
    rw [←Nat.cast_pow,phaseAngle_pow];exact h
  obtain ⟨m,hm⟩ := phaseAngle_eq_iff.mp he
  exact ⟨m,by linear_combination hm⟩

/-- Any named exact satellite root has the actual characteristic
parameter pair interface, including eventual-periodic exhaustiveness. -/
theorem actual_par_record {C Λ:ℝ} (X:Full C Λ) {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {p q:ℕ} (hq:2≤q) (hn:X.n=p*q) {b:ℂ}
    (hb:ExactPeriodicPoint Deg.d (X.Y.ψ 1) b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) b p) q)
    (hInj:InjOn X.Y.ψ (ball 1 (Real.exp Λ))) :
    ∃ A B:ℝ,Par X Φ A B := by
  let c := X.Y.ψ 1
  obtain ⟨u,v,huv,hu,hv,hup,hvp,_,_,hLu,hLv,hOnly⟩ :=
    ActualSatelliteExactTwo.actual_satellite_exactly_two_parameter_rays Deg.hd hq E hE hb hPrim
  have hc : c∈multibrotSet Deg.d := ParameterRaysCore.ray_landing_mem Deg.hd E hu hLu
  have hN : 0<p*q := Nat.mul_pos hb.1 (by omega)
  have hbN : PeriodicPointOfPeriod Deg.d c b (p*q) := ⟨hN,
    (show IsPeriodicPt (criticalIter Deg.d c) p b from hb.periodic.2).mul_const q⟩
  have hμ : cycleMultiplier Deg.d c b (p*q)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨a,ha⟩ := exists_real_angle hu
  obtain ⟨b',hb'⟩ := exists_real_angle hv
  let α := Int.fract a
  let β := Int.fract b'
  have hα : phaseAngle α=u := by
    have he := phaseAngle_add_int α ⌊a⌋
    rw [show α+(⌊a⌋:ℝ)=a from Int.fract_add_floor a,ha] at he
    exact he.symm
  have hβ : phaseAngle β=v := by
    have he := phaseAngle_add_int β ⌊b'⌋
    rw [show β+(⌊b'⌋:ℝ)=b' from Int.fract_add_floor b',hb'] at he
    exact he.symm
  have hne : α≠β := fun h=>huv (hα.symm.trans ((congrArg phaseAngle h).trans hβ)) 
  have build : ∀ A B:ℝ,0≤A→A<B→B<1→
      (phaseAngle A)^(Deg.d^(p*q))=phaseAngle A→
      (phaseAngle B)^(Deg.d^(p*q))=phaseAngle B→
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 c)→
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 c)→
      (∀ w,PeriodicLanded E c w→w=phaseAngle A∨w=phaseAngle B)→Par X Φ A B := by
    intro A B hA hAB hB hAP hBP hLA hLB hOnly'
    refine ⟨P,hInj,hAB,(by linarith : B<A+1),?_,?_,real_ray_lands_of_phase_lands P E hE hLA,
      real_ray_lands_of_phase_lands P E hE hLB,?_⟩
    · rw [hn];exact phase_period_real_integer hAP
    · rw [hn];exact phase_period_real_integer hBP
    · intro θ hPer hL
      have hP := actual_landed_eventual_phase_periodic P E hE hc hN hbN.2 hμ hL hPer
      rcases hOnly' _ hP with h|h
      · obtain ⟨m,hm⟩ := phaseAngle_eq_iff.mp h
        exact ⟨m,Or.inl hm⟩
      · obtain ⟨m,hm⟩ := phaseAngle_eq_iff.mp h
        exact ⟨m,Or.inr hm⟩
  rcases lt_or_gt_of_ne hne with hab|hba
  · refine ⟨α,β,build α β (Int.fract_nonneg a) hab (Int.fract_lt_one b') ?_ ?_ ?_ ?_ ?_⟩
    · simpa only [hα] using hup
    · simpa only [hβ] using hvp
    · simpa only [hα] using hLu
    · simpa only [hβ] using hLv
    · intro w hw;simpa only [hα,hβ] using (hOnly w).mp hw
  · refine ⟨β,α,build β α (Int.fract_nonneg b') hba (Int.fract_lt_one a) ?_ ?_ ?_ ?_ ?_⟩
    · simpa only [hβ] using hvp
    · simpa only [hα] using hup
    · simpa only [hβ] using hLv
    · simpa only [hα] using hLu
    · intro w hw;simpa only [hα,hβ,or_comm] using (hOnly w).mp hw


/-- A supplied actual characteristic pair in its correct lifted
angular order gives Par, including the strictly preperiodic exclusion. -/
theorem actual_par_for_lift_pair {C Λ:ℝ} (X:Full C Λ) {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {p q:ℕ} (hq:2≤q) (hn:X.n=p*q) {b:ℂ}
    (hb:ExactPeriodicPoint Deg.d (X.Y.ψ 1) b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) b p) q)
    (hInj:InjOn X.Y.ψ (ball 1 (Real.exp Λ)))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(Deg.d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(Deg.d^(p*q))=phaseAngle B)
    (hLA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 (X.Y.ψ 1)))
    (hLB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))) :
    Par X Φ A B := by
  let c := X.Y.ψ 1
  have hc : c∈multibrotSet Deg.d := ParameterRaysCore.ray_landing_mem Deg.hd E (norm_phaseAngle A) hLA
  have hN : 0<p*q := Nat.mul_pos hb.1 (by omega)
  have hbN : PeriodicPointOfPeriod Deg.d c b (p*q) := ⟨hN,
    (show IsPeriodicPt (criticalIter Deg.d c) p b from hb.periodic.2).mul_const q⟩
  have hμ : cycleMultiplier Deg.d c b (p*q)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨u,v,huv,_,_,_,_,_,_,_,_,hOnly⟩ :=
    ActualSatelliteExactTwo.actual_satellite_exactly_two_parameter_rays Deg.hd hq E hE hb hPrim
  have hA : PeriodicLanded E c (phaseAngle A) := ⟨norm_phaseAngle A,⟨p*q,hN,hAP⟩,hLA⟩
  have hB : PeriodicLanded E c (phaseAngle B) := ⟨norm_phaseAngle B,⟨p*q,hN,hBP⟩,hLB⟩
  have hne : phaseAngle A≠phaseAngle B := by
    intro he
    obtain ⟨m,hm⟩ := phaseAngle_eq_iff.mp he
    have hm0 : (m:ℝ)<0 := by linarith
    have hm1 : (-1:ℝ)<m := by linarith
    have hm0' : m<0 := by exact_mod_cast hm0
    have hm1' : -1<m := by exact_mod_cast hm1
    omega
  have hOnly' : ∀ w,PeriodicLanded E c w→w=phaseAngle A∨w=phaseAngle B := by
    intro w hw
    obtain hA'|hA' := (hOnly _).mp hA <;> obtain hB'|hB' := (hOnly _).mp hB
    · exact (hne (hA'.trans hB'.symm)).elim
    · simpa only [←hA',←hB'] using (hOnly w).mp hw
    · simpa only [←hA',←hB',or_comm] using (hOnly w).mp hw
    · exact (hne (hA'.trans hB'.symm)).elim
  refine ⟨P,hInj,hAB,hB1,?_,?_,real_ray_lands_of_phase_lands P E hE hLA,
    real_ray_lands_of_phase_lands P E hE hLB,?_⟩
  · rw [hn];exact phase_period_real_integer hAP
  · rw [hn];exact phase_period_real_integer hBP
  · intro θ hPer hL
    have hp := actual_landed_eventual_phase_periodic P E hE hc hN hbN.2 hμ hL hPer
    rcases hOnly' _ hp with h|h
    · obtain ⟨m,hm⟩ := phaseAngle_eq_iff.mp h
      exact ⟨m,Or.inl hm⟩
    · obtain ⟨m,hm⟩ := phaseAngle_eq_iff.mp h
      exact ⟨m,Or.inr hm⟩

end GeneralMultibrot.ActualSatelliteParRecord
