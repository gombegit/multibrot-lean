/- A verified parameter-ray record determines the exact physical
angular-side wake, rather than a symbolic Wk label or chosen lift. -/
module
public import GeneralMultibrot.UnboundedPhysicalExteriorUnique
public import GeneralMultibrot.ActualNamedSatelliteWakeSeparation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ParamRays (Full Par Wk rayG cut wake)
open ActualParamRayExterior ActualDynamicalBoettcher ParameterRaysCore
open ActualParameterSectorSeparation ActualParameterShiftedModel ActualParameterRaySectors
open ActualCharacteristicParameterWake ActualDynamicalRayOrder ActualCoLandingPeriod
open ActualParamRayProfileBridge UnramifiedRaySwitch
open ActualDynamicalSectorSeparation (extendLanding)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1800000

lemma phase_period_from_integer {θ:ℝ}{n:ℕ}
    (h:∃ m:ℤ,((Deg.d:ℝ)^n-1)*θ=m):
    (phaseAngle θ)^(Deg.d^n)=phaseAngle θ:=by
  obtain ⟨m,hm⟩:=h
  rw [←phaseAngle_pow,Nat.cast_pow]
  exact phaseAngle_eq_iff.2 ⟨m,by linarith only [hm,show (Deg.d:ℝ)^n*θ=((Deg.d:ℝ)^n-1)*θ+θ by ring]⟩

lemma actual_rayG_physical_cut {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (θ:ℝ)(r:ℂ):
    actualClosedParameterRay E θ r=(rayG Φ θ '' Ioi 0)∪{r}:=by
  ext z;constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with h|h
    · subst t;exact Or.inr (by simp [completedParameterRay,extendLanding])
    · refine Or.inl ⟨t,h,?_⟩
      rw [completedParameterRay,extendLanding,ite_eq_left h]
      exact actual_param_rayG_eq_strip P E hE h
  · rintro (⟨t,ht,rfl⟩|hz)
    · refine ⟨t,ht.le,?_⟩
      rw [completedParameterRay,extendLanding,ite_eq_left (show 0<t from ht)]
      exact (actual_param_rayG_eq_strip P E hE ht).symm
    · have he:z=r:=hz
      subst z;exact ⟨0,le_rfl,by simp [completedParameterRay,extendLanding]⟩

theorem actual_par_wake_physical {X:Full C Λ}{Φ:ℂ→ℂ}{α β:ℝ}{a:ℂ}
    (P:Par X Φ α β)(Wa:Wk X Φ α β a)
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c):
    PeriodicLanded E (X.Y.ψ 1) (phaseAngle α)∧
    PeriodicLanded E (X.Y.ψ 1) (phaseAngle β)∧
    Tendsto (fun t=>parameterStrip E (t,α)) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))∧
    Tendsto (fun t=>parameterStrip E (t,β)) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))∧
    a∈connectedComponentIn (actualClosedParameterRay E α (X.Y.ψ 1)∪actualClosedParameterRay E β (X.Y.ψ 1))ᶜ
      (parameterStrip E (1,(α+β)/2)):=by
  let r:=X.Y.ψ 1
  have hA:Tendsto (fun t=>parameterStrip E (t,α)) (𝓝[>] 0) (𝓝 r):=by
    apply P.land₀.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_param_rayG_eq_strip P.ext E hE ht
  have hB:Tendsto (fun t=>parameterStrip E (t,β)) (𝓝[>] 0) (𝓝 r):=by
    apply P.land₁.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_param_rayG_eq_strip P.ext E hE ht
  have hAL:=rayPt_lands_of_parameterStrip_lands Deg.hd E hA
  have hBL:=rayPt_lands_of_parameterStrip_lands Deg.hd E hB
  rw [strip_zero_phaseAngle] at hAL hBL
  refine ⟨⟨norm_phaseAngle α,⟨X.n,X.Y.n_pos,phase_period_from_integer P.per₀⟩,hAL⟩,
    ⟨norm_phaseAngle β,⟨X.n,X.Y.n_pos,phase_period_from_integer P.per₁⟩,hBL⟩,hA,hB,?_⟩
  let G:=actualClosedParameterRay E α r∪actualClosedParameterRay E β r
  let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(α+β)/2))
  let W:=connectedComponentIn Gᶜ (parameterStrip E (1,(β+α+1)/2))
  have hLine:=actual_parameter_closed_pair_line Deg.hd E hA hB
  have haM:a∈multibrotSet Deg.d:=Wa.sub Wa.mem
  have har:a≠r:=by
    change a≠X.Y.ψ 1
    intro he;exact Wa.root (he ▸ Wa.mem)
  have haG:a∈Gᶜ:=by
    intro he
    have h: a∈multibrotSet Deg.d∩G:=⟨haM,he⟩
    rw [hLine.2] at h
    exact har h
  have hCut:cut Φ α β r=G:=by
    unfold G
    rw [actual_rayG_physical_cut P.ext E hE,actual_rayG_physical_cut P.ext E hE]
    unfold cut
    ext z;simp only [mem_union];tauto
  obtain ⟨_,_,hDis,hAll,hLeft,hRight⟩:=parameter_ray_pair_two_components Deg.hd E P.lt P.width_lt hA hB
  have haUW:a∈U∪W:=by rw [hAll];exact haG
  rcases haUW with haU|haW
  · exact haU
  · let x:ℝ:=(β+α+1)/2
    have hx:x∈Ioo β (α+1):=⟨by dsimp [x];linarith [P.width_lt],by dsimp [x];linarith [P.width_lt]⟩
    have hz:parameterStrip E (1,x)∈W:=hRight ⟨(1,x),⟨one_pos,hx⟩,rfl⟩
    have he:connectedComponentIn Gᶜ a=W:=(connectedComponentIn_eq haW).symm
    have hW:rayG Φ x 1∈wake Φ α β r a:=by
      unfold wake
      rw [actual_param_rayG_eq_strip P.ext E hE one_pos,hCut,he]
      exact hz
    exact False.elim (Wa.out x hx 1 one_pos hW)

end GeneralMultibrot.ActualSibling21
