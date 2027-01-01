/- A true single parameter ray at a hyperbolic boundary point
can be straightened at its endpoint by using an actual simple
chord in the genuine closed multiplier disk and a second
parameter ray landing at a DIFFERENT boundary point. This forms
a proper bi-infinite Jordan line; checked Schoenflies then
straightens the original one-sided ray. -/
module
public import GeneralMultibrot.ActualWakeConnectedApproach
public import GeneralMultibrot.ActualParameterSectorApproach
public import GeneralMultibrot.HyperbolicBoundaryJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualParameterSectorApproach GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.ActualNoDecorationSingleRayLine
set_option maxHeartbeats 3200000

/-- Exact simple chord joining two different parameters on the
same actual closed hyperbolic component. -/
theorem actual_hyperbolic_closure_simple_chord {d p:ℕ}(hd:2≤d)
    {a r h:ℂ}(ha:a∈attractingPeriodLocus d p)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hh:h∈closure (connectedComponentIn (hyperbolicLocus d) a))(hne:r≠h):
    ∃J:Path r h,Injective J∧range J⊆multibrotSet d:=by
  obtain ⟨M⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd ha
  obtain ⟨F,hF,_,hInj,hImg,_,_⟩:=M.continuous_injective_closedDisk_extension hd ha
  obtain ⟨ξ,hξ,hFξ⟩:=hImg.symm ▸ hr
  obtain ⟨η,hη,hFη⟩:=hImg.symm ▸ hh
  have hξη:ξ≠η:=fun he=>hne (hFξ.symm.trans (he.symm ▸ hFη))
  let g:unitInterval→ℂ:=fun t=>(1-(t:ℝ))•ξ+(t:ℝ)•η
  have hg:Continuous g:=by dsimp[g];fun_prop
  have hMap:MapsTo g univ (closedBall (0:ℂ) 1):=by
    intro t _
    exact (convex_closedBall (0:ℂ) 1) hξ hη (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  have hC:Continuous (F∘g):=continuousOn_univ.1 (hF.comp hg.continuousOn hMap)
  let J:Path r h:=
    { toFun:=F∘g
      continuous_toFun:=hC
      source':=by
        change F (g 0)=r
        simpa [g] using hFξ
      target':=by
        change F (g 1)=h
        simpa [g] using hFη }
  refine ⟨J,?_ ,?_⟩
  · intro s t he
    have h:g s=g t:=hInj (hMap (mem_univ _)) (hMap (mem_univ _)) he
    have h':((s:ℝ)-(t:ℝ)) • (η-ξ)=0:=by
      calc ((s:ℝ)-(t:ℝ)) • (η-ξ)=g s-g t:=by
            dsimp[g]
            try simp only[Complex.real_smul]
            push_cast
            ring
        _=0:=sub_eq_zero.2 h
    exact Subtype.ext (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right (sub_ne_zero.2 hξη.symm)))
  · rintro _ ⟨t,rfl⟩
    apply hyperbolicComponent_closure_subset_multibrot hd a
    rw[←hImg]
    exact ⟨g t,hMap (mem_univ _),rfl⟩

/-- A joined chord and its two distinct landed external parameter
rays form a genuine proper embedded line, whose nonnegative half
is literally the original ray at h. -/
theorem actual_two_distinct_rays_chord_proper_line {d:ℕ}(hd:2≤d)
    (E:ExteriorData d){r h:ℂ}{A B:ℝ}
    (hr:r∈multibrotSet d)(hh:h∈multibrotSet d)(hrh:r≠h)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 h))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (J:Path r h)(hJ:Injective J)(hJM:range J⊆multibrotSet d):
    ∃L:ℝ→ℂ,IsClosedEmbedding L∧
      (∀t≥0,L t=completedParameterRay E A h t):=by
  let F:=completedParameterRay E A h
  let G:=completedParameterRay E B r
  have hFc:Continuous F:=completedParameterRay_continuous E (parameterStrip_lands_phase hd E hA)
  have hGc:Continuous G:=completedParameterRay_continuous E (parameterStrip_lands_phase hd E hB)
  have hF0:F 0=h:=by simp[F,completedParameterRay,extendLanding]
  have hG0:G 0=r:=by simp[G,completedParameterRay,extendLanding]
  have hFp(t:ℝ)(ht:0≤t):scaledPotential d (F t)=t:=
    completedParameterRay_potential hd E (parameterStrip_lands_phase hd E hA) t ht
  have hGp(t:ℝ)(ht:0≤t):scaledPotential d (G t)=t:=
    completedParameterRay_potential hd E (parameterStrip_lands_phase hd E hB) t ht
  let L₀:ℝ→ℂ:=fun t=>if t≤ -1 then G (-t-1) else J.extend (t+1)
  have hL₀:Continuous L₀:=by
    apply continuous_if_le continuous_id continuous_const (hGc.comp (by fun_prop)).continuousOn
      (J.continuous_extend.comp (by fun_prop)).continuousOn
    intro t ht
    change t=(-1:ℝ) at ht
    subst t
    norm_num [Function.comp_def,hG0,J.extend_zero]
  let L:ℝ→ℂ:=fun t=>if t≤0 then L₀ t else F t
  have hL:Continuous L:=by
    apply continuous_if_le continuous_id continuous_const hL₀.continuousOn hFc.continuousOn
    intro t ht
    change t=(0:ℝ) at ht
    subst t
    simp[L₀,hF0,J.extend_one]
  have hPos(t:ℝ)(ht:0≤t):L t=F t:=by
    rcases ht.eq_or_lt with h|h
    · subst t;simp[L,L₀,hF0,J.extend_one]
    · simp[L,not_le.mpr h]
  have hNeg(t:ℝ)(ht:t≤ -1):L t=G (-t-1):=by simp[L,L₀,show t≤0 by linarith,ht]
  let middleParam (t:ℝ)(ht:t∈Icc (-1) 0):unitInterval:=
    ⟨t+1,⟨by linarith[ht.1],by linarith[ht.2]⟩⟩
  have hMid(t:ℝ)(ht:t∈Icc (-1) 0):L t=J (middleParam t ht):=by
    by_cases he:t= -1
    · subst t;simp[L,L₀,hG0,J.source,middleParam]
    · have hle:¬t≤ -1:=fun h=>he (le_antisymm h ht.1)
      rw[show L t=J.extend (t+1) by simp[L,L₀,ht.2,hle]]
      exact J.extend_extends' (middleParam t ht)
  have hPotM(t:ℝ)(ht:t∈Icc (-1) 0):scaledPotential d (L t)=0:=by
    rw[hMid t ht]
    exact scaledPotential_zero_of_mem hd (hJM (mem_range_self _))
  have hneq:phaseAngle A≠phaseAngle B:=fun he=>hrh ((tendsto_nhds_unique (he ▸ hA) hB).symm)
  have hTailDis(s t:ℝ)(hs:0<s)(ht:t< -1):L s≠L t:=by
    rw[hPos s hs.le,hNeg t ht.le]
    rw[show F s=parameterStrip E (s,A) by simp[F,completedParameterRay,extendLanding,hs],
       show G (-t-1)=parameterStrip E (-t-1,B) by simp[G,completedParameterRay,extendLanding,show 0< -t-1 by linarith]]
    intro he
    obtain ⟨_,j,hj⟩:=(parameterStrip_fibers E (q:=(s,A)) (q':=(-t-1,B)) hs (by linarith)).1 he
    change B=A+(j:ℝ) at hj
    exact hneq (phaseAngle_eq_iff.2 ⟨-j,by push_cast;linarith⟩)
  have hInj:Injective L:=by
    intro s t he
    have hpEq:scaledPotential d (L s)=scaledPotential d (L t):=congrArg (scaledPotential d) he
    rcases lt_or_ge s (-1) with hs|hs
    · rcases lt_or_ge t (-1) with ht|ht
      · rw[hNeg s hs.le,hNeg t ht.le,hGp _ (by linarith),hGp _ (by linarith)] at hpEq
        linarith
      · rcases lt_or_ge 0 t with ht'|ht'
        · exact False.elim (hTailDis t s ht' hs he.symm)
        · rw[hNeg s hs.le,hGp _ (by linarith),hPotM t ⟨ht,ht'⟩] at hpEq
          linarith
    · rcases lt_or_ge 0 s with hs'|hs'
      · rcases lt_or_ge t (-1) with ht|ht
        · exact False.elim (hTailDis s t hs' ht he)
        · rcases lt_or_ge 0 t with ht'|ht'
          · rw[hPos s hs'.le,hPos t ht'.le,hFp _ hs'.le,hFp _ ht'.le] at hpEq
            exact hpEq
          · rw[hPos s hs'.le,hFp _ hs'.le,hPotM t ⟨ht,ht'⟩] at hpEq
            linarith
      · rcases lt_or_ge t (-1) with ht|ht
        · rw[hPotM s ⟨hs,hs'⟩,hNeg t ht.le,hGp _ (by linarith)] at hpEq
          linarith
        · rcases lt_or_ge 0 t with ht'|ht'
          · rw[hPotM s ⟨hs,hs'⟩,hPos t ht'.le,hFp _ ht'.le] at hpEq
            linarith
          · rw[hMid s ⟨hs,hs'⟩,hMid t ⟨ht,ht'⟩] at he
            have hh:=congrArg Subtype.val (hJ he)
            linarith
  have hProper:IsProperMap L:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hL,fun K hK=>?_⟩
    obtain ⟨B,hB⟩:=hK.bddAbove_image (continuous_scaledPotential hd).continuousOn
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hL) ?_
    refine isBounded_iff_forall_norm_le.2 ⟨max (B+1) 1,fun t ht=>?_⟩
    have hBt:scaledPotential d (L t)≤B:=hB ⟨L t,ht,rfl⟩
    rw[Real.norm_eq_abs,abs_le]
    rcases lt_or_ge t (-1) with hn|hn
    · rw[hNeg t hn.le,hGp _ (by linarith)] at hBt
      have hm:B+1≤max (B+1) 1:=le_max_left _ _
      constructor <;> linarith
    · rcases lt_or_ge 0 t with hp|hp
      · rw[hPos t hp.le,hFp _ hp.le] at hBt
        have hm:B+1≤max (B+1) 1:=le_max_left _ _
        have hm':1≤max (B+1) 1:=le_max_right _ _
        constructor <;> linarith
      · have hm:1≤max (B+1) 1:=le_max_right _ _
        constructor <;> linarith
  exact ⟨L,IsClosedEmbedding.of_continuous_injective_isClosedMap hL hInj hProper.isClosedMap,hPos⟩

end GeneralMultibrot.ActualNoDecorationSingleRayLine
