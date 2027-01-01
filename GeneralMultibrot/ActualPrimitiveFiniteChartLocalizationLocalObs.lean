/- Analytic endpoint of finite actual same-class chart recovery:
the SAME finite candidate census, common numerator and common
observation weight force proximity to one of the actual candidate
centers. No simple parameter root condition is imposed.
The genuinely dynamical inputs are exposed as finite chart
admissibility, isolated finite-multiplicity class equations and
the actual strict overlap transfer, not as a diameter conclusion. -/
module
public import GeneralMultibrot.ActualPrimitiveWeightedAtlasEmptyCharts
public import GeneralMultibrot.ActualPrimitiveFiniteBlaschkeNumerator
public import GeneralMultibrot.ActualPrimitiveCommonObservationWeights
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
open GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum
open GeneralMultibrot.ActualPrimitiveCommonObservationWeights
open GeneralMultibrot.ActualPrimitiveAnalyticQuotientGluing
open GeneralMultibrot.ActualPrimitiveFiniteBlaschkeNumerator
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualPrimitiveWeightedAtlasEmptyCharts
namespace GeneralMultibrot.ActualPrimitiveFiniteChartLocalizationLocalObs
set_option maxHeartbeats 4500000

/-- Once the finite covered atlas and actual class equation comparison
have been supplied, the constant in the conclusion depends only on
the uniform candidate census, chart transfer and observation bounds.
It does not depend on any absolute renormalization period. -/
theorem actual_finite_chart_localization_local_obs
    {I J:Type*}[Fintype I][DecidableEq I][Fintype J]
    {U:Set ℂ}(hU:IsOpen U){g:ℂ→ℂ}(hg:DifferentiableOn ℂ g U)
    (hgi:InjOn g U)(hDisk:MapsTo g U (ball 0 1))
    (C:Finset ℂ)(hC:∀x∈C,x∈U){m:ℕ}(hCount:C.card≤m)
    (O V:I→Set ℂ)(Ψ:I→ℂ→ℂ)
    (hO:∀i,IsOpen (O i))(hCompact:∀i,IsCompact (closure (O i)))
    (hV:∀i,IsOpen (V i))
    (hOV:∀i,closure (O i)⊆V i)(hVU:∀i,V i⊆U)
    (hΨ:∀i,AnalyticOnNhd ℂ (Ψ i) (V i))
    (hIso:∀i x,x∈V i→¬∀ᶠ z in 𝓝 x,Ψ i z=0)
    (hZero:∀i x,x∈V i→Ψ i x=0→x∈C∧∃k:ℕ,analyticOrderAt (Ψ i) x=k∧k≤m)
    (group:J→I)(obs:J→ℂ→ℂ)(target:J→ℂ)
    (hObs:∀i j,AnalyticOnNhd ℂ (obs j) (V i))
    {b M Wlo Whi:ℝ}(hb:0<b)(hM:0<M)(hExp:M<Real.exp (2*b))
    (hWlo:∀i x,x∈closure (O i)→Wlo≤weight group obs target b i x)
    (hWhi:∀i x,x∈closure (O i)→weight group obs target b i x≤Whi)
    (hTransfer:∀i x,x∈frontier (O i)→‖Ψ i x‖<1/M→
      ∃j,x∈O j∧3≤error group obs target i x∧error group obs target j x≤1∧
        ∀ᶠ z in 𝓝 x,‖Ψ j z‖≤M*‖Ψ i z‖)
    {t:ℝ}(ht:0<t)(ht1:t≤1):
    ∀i x,x∈closure (O i)→
       ‖Ψ i x‖<t^(m*m)/(M*Real.exp Whi/Real.exp Wlo)→
       ∃c∈C,‖φ (g c) (g x)‖<t:=by
  classical
  let π:=finiteBlaschke g C m
  obtain ⟨hπ,hπB,hπOrd⟩:=actual_finite_blaschke_properties hU hg hgi hDisk C hC m
  have hQuot:∀i,∃Q:ℂ→ℂ,AnalyticOnNhd ℂ Q (V i)∧(∀x∈V i,Q x*Ψ i x=π x)∧
      ∀x∈V i,Ψ i x≠0→Q x=π x/Ψ i x:=by
    intro i
    apply actual_glued_quotient_from_finite_orders (hV i) (hΨ i) (hπ.mono (hVU i)) (hIso i)
    intro x hx
    have hOrd:=hπOrd x (hVU i hx)
    by_cases h0:Ψ i x=0
    · obtain ⟨hxC,k,hk,hkm⟩:=hZero i x hx h0
      exact ⟨k,m,hk,by simpa[hxC] using hOrd,hkm⟩
    · by_cases hxC:x∈C
      · exact ⟨0,m,(hΨ i x hx).analyticOrderAt_eq_zero.2 h0,by simpa[hxC] using hOrd,Nat.zero_le _⟩
      · exact ⟨0,0,(hΨ i x hx).analyticOrderAt_eq_zero.2 h0,by simpa[hxC] using hOrd,le_rfl⟩
  choose Q hQ hMul hQuotEq using hQuot
  let w(i:I)(x:ℂ):ℝ:=weight group obs target b i x
  let B:=M*Real.exp Whi
  have hB:0<B:=mul_pos hM (Real.exp_pos _)
  have hCont:∀i,ContinuousOn (fun z=>‖Q i z‖*Real.exp (w i z)) (closure (O i)):=by
    intro i
    have hφCont:ContinuousOn (Q i) (closure (O i)):=(hQ i).continuousOn.mono (hOV i)
    have hObsCont:∀j,ContinuousOn (obs j) (closure (O i)):=fun j=>
      (hObs i j).continuousOn.mono (hOV i)
    have hSum:ContinuousOn (fun z=>∑j,‖obs j z‖^2) (closure (O i)):=
      continuousOn_finsetSum _ fun j _=>(hObsCont j).norm.pow _
    have hErr:ContinuousOn (error group obs target i) (closure (O i)):=by
      apply continuousOn_finsetSum
      intro j _
      by_cases hji:group j=i
      · simp only[hji,if_pos]
        exact ((hObsCont j).sub continuousOn_const).norm.pow _
      · simp only[hji,if_neg]
        exact continuousOn_const
    have hWt:ContinuousOn (w i) (closure (O i)):=
      ((hSum.sub hErr).add (continuousOn_id.norm.pow 2)).const_mul b
    exact hφCont.norm.mul hWt.rexp
  have hSmall:∀i x,x∈closure (O i)→‖Q i x‖≤M→‖Q i x‖*Real.exp (w i x)≤B:=by
    intro i x hx he
    exact mul_le_mul he (Real.exp_le_exp.mpr (hWhi i x hx)) (Real.exp_pos _).le hM.le
  have hNo:∀i x,x∈O i→Q i x≠0→¬IsLocalMax (fun z=>‖Q i z‖*Real.exp (w i z)) x:=by
    intro i x hx hne
    have hxV:=hOV i (subset_closure hx)
    have hxU:=hVU i hxV
    exact actual_explicit_chart_weight_no_local_max group obs target hb i
      ((hV i).eventually_mem hxV |>.mono fun z hz=>(hQ i z hz).differentiableAt)
      (fun j=>((hV i).eventually_mem hxV).mono fun z hz=>(hObs i j z hz).differentiableAt) hne
  have hTrans:∀i x,x∈frontier (O i)→M<‖Q i x‖→
      ∃j,x∈O j∧‖Q i x‖≤M*‖Q j x‖∧M*Real.exp (w i x)<Real.exp (w j x):=by
    intro i x hx hQlarge
    have hxV:=hOV i (frontier_subset_closure hx)
    have hxU:=hVU i hxV
    have hNorm:‖Q i x‖*‖Ψ i x‖=‖π x‖:=by rw[←norm_mul,hMul i x hxV]
    have hPsiSmall:‖Ψ i x‖<1/M:=by
      apply (lt_div_iff₀ hM).2
      by_cases h0:Ψ i x=0
      · simp[h0]
      · have hp:0<‖Ψ i x‖:=norm_pos_iff.2 h0
        calc
          ‖Ψ i x‖*M=M*‖Ψ i x‖:=mul_comm _ _
          _<‖Q i x‖*‖Ψ i x‖:=mul_lt_mul_of_pos_right hQlarge hp
          _=‖π x‖:=hNorm
          _≤1:=hπB x hxU
    obtain ⟨j,hj,hEi,hEj,hComp⟩:=hTransfer i x hx hPsiSmall
    have hxVj:=hOV j (subset_closure hj)
    have h₁:∀ᶠ z in 𝓝 x,Q i z*Ψ i z=π z:=((hV i).eventually_mem hxV).mono (fun z hz=>hMul i z hz)
    have h₂:∀ᶠ z in 𝓝 x,Q j z*Ψ j z=π z:=((hV j).eventually_mem hxVj).mono (fun z hz=>hMul j z hz)
    have hCompQ:=actual_compare_glued_quotients (hΨ i x hxV) (hIso i x hxV)
      (hQ i x hxV).continuousAt (hQ j x hxVj).continuousAt h₁ h₂ hComp
    exact ⟨j,hj,hCompQ,actual_explicit_weight_gain group obs target hb hM hExp hEi hEj⟩
  have hQBound:=actual_finite_weighted_atlas_bound_allow_empty O Q w hO hCompact hCont hB hM hSmall hNo hTrans hWlo
  intro i x hx hSmallPsi
  have hxV:=hOV i hx
  have hNorm:‖π x‖=‖Q i x‖*‖Ψ i x‖:=by rw[←hMul i x hxV,norm_mul]
  have hBd:B/Real.exp Wlo>0:=div_pos hB (Real.exp_pos _)
  have hN:‖π x‖<t^(m*m):=by
    rw[hNorm]
    calc
      ‖Q i x‖*‖Ψ i x‖≤(B/Real.exp Wlo)*‖Ψ i x‖:=
        mul_le_mul_of_nonneg_right (hQBound i x hx) (norm_nonneg _)
      _< (B/Real.exp Wlo)*(t^(m*m)/(B/Real.exp Wlo)):=
        mul_lt_mul_of_pos_left hSmallPsi hBd
      _=t^(m*m):=by field_simp[hBd.ne']
  exact actual_finite_blaschke_localizes hCount ht ht1 hN
end GeneralMultibrot.ActualPrimitiveFiniteChartLocalizationLocalObs
