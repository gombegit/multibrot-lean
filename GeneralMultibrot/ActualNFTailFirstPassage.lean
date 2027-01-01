/- Genuine first-depth propagation on arbitrary fixed-base satellite tails.
The first parent is the actual fixed initial center and every later
parent has a genuine NF Frame. -/
module
public import GeneralMultibrot.ActualNFFirstPassage
public import GeneralMultibrot.ActualFixedBaseParentShort
public import GeneralMultibrot.ActualTailNFProfileExistence
public import GeneralMultibrot.UnboundedActualTailShortenSetup
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualTailDelay GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedNonfixedPairs
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualPairPartialReturn
open GeneralMultibrot.UnboundedActualPartialArmShift
open GeneralMultibrot.SatellitePairToZero GeneralMultibrot.SatelliteReversePhysicalLength
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 3000000
variable [Deg:CuspDegree]

/-- Only the nonbase descendants carry a propagated NF bound. The base
center itself uses one true compact-family physical reference estimate. -/
def ActualFirstNFTailPassage (C D C₁₅:ℝ)(Q:ℕ)(L:ℝ)(p₀:ℕ)(c₀:ℂ):Prop:=
  ∀ {p k:ℕ}{a b:ℂ},Tail Deg.d Q p₀ c₀ p a→Link Deg.d p k a b→k≤Q→
    (p₀<p→∀ x:ℝ,L^2≤x→ActualNFBound C Q p a x (D*L))→
    ∀ x x':ℝ,L^2≤x→1+L^2/k≤x'→x'≤x→
    ActualNFBound C Q (p*k) b x' (Real.exp (C₁₅*(D+2)*(L+Real.log (2+x))))

theorem actual_first_nonfixed_tail_passage {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C C₁₅:ℝ,1≤C∧2≤C₁₅∧
      (∀ {Q p:ℕ}{c:ℂ},p₀<p→Tail Deg.d Q p₀ c₀ p c→Nonempty (ActualNFProfile C Q p c))∧
      ∀ D:ℝ,1≤D→∀ Q:ℕ,2≤Q→
      let L:=Real.log (10*(Q:ℝ))
      1≤L→ActualFirstNFTailPassage C D C₁₅ Q L p₀ c₀:=by
  obtain ⟨C,hC,hProfiles⟩:=actual_NF_profile_of_tail Deg.hd hc₀ E hE
  obtain ⟨K₁,hK₁,e,hPass⟩:=actual_NF_phase_zero_passage Deg.hd
  obtain ⟨Kbase,hKbase,hFixed⟩:=actual_fixed_base_parent_short Deg.hd hc₀
  let A:=max 12 (max Kbase (A0+8))
  have hA:12≤A:=le_max_left _ _
  obtain ⟨C₁₅,hC₁₅,hCost⟩:=actual_NF_first_passage_cost hA hK₁ (F:=1) (by norm_num) e
  refine ⟨C,C₁₅,hC,hC₁₅,hProfiles,?_⟩
  intro D hD Q hQ L hL p k a b hTail hLink hkQ hParent x x' hx hThresh hxx P i α θ V hα hPair hNF hEnd
  let n:=P.F.n
  let m:ℕ:=if idx n i=0 then 0 else n-idx n i
  let s:= (n:ℝ)*x'
  let s':ℝ:=s-m
  let θ':ℝ:=(Deg.d:ℝ)^m*θ
  have hp:=hLink.ha.periodic.1
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  have hkR:2≤(k:ℝ):=by exact_mod_cast hLink.hk
  have hnEq:n=p*k:=P.n_eq
  have hm:m≤n:=by dsimp [m];split_ifs <;> omega
  have hStartDepth:(p:ℝ)*L^2≤s':=by
    have hThr: L^2≤(x'-1)*(k:ℝ):=by
      apply (div_le_iff₀ (by linarith:0<(k:ℝ))).1 (by linarith [hThresh])
    have hM:(m:ℝ)≤n:=by exact_mod_cast hm
    dsimp [s',s]
    rw [hnEq]
    push_cast
    have hMM:(m:ℝ)≤(p:ℝ)*(k:ℝ):=by rw [←Nat.cast_mul,←hnEq];exact hM
    nlinarith [mul_le_mul_of_nonneg_left hThr hpR.le]
  have hs':0≤s':=le_trans (by positivity) hStartDepth
  have hx0:0≤x:=(sq_nonneg _).trans hx
  have hRatio:s'/p≤(k:ℝ)*x:=by
    apply (div_le_iff₀ hpR).2
    dsimp [s',s]
    rw [hnEq]
    push_cast
    have hm0:0≤(m:ℝ):=by positivity
    nlinarith [mul_le_mul_of_nonneg_left hxx (show 0≤(p:ℝ)*(k:ℝ) by positivity)]
  obtain ⟨V',hP',hV',hTransfer⟩:=actual_profile_to_zero_data P i hPair hEnd
  have hP0:0≤s'/p:=div_nonneg hs' hpR.le
  have hLx:L^2≤s'/p:=(le_div_iff₀ hpR).2 (by linarith [mul_comm (L^2) (p:ℝ)])
  have hShort:ParentPhysicalShort Deg.d Deg.hd p a θ' s' (A*Real.exp (2*(D*L+1))):=by
    by_cases hp2:p₀<p
    · obtain ⟨P₀⟩:=hProfiles hp2 hTail
      obtain ⟨α₀,hα₀,hp₀,hN₀⟩:=actual_link_parent_NF_of_eq hLink P₀.n_eq P.n_eq E hE P₀.G P.G hP' hNF
      have hDiv:s'/(P₀.F.n:ℝ)=s'/p:=by rw [P₀.n_eq]
      have hBd:ActualNFBound C Q p a (s'/P₀.F.n) (D*L):=by rw [hDiv];exact hParent hp2 _ hLx
      have hOld:=actual_parent_physical_short_from_bound P₀ hs' (by positivity:0≤D*L) hp₀ hN₀ hα₀ hBd
      have hAA:A0+8≤A:=(le_max_right Kbase _).trans (le_max_right 12 _)
      exact hOld.mono (mul_le_mul_of_nonneg_right hAA (Real.exp_nonneg _))
    · have hpEq:p=p₀:=le_antisymm (le_of_not_gt hp2) hTail.period_ge
      have haEq:a=c₀:=hTail.eq_base_of_period_eq hpEq
      obtain ⟨G₀⟩:=actual_marked_phase_family Deg.hd hLink.ha
      obtain ⟨α₀,hα₀,hp₀,hN₀⟩:=actual_link_parent_NF_of_eq hLink rfl P.n_eq E hE G₀ P.G hP' hNF
      have hFront:G₀.H 0 (phaseAngle α₀)∈frontier (fatouComponent Deg.d a 0):=by
        simpa [orbitPoint] using (actual_center_phase_unit_boundary Deg.hd hLink.ha G₀ hp (norm_phaseAngle α₀)).1
      subst p
      subst a
      have hb:=hFixed θ' (G₀.H 0 (phaseAngle α₀)) hFront hp₀.lands s' hs'
      have hAA:Kbase≤A:=(le_max_left _ (A0+8)).trans (le_max_right 12 _)
      have hEx:1≤Real.exp (2*(D*L+1)):=Real.one_le_exp_iff.2 (by positivity)
      exact hb.mono (hAA.trans (le_mul_of_one_le_right (by linarith [hA]) hEx))
  obtain ⟨J,hJ,hkJ,hJU,hζ,hζ',_,_⟩:=actual_stage_depth_choice Deg.hd hp hLink.hk hs'
  have hJU':(J:ℝ)≤2*(2+(k:ℝ)+(k:ℝ)*x):=hJU.trans (by linarith)
  have h0:=actual_profile_idx0 P
  have hQi:Univ (centerMarks Deg.d b)ᶜ (P.F.P 0):=P.hS ▸ P.F.P_univ 0
  have hT0:=P.hT 0
  rw [h0] at hT0
  have hZero:=actual_phase_zero_passage_of_eq hLink P.n_eq E hE P.G hP' hNF hQi hT0.A_cont hT0.A_maps hT0.A_eq hV' hPass
    hs' hJ hkJ hζ hζ' (by positivity:0≤A*Real.exp (2*(D*L+1))) hShort
  have hFinal:=hTransfer s (K₁*(J:ℝ)^e*(1+A*Real.exp (2*(D*L+1)))) hZero
  have hK:=hCost D hD Q k J hLink.hk hkQ hJ hL x hx0 hJU'
  exact hFinal.mono (by simpa using hK)

end GeneralMultibrot.ActualMotionQuasisymmetry
