/- Actual first-depth propagation for genuine nonfixed pairs of a
physical satellite Link. Joins the parent reverse length comparison,
complete B–E, Stage F, and the verified phase reduction. -/
module
public import GeneralMultibrot.ActualNFParentShort
public import GeneralMultibrot.ActualNFFirstPassageCost
public import GeneralMultibrot.ActualNFProfileExistence
public import GeneralMultibrot.SatellitePairToZero
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualCenterFrame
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

lemma ParentPhysicalShort.mono {d:ℕ}{hd:2≤d}{p:ℕ}{a:ℂ}{θ s K K':ℝ}
    (h:ParentPhysicalShort d hd p a θ s K)(hK:K≤K'):
    ParentPhysicalShort d hd p a θ s K':=by
  intro B
  obtain ⟨u,hu,y,R,hR,hAvoid,hS⟩:=h B
  exact ⟨u,hu,y,R,hR,hAvoid,hS.mono hK⟩

theorem actual_profile_to_zero_data {C:ℝ}{Q p:ℕ}{b:ℂ}
    (P:ActualNFProfile C Q p b)(i:ℤ){α θ:ℝ}{V:ℝ→ℂ}
    (hP:Pair Deg.d P.F.n Deg.hd b P.G (idx P.F.n i) α θ)
    (hV:End Deg.d Deg.hd b (P.F.P i) (P.T i).A α θ V):
    let j:=idx P.F.n i
    let n:=P.F.n
    let m:=if j=0 then 0 else n-j
    ∃ V':ℝ→ℂ,Pair Deg.d n Deg.hd b P.G 0 α ((Deg.d:ℝ)^m*θ) ∧
      End Deg.d Deg.hd b (P.F.P 0) (P.T 0).A α ((Deg.d:ℝ)^m*θ) V' ∧
      ∀ s K:ℝ,PairLen Deg.d n b P.G (P.F.P 0) (P.T 0).A α V' (s-m) K→
          PairLen Deg.d n b P.G (P.F.P i) (P.T i).A α V s K:=by
  intro j n m
  have hj:=idx_lt P.F.n_pos i
  have h0:=actual_profile_idx0 P
  have hm:m≤n:=by dsimp [m];split_ifs <;> omega
  have hjm:(j+m)%n=0:=by
    dsimp [m]
    split_ifs with h
    · simp [h]
    · rw [show j+(n-j)=n by omega,Nat.mod_self]
  have hE:partialExponent Deg.d n j m=1:=by
    unfold partialExponent
    split_ifs with h
    · dsimp [m] at h
      split_ifs at h <;> omega
    · rfl
  have he:(partialExponent Deg.d n j m:ℝ)*α=α+(0:ℤ):=by simp [hE]
  have hp:=actual_partial_pair_image Deg.hd P.hc P.G hj hm hP he
  rw [hjm] at hp
  have hQi:Univ (centerMarks Deg.d b)ᶜ (P.F.P i):=P.hS ▸ P.F.P_univ i
  have hQ0:Univ (centerMarks Deg.d b)ᶜ (P.F.P 0):=P.hS ▸ P.F.P_univ 0
  have hTi:=P.hT i
  have hT0:=P.hT 0
  rw [h0] at hT0
  obtain ⟨V',hV'⟩:=actual_pair_end Deg.hd P.hc P.G hQ0 hT0.A_maps hT0.A_eq hp.lands
  obtain ⟨hP',hTransfer⟩:=actual_pair_to_zero Deg.hd P.hc P.G hj hQi hQ0 hTi.A_cont hTi.A_maps hTi.A_eq hTi.A_zero
    hT0.A_cont hT0.A_maps hT0.A_eq hT0.A_zero hP hV hV'
  exact ⟨V',hP',hV',hTransfer⟩

-- Type transports for the physical period equality; chart formulas remain
-- the same actual functions, not an arbitrary re-choice of coordinates.
theorem actual_link_parent_NF_of_eq {p k N M:ℕ}{a b:ℂ}(hL:Link Deg.d p k a b)
    (hN:N=p)(hM:M=p*k)(E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (G₀:MarkedPhaseFamily Deg.d N a)(G₁:MarkedPhaseFamily Deg.d M b){α θ:ℝ}
    (hPair:Pair Deg.d M Deg.hd b G₁ 0 α θ)(hNF:NF Deg.d α):
    ∃ α₀∈Ioo (-(1/2):ℝ) (1/2),Pair Deg.d N Deg.hd a G₀ 0 α₀ θ∧NF Deg.d α₀:=by
  subst N
  subst M
  exact actual_nonfixed_link_phase_zero Deg.hd hL E hE G₀ G₁ hPair hNF

theorem actual_phase_zero_passage_of_eq {p k N:ℕ}{a b:ℂ}(hL:Link Deg.d p k a b)
    (hN:N=p*k)(E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (G₁:MarkedPhaseFamily Deg.d N b){α θ:ℝ}(hPair:Pair Deg.d N Deg.hd b G₁ 0 α θ)(hNF:NF Deg.d α)
    {Q A:ℂ→ℂ}(hQ:Univ (centerMarks Deg.d b)ᶜ Q)(hAc:ContinuousOn A H)(hAm:∀v∈H,‖A v‖<1)
    (hAe:∀v∈H,Q (A v)=G₁.H 0 (exp (-v))){V:ℝ→ℂ}(hV:End Deg.d Deg.hd b Q A α θ V)
    {C:ℝ}{e:ℕ}
    (Pass:∀ {p k:ℕ}{a b:ℂ}(hL:Link Deg.d p k a b),
      ∀ E:ExteriorData Deg.d,(∀c,E.chart c=parameterPhi Deg.d Deg.hd c)→
      ∀ (G:MarkedPhaseFamily Deg.d (p*k) b) {α θ:ℝ},
      Pair Deg.d (p*k) Deg.hd b G 0 α θ→NF Deg.d α→
      ∀ {Q A:ℂ→ℂ},Univ (centerMarks Deg.d b)ᶜ Q→ContinuousOn A H→
      (∀v∈H,‖A v‖<1)→(∀v∈H,Q (A v)=G.H 0 (exp (-v)))→
      ∀ {L:ℝ→ℂ},End Deg.d Deg.hd b Q A α θ L→∀ s:ℝ,0≤s→
      ∀ J:ℕ,2≤J→k≤J→
      (Deg.d:ℝ)^(-((J*p:ℕ):ℝ))*(Deg.d:ℝ)^(k*p)<(Deg.d:ℝ)^(-s)→
      (Deg.d:ℝ)^(-((J*(p*k):ℕ):ℝ))*(Deg.d:ℝ)^(k*p)<(Deg.d:ℝ)^(-s)→
      ∀ K:ℝ,0≤K→ParentPhysicalShort Deg.d Deg.hd p a θ s K→
      PairLen Deg.d (p*k) b G Q A α L s (C*(J:ℝ)^e*(1+K)))
    {s:ℝ}(hs:0≤s){J:ℕ}(hJ:2≤J)(hkJ:k≤J)
    (hζ:(Deg.d:ℝ)^(-((J*p:ℕ):ℝ))*(Deg.d:ℝ)^(k*p)<(Deg.d:ℝ)^(-s))
    (hζ':(Deg.d:ℝ)^(-((J*(p*k):ℕ):ℝ))*(Deg.d:ℝ)^(k*p)<(Deg.d:ℝ)^(-s))
    {K:ℝ}(hK:0≤K)(hStart:ParentPhysicalShort Deg.d Deg.hd p a θ s K):
    PairLen Deg.d N b G₁ Q A α V s (C*(J:ℝ)^e*(1+K)):=by
  subst N
  exact Pass hL E hE G₁ hPair hNF hQ hAc hAm hAe hV s hs J hJ hkJ hζ hζ' K hK hStart

theorem actual_first_nonfixed_passage
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C C₁₅:ℝ,1≤C∧2≤C₁₅∧
      (∀ {Q p:ℕ}{c:ℂ},1<p→Chain Deg.d Q p c→Nonempty (ActualNFProfile C Q p c))∧
      ∀ D:ℝ,1≤D→∀ Q:ℕ,2≤Q→
      let L:=Real.log (10*(Q:ℝ))
      1≤L→ActualFirstNFPassage C D C₁₅ Q L:=by
  obtain ⟨C,hC,hProfiles⟩:=actual_NF_profile_of_chain Deg.hd E hE
  obtain ⟨K₁,hK₁,e,hPass⟩:=actual_NF_phase_zero_passage Deg.hd
  let A:=max 12 (A0+8)
  have hA:12≤A:=le_max_left _ _
  obtain ⟨C₁₅,hC₁₅,hCost⟩:=actual_NF_first_passage_cost hA hK₁ (F:=1) (by norm_num) e
  refine ⟨C,C₁₅,hC,hC₁₅,hProfiles,?_⟩
  intro D hD Q hQ L hL p k a b hChain hLink hkQ hParent x x' hx hThresh hxx P i α θ V hα hPair hNF hEnd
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
    by_cases hp1:p=1
    · have hb:=actual_parent_physical_short_main Deg.hd (by simpa [hp1] using hLink.ha) (θ:=θ') hs'
      subst p
      refine hb.mono ?_
      have hEx:1≤Real.exp (2*(D*L+1)):=Real.one_le_exp_iff.2 (by positivity)
      exact hA.trans (le_mul_of_one_le_right (by linarith) hEx)
    · have hp2:1<p:=by omega
      obtain ⟨P₀⟩:=hProfiles hp2 hChain
      obtain ⟨α₀,hα₀,hp₀,hN₀⟩:=actual_link_parent_NF_of_eq hLink P₀.n_eq P.n_eq E hE P₀.G P.G hP' hNF
      have hDiv:s'/(P₀.F.n:ℝ)=s'/p:=by rw [P₀.n_eq]
      have hBd:ActualNFBound C Q p a (s'/P₀.F.n) (D*L):=by rw [hDiv];exact hParent _ hLx
      have hOld:=actual_parent_physical_short_from_bound P₀ hs' (by positivity:0≤D*L) hp₀ hN₀ hα₀ hBd
      exact hOld.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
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
