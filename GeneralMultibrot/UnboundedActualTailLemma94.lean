/- Actual center-to-equipotential shortening beyond a fixed arbitrary satellite-tail base. -/
module
public import GeneralMultibrot.UnboundedActualLemma94
public import GeneralMultibrot.UnboundedActualTailShortenSetup
public import GeneralMultibrot.ActualNonfixedProp107
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualEndpointOverlap GeneralMultibrot.UnboundedActualAdmissiblePull
open GeneralMultibrot.UnboundedActualProp95a GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedShortenDiskAdapter GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPuncturedHalfplaneArea
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedCenterGeometry.Data (per_congr)
open GeneralMultibrot.UnboundedActualTailDelay
namespace GeneralMultibrot.UnboundedShorten
variable [Deg:CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.concreteInstances false

theorem actual_tail_lemma_9_4 {C:ℝ}(hC:1≤C) {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ B₀ C₁₁:ℝ,2≤B₀∧0<C₁₁∧∀(F:Frame C)(c:ℂ)(hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c)(T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→
      (∀i,F.F i=G.H (idx F.n i))→
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ Q:ℕ,2≤Q→Tail Deg.d Q p₀ c₀ F.n c→∀ K:ℝ,2≤K→∀ τ:ℕ,
      B₀*(Real.log (2*K)+Real.log (Real.log (10*(Q:ℝ))))≤τ→
      Shortening F G T τ K (Real.log F.k+C₁₁*(1+τ+Real.sqrt K)):=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨Csep,hCsep,hSpacing⟩:=actual_frame_neighbor_spacing (Deg:=Deg) hC
  obtain ⟨C₀,hC₀,hRoom⟩:=actual_shorten_room Deg.hd Csep hCsep
  obtain ⟨B₀,hB₀,hSetup⟩:=actual_tail_shorten_setup_strong Deg.hd hc₀ E hE C₀ hC₀
  obtain ⟨C₁,hC₁,hArea⟩:=area_shortening_core
  obtain ⟨M,hOverlap⟩:=actual_frame_endpoint_overlap (Deg:=Deg) hC
  obtain ⟨B,hB,hStart⟩:=actual_frame_dist_start (Deg:=Deg) hC
  let C₂:=C₁*(M+1)*(2*π)
  have hC₂:0<C₂:=by unfold C₂;positivity
  let C₁₁:=B+2+√C₂
  have hC₁₁:0<C₁₁:=by dsimp [C₁₁];linarith [Real.sqrt_nonneg C₂]
  refine ⟨B₀,C₁₁,hB₀,hC₁₁,?_⟩
  intro F c hc G T hS hw hF hCon hPeriod hT hTau Q hQ hChain K hK τ hτ
  intro α θ s L hAll
  have hn:F.n>0:=F.n_pos
  have hn2:2≤F.n:=by have hk:=F.two_le;have hp:=F.nm_pos;dsimp [Frame.n];nlinarith
  obtain ⟨σ,δ,ε₁,ε₂,g,HS⟩:=hSetup Q hQ F.n c hChain hc G K hK τ hτ
  have hSept:=hSpacing F c hc G hS hw hF
  have hStr:∀i:Fin F.n,∃ S:PhysicalStrand Deg.d F.n c G τ K C₀ i.val,
      S.Q=F.P (i.val:ℤ)∧S.A=(T (i.val:ℤ)).A∧S.φ=α i∧S.J τ S.b=L i (s i):=by
    intro i
    have hi:i.val<F.n:=i.2
    have hidx:idx F.n (i.val:ℤ)=i.val:=idx_nat F G T hS hT hi
    have hTi:=hT (i.val:ℤ)
    have hCi:=hCon (i.val:ℤ)
    rw [hidx] at hTi hCi
    obtain ⟨hα,hPair,hEnd,hs,β,hβ,r,L',hPhase,_,hEnd',hLen⟩:=hAll i hi
    have hCov:=frame_cover F G T hS hT (i.val:ℤ)
    have hMark:G.H i.val 1∈phaseContacts Deg.d c F.n i.val:=by
      have he:F.P (i.val:ℤ) 0=G.H i.val 1:=by
        have hh:=hTi.A_eq 0 wire_zero;simpa [hTi.A_zero] using hh
      rwa [←he]
    have hR:∀ z z':ℍ,dist z z'≤2→PhysicalAdmissible Deg.d F.n c G (F.P (i.val:ℤ) (ycay UpperHalfPlane.I z'))→
      greenPotential Deg.d c (F.P (i.val:ℤ) (ycay UpperHalfPlane.I z))≤C₀ ∧
      ∀j<F.n,∀b:ℂ,‖b‖<1→G.H j b=F.P (i.val:ℤ) (ycay UpperHalfPlane.I z)→Real.exp (-C₀)≤‖b‖:=by
      intro z z' hz hA
      exact hRoom F.n hn2 c hc G hSept _ (hol_ycay hCov.diff UpperHalfPlane.I)
        (fun v l hl he=>hCov.maps (mem_ball_zero_iff.2 (norm_ycay_lt _ _)) ⟨l,he.symm⟩)
        z z' hA.1 hA.2 hz
    exact actual_strand_from_pair_len Deg.hd hc G hi hCov hTi.A_cont hTi.A_maps hTi.A_eq hTi.A_zero hMark hK τ
      (abs_le.2 ⟨hα.1.le,hα.2.le⟩) hPhase hEnd hEnd' hLen hR
  choose S hSQ hSA hSφ hSL using hStr
  let X:(i:ℕ)→PhysicalStrand Deg.d F.n c G τ K C₀ (i%F.n):=
    fun i=>S ⟨i%F.n,Nat.mod_lt _ hn⟩
  have hXQ:∀i<F.n,(X i).Q=F.P (i:ℤ):=by
    intro i hi;simpa only [X,Nat.mod_eq_of_lt hi] using hSQ ⟨i%F.n,Nat.mod_lt _ hn⟩
  have hXA:∀i<F.n,(X i).A=(T (i:ℤ)).A:=by
    intro i hi;simpa only [X,Nat.mod_eq_of_lt hi] using hSA ⟨i%F.n,Nat.mod_lt _ hn⟩
  have hXφ:∀i<F.n,(X i).φ=α i:=by
    intro i hi;simpa only [X,Nat.mod_eq_of_lt hi] using hSφ ⟨i%F.n,Nat.mod_lt _ hn⟩
  have hXL:∀i<F.n,(X i).J τ (X i).b=L i (s i):=by
    intro i hi;simpa only [X,Nat.mod_eq_of_lt hi] using hSL ⟨i%F.n,Nat.mod_lt _ hn⟩
  let Λ:=2+√C₂*√K
  have hΛ:0≤Λ:=by dsimp [Λ];positivity
  by_contra! hFar
  have hEndFar:∀i<F.n,Real.log F.k+B*(1+τ)+Λ≤dd 0 (L i (s i)):=by
    intro i hi
    refine le_trans ?_ (hFar i hi).le
    dsimp [Λ,C₁₁]
    nlinarith [Real.sqrt_nonneg C₂,Real.sqrt_nonneg K,show 0≤(τ:ℝ) by positivity]
  have hBStart:∀i<F.n,dist UpperHalfPlane.I ((X i).HpJ τ ((X i).path 0))≤
      Real.log F.k+B*(1+τ):=by
    intro i hi
    rw [←dd_ycay UpperHalfPlane.I, ycay_self,(X i).HpJ_ycay,(X i).path.source,(X i).anchor_now Deg.hd,
      physicalArm_pt (div_pos sh_pos (pow_pos (show 0<(Deg.d:ℝ) by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _)),hXA i hi,hXφ i hi]
    have hEq:2*π*(sh/(Deg.d:ℝ)^τ)=Real.log 2/(Deg.d:ℝ)^τ:=by unfold sh;field_simp <;> ring
    rw [hEq]
    exact hStart F c G T hS hT hTau i (α i) τ (abs_le.2 ⟨(hAll i hi).1.1.le,(hAll i hi).1.2.le⟩)
  have hBEnd:∀i<F.n,dist UpperHalfPlane.I ((X i).HpJ τ ((X i).path 1))=dd 0 (L i (s i)):=by
    intro i hi
    rw [←dd_ycay UpperHalfPlane.I,ycay_self,(X i).HpJ_ycay,(X i).path.target,hXL i hi]
  have hQcov:∀i,Cov (F.S:Set ℂ)ᶜ (X i).HpQ:=fun i=>hS ▸ (X i).HpQ_cov hc
  have hAgree:∀i<F.S.card,∀j<F.S.card,∀ z z':ℍ,
      (∃t,dist z ((X i).path t)<1)→(∃t,dist z' ((X j).path t)<1)→
      (X i).HpQ ((X i).HpJ τ z)=(X j).HpQ ((X j).HpJ τ z')→
      (X i).HpQ=(X j).HpQ ∧ (X i).HpJ τ z=(X j).HpJ τ z':=by
    intro i hi j hj z z' hzi hzj he
    rw [F.card_S] at hi hj
    obtain ⟨t,ht⟩:=hzi
    obtain ⟨t',ht'⟩:=hzj
    have he':(X i).Q ((X i).J τ z)=(X j).Q ((X j).J τ z'):=by
      change (X i).Q (ycay UpperHalfPlane.I ((X i).HpJ τ z))=
        (X j).Q (ycay UpperHalfPlane.I ((X j).HpJ τ z')) at he
      rwa [(X i).HpJ_ycay,(X j).HpJ_ycay] at he
    by_cases hij:i=j
    · subst j
      have hEq:=actual_agree_same Deg.hd hc HS (X i) ht ht' he'
      exact ⟨rfl,congrArg toHp hEq⟩
    · have hne:i%F.n≠j%F.n:=by simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
      have hFam:(X i).Q 0=(X j).Q 0→(X i).Q=(X j).Q:=by
        rw [hXQ i hi,hXQ j hj]
        intro he
        exact (per_congr F.P_per (frame_vertex_congruence F hc hCon hPeriod hi hj he)).symm
      obtain ⟨hQeq,hJeq⟩:=actual_agree_diff Deg.hd hc HS (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hne
        (X i) (X j) hFam ht ht' he'
      exact ⟨funext (fun v=>congrArg (fun q=>q (ycay UpperHalfPlane.I v)) hQeq),congrArg toHp hJeq⟩
  have hOver:(∀i<F.S.card,Λ≤dist ((X i).HpJ τ ((X i).path 0)) ((X i).HpJ τ ((X i).path 1)))→
      ∀ x:ℍ,∀ U⊆Finset.range F.S.card,
      (∀i∈U,dist x ((X i).HpJ τ ((X i).path 1))<Λ)→
      (∀i∈U,∀j∈U,(X i).HpQ=(X j).HpQ)→U.card≤M:=by
    intro _ x U hU hNear hEq
    have hUF:U⊆Finset.range F.n:=by simpa only [F.card_S] using hU
    have hu:∀i∈U,i<F.n:=fun i hi=>Finset.mem_range.1 (hUF hi)
    apply hOverlap F c hc G T hCon hPeriod hT hTau α θ s L (fun i hi=>⟨(hAll i hi).2.1,(hAll i hi).2.2.1⟩) Λ hΛ x U hUF
    · intro i hi
      linarith [hEndFar i (hu i hi),show 0≤B*(1+τ) by positivity]
    · intro i hi
      have hh:=hNear i hi
      change dist x ((X i).HpJ τ ((X i).path 1))<Λ at hh
      change dist x (toHp ((X i).J τ ((X i).path 1)))<Λ at hh
      rw [(X i).path.target,hXL i (hu i hi)] at hh
      exact hh.le
    · intro i hi j hj
      have he:=congrFun (hEq i hi j hj) UpperHalfPlane.I
      change (X i).Q (ycay UpperHalfPlane.I UpperHalfPlane.I)=(X j).Q (ycay UpperHalfPlane.I UpperHalfPlane.I) at he
      rwa [ycay_self,hXQ i (hu i hi),hXQ j (hu j hj)] at he

  obtain ⟨j,hj,hjArea⟩:=hArea F.S (by rw [F.card_S];exact hn2)
    (fun i=>(X i).HpQ) hQcov (fun i=>(X i).HpJ τ) (fun i=>(X i).path) K (by linarith)
    (fun i _=>(X i).HpJ_hol τ) (fun i _ z=>(X i).HpJ_deriv_ne Deg.hd hc τ z)
    (fun i _=>(X i).path.continuous) (fun i _=>(X i).var)
    (fun i _ z z' he=>(X i).HpJ_deck Deg.hd hc τ he)
    hAgree M hOver
  rw [F.card_S] at hj
  have hjFar:=hEndFar j hj
  have hjStart:=hBStart j hj
  have hjEnd:=hBEnd j hj
  change dist ((X j).HpJ τ ((X j).path 0)) ((X j).HpJ τ ((X j).path 1))<Λ at hjArea
  linarith [dist_triangle UpperHalfPlane.I ((X j).HpJ τ ((X j).path 0)) ((X j).HpJ τ ((X j).path 1))]

end GeneralMultibrot.UnboundedShorten

open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedNonfixedPairs GeneralMultibrot.UnboundedNonfixedProp95
open GeneralMultibrot.UnboundedNonfixedLemma111 GeneralMultibrot.UnboundedCenterPairRecurrence
open GeneralMultibrot.UnboundedActualProp95 GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2800000
variable [Deg:CuspDegree]

theorem actual_tail_nonfixed_profile_shorten {C:ℝ}(hC:1≤C) {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ B D:ℝ,2≤B∧1≤D∧∀ {Q p:ℕ}{c:ℂ},2≤Q→Tail Deg.d Q p₀ c₀ p c→
      ∀ {K x₁ x₂:ℝ},2≤K→0≤x₁→
      (∀ x:ℝ,x₁≤x→x≤x₂→ActualNFBound C Q p c x K)→
      ∀ x:ℝ,x₁+2*tau B (Real.log (10*(Q:ℝ))) K+1≤x→x≤x₂→
      ActualNFBound C Q p c x (D*(Real.log (10*(Q:ℝ))+Real.sqrt K)):=by
  obtain ⟨B₀,C₁₁,hB₀,hC₁₁,h94⟩:=actual_tail_lemma_9_4 hC hc₀ E hE
  obtain ⟨B,D₀,hB,hD₀,h95⟩:=actual_nonfixed_prop95 (Deg:=Deg) hC hB₀ hC₁₁
  let D:=max 1 D₀
  have hD:1≤D:=le_max_left _ _
  refine ⟨B,D,hB,hD,?_⟩
  intro Q p c hQ hCh K x₁ x₂ hK hx₁ hBound x hx hx₂ P i α θ V hα hp hnf he
  let L:=Real.log (10*(Q:ℝ))
  let τ:=tau B L K
  have hKQ:(P.F.k:ℝ)≤Q:=by exact_mod_cast P.k_le
  have hLog:Real.log (10*(P.F.k:ℝ))≤L:=Real.log_le_log (by positivity [P.F.k_pos]) (by linarith)
  have hL:0<L:=by
    dsimp [L]
    apply Real.log_pos
    have h:2≤(Q:ℝ):=by exact_mod_cast hQ
    linarith
  have hCh':Tail Deg.d Q p₀ c₀ P.F.n c:=P.n_eq.symm ▸ hCh
  have h94':Lemma94 P.F P.G P.T B₀ C₁₁ L:=
    h94 P.F c P.hc P.G P.T P.hS P.hw P.hF P.hContact P.hPer P.hT P.hTau Q hQ hCh'
  have hn:0<(P.F.n:ℝ):=by exact_mod_cast P.F.n_pos
  have hs:(P.F.n:ℝ)*x≤(P.F.n:ℝ)*x₂:=mul_le_mul_of_nonneg_left hx₂ hn.le
  have hb(i:ℤ)(a b:ℝ)(L0:ℝ→ℂ)(s:ℝ)(ha:a∈Ioo (-(1/2):ℝ) (1/2))
      (hp:Pair Deg.d P.F.n Deg.hd c P.G (idx P.F.n i) a b)(hnf:NF Deg.d a)
      (he:End Deg.d Deg.hd c (P.F.P i) (P.T i).A a b L0)
      (hs1:(P.F.n:ℝ)*x₁≤s)(hs2:s≤(P.F.n:ℝ)*x₂):
      PairLen Deg.d P.F.n c P.G (P.F.P i) (P.T i).A a L0 s K:=by
    have h1:x₁≤s/(P.F.n:ℝ):=(le_div_iff₀ hn).2 (by linarith [mul_comm x₁ (P.F.n:ℝ)])
    have h2:s/(P.F.n:ℝ)≤x₂:=(div_le_iff₀ hn).2 (by linarith [mul_comm x₂ (P.F.n:ℝ)])
    have ht:=hBound _ h1 h2 P i a b L0 ha hp hnf he
    rwa [mul_div_cancel₀ _ hn.ne'] at ht
  have hh:=h95 P.F c P.hc P.G P.T P.hS P.hT P.hw P.hF P.hTau L hLog h94' K τ hK rfl x₁ x₂ hx₁ hb i hα hp hnf he hs
  have hRes:=hh.2 (mul_le_mul_of_nonneg_left hx hn.le)
  exact hRes.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [Real.sqrt_nonneg K]))


end GeneralMultibrot.ActualMotionQuasisymmetry
