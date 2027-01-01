/- Actual all-phase shortening at a finite marked satellite center.
Area packing, local inverse agreement and endpoint overlap are
physical theorems, not premises on an abstract center configuration. -/
module
public import GeneralMultibrot.UnboundedShortenStrandExistence
public import GeneralMultibrot.UnboundedShortenAreaAdapter
public import GeneralMultibrot.UnboundedActualEndpointOverlap
public import GeneralMultibrot.UnboundedActualAdmissiblePull
public import GeneralMultibrot.UnboundedActualProp95a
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
namespace GeneralMultibrot.UnboundedShorten
variable [Deg:CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.concreteInstances false

theorem actual_lemma_9_4 {C:ℝ}(hC:1≤C)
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
      ∀ Q:ℕ,2≤Q→Chain Deg.d Q F.n c→∀ K:ℝ,2≤K→∀ τ:ℕ,
      B₀*(Real.log (2*K)+Real.log (Real.log (10*(Q:ℝ))))≤τ→
      Shortening F G T τ K (Real.log F.k+C₁₁*(1+τ+Real.sqrt K)):=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨Csep,hCsep,hSpacing⟩:=actual_frame_neighbor_spacing (Deg:=Deg) hC
  obtain ⟨C₀,hC₀,hRoom⟩:=actual_shorten_room Deg.hd Csep hCsep
  obtain ⟨B₀,hB₀,hSetup⟩:=actual_shorten_setup_strong Deg.hd E hE C₀ hC₀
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
