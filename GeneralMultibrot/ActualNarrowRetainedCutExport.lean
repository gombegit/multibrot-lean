/- Additive extraction of the original checked actual narrow-copy
proof, exposing each genuine finite-gap retained cut before
the final compact-intersection connectedness argument. -/
module
public import GeneralMultibrot.ActualNarrowConnectivityChain
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowGateCore GeneralMultibrot.ActualNarrowAllowedDigits
open GeneralMultibrot.ActualNarrowExtremeDigits GeneralMultibrot.ActualNarrowAngularIteration
open GeneralMultibrot.ActualNarrowWordGap GeneralMultibrot.ActualNarrowWordPreperiod
open GeneralMultibrot.ActualNarrowParameterGap GeneralMultibrot.ActualNarrowGapCutSystem
open GeneralMultibrot.ActualNarrowFiniteSurvival GeneralMultibrot.ActualNarrowGenericGapPositions
open GeneralMultibrot.ActualNarrowRetainedBoundaryPhase GeneralMultibrot.ActualNarrowFamilyPersistence
open GeneralMultibrot.ActualNarrowCopyCutConnectivity GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualFiniteGapDensity GeneralMultibrot.ActualNarrowExteriorChartAgreement
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutExteriorHorizon
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNarrowRetainedCutExport
set_option maxHeartbeats 4000000

/-- Entire actual narrow survivor locus is compact connected under
its true old repelling characteristic wake profile. No assumption
of connectedness of the survivor locus, or tuning, is used. -/
theorem actual_narrow_copy_cut_separators_from_gate_profile {d n:ℕ}(hd:2 ≤ d)
    {r c₀ q₀:ℂ}{A B:ℝ}{P₀ V₀:Set ℂ}
    (G₀:Gate (n:=n) hd c₀ q₀ A B 1 P₀ V₀)
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1)
    (hRA:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hRB:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (hRefWake:c₀ ∈ Wake (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2)))
    (hPortrait:∀c ∈ multibrotSet d,c ∈ Wake (canonicalExteriorData d hd) A B r
      (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))→
      ∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd c q A B 1 P V∧1<‖cycleMultiplier d c q n‖)
    {jA jB:ℤ}(hjA:(d:ℝ)^n*A=A+jA)(hjB:(d:ℝ)^n*B=B+jB):
    let E:=canonicalExteriorData d hd
    let K:=Limb E A B r (parameterStrip E (1,(A+B)/2))
    let N:=actualNarrowCopy hd E n A B r
    N⊆K∧∀x∈K,x∉N→∃(L:Set ℂ)(v a:ℂ),CutTopology.Line (multibrotSet d) L v∧
      N⊆CutTopology.side L a∧x∉CutTopology.side L a:=by
  classical
  let E:=canonicalExteriorData d hd
  let D:ℝ:=(d:ℝ)^n
  let S:=allowedDigits hd c₀ n A B jA jB
  let U:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let L:=Cut E A B r
  let K:=Limb E A B r (parameterStrip E (1,(A+B)/2))
  let N:=actualNarrowCopy hd E n A B r
  let T:=multibrotSet d∩U
  have hn:=G₀.hn
  have hD:0<D:=by positivity
  have hS:S⊆Icc jA jB:=fun _ h=>h.1
  have hAP:=G₀.hAP
  have hBP:(phaseAngle B)^(d^n)=phaseAngle B:=by
    rw [←phaseAngle_pow];exact (ActualCoLandingPeriod.phaseAngle_eq_iff).2 ⟨jB,by exact_mod_cast hjB⟩
  obtain ⟨hKc,hK,hKM,hrK⟩:=actual_closed_limb hd E hRA hRB (a:=parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) L r:=by
    unfold L Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hRA hRB
  have hrL:r ∈ L:=(show r ∈ multibrotSet d∩L by rw [hLine.2];exact mem_singleton _).2
  have hU:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hNroot:r ∈ N:=⟨hKM hrK,Or.inl rfl⟩
  have hNK:N⊆K:=by
    intro z hz
    rcases hz.2 with h|h
    · exact h.symm ▸ hrK
    · exact ⟨hz.1,Or.inl h.1⟩
  have hKnon:K.Nontrivial:=⟨c₀,⟨G₀.hc,Or.inl hRefWake⟩,r,hrK,fun h=>connectedComponentIn_subset _ _ hRefWake (h.symm ▸ hrL)⟩
  have hKinT:∀z ∈ K,z ≠ r→z ∈ T:=by
    intro z hz hne
    refine ⟨hKM hz,?_⟩
    rcases hz.2 with h|h
    · exact h
    · have he:z ∈ multibrotSet d∩L:=⟨hz.1,h⟩
      rw [hLine.2] at he
      exact (hne he).elim
  have hGate:∀c:T,∃q:ℂ,∃P V:Set ℂ,Gate (n:=n) hd (c:ℂ) q A B 1 P V∧1<‖cycleMultiplier d c q n‖:=
    fun c=>hPortrait c c.2.1 c.2.2
  obtain ⟨_,hFirst,hLast⟩:=actual_extreme_digits_selected G₀ hjA hjB
  let I:ℕ→Type:=fun h=>newGapPairs D A B S h
  have hFinite(h:ℕ):Finite (I h):=(actual_new_gap_pairs_finite hd hn G₀.hAB G₀.hB1 hAP hBP hjA hjB hS h).to_subtype
  have hPL(h:ℕ)(p:I h):∃z ∈ N,
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.1)) (𝓝[>]0) (𝓝 z)∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.2)) (𝓝[>]0) (𝓝 z):=by
    obtain ⟨w,i,j,_,hw,hi,hj,hij,hNext,hEq⟩:=p.2
    rw [hEq]
    exact actual_new_word_gap_parameter_pair hd G₀ hRoot hRA hRB hPortrait hjA hjB hi hj hij hNext w hw
  let e:∀h:ℕ,I h→ℂ:=fun h p=>Classical.choose (hPL h p)
  have eN(h:ℕ)(p:I h):e h p ∈ N:=(Classical.choose_spec (hPL h p)).1
  have eA(h:ℕ)(p:I h):Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.1)) (𝓝[>]0) (𝓝 (e h p)):=(Classical.choose_spec (hPL h p)).2.1
  have eB(h:ℕ)(p:I h):Tendsto (ParameterRaysCore.rayPt E (phaseAngle p.val.2)) (𝓝[>]0) (𝓝 (e h p)):=(Classical.choose_spec (hPL h p)).2.2
  let Gap:∀h:ℕ,I h→Set ℂ:=fun h p=>Wake E p.val.1 p.val.2 (e h p) (parameterStrip E (1,(p.val.1+p.val.2)/2))
  have hBounds(h:ℕ)(p:I h):A<p.val.1∧p.val.1<p.val.2∧p.val.2<B:=
    newGap_pair_bounds hD G₀.hAB G₀.hB1 hjA hjB hS p.2
  have hGapLine(h:ℕ)(p:I h):CutTopology.Line (multibrotSet d) (Cut E p.val.1 p.val.2 (e h p)) (e h p):=by
    unfold Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle _) (norm_phaseAngle _) (eA h p) (eB h p)
  have hGapOpen(h:ℕ)(p:I h):IsOpen (Gap h p):=(hGapLine h p).1.isOpen_compl.connectedComponentIn
  have hGapFront(h:ℕ)(p:I h):K∩frontier (Gap h p)⊆N:=by
    intro z hz
    have hBnd:=hBounds h p
    have hCut:=actual_gap_wake_frontier_subset hd E hBnd.2.1 (by linarith [hBnd.1,hBnd.2.2,G₀.hB1]) (eA h p) (eB h p) hz.2
    have he:z ∈ multibrotSet d∩Cut E p.val.1 p.val.2 (e h p):=⟨hKM hz.1,hCut⟩
    rw [(hGapLine h p).2] at he
    exact (mem_singleton_iff.1 he).symm ▸ eN h p
  let FH:ℕ→Set ℂ:=fun h=>eventualForbidden d hd (n*h+1+n+n) n
  have hFfinite(h:ℕ):(K∩FH h).Finite:=(eventualForbidden_finite_on_M hd hn).subset (inter_subset_inter_left _ hKM)
  have hGapCut(h:ℕ)(p:I h):Cut E p.val.1 p.val.2 (e h p)⊆FH h:=by
    have hP:=actual_gap_pair_phases_eventual hd hAP hBP p.2
    have hMono: n*h ≤ n*h+1+n+n:=by omega
    have hPhA:=eventualPhaseSet_of_early_periodicity (j:=n*h) hMono hP.1.1 hP.1.2
    have hPhB:=eventualPhaseSet_of_early_periodicity (j:=n*h) hMono hP.2.1 hP.2.2
    exact union_subset
      (actual_cut_ray_in_eventualForbidden hd E (canonicalExteriorData_eq d hd) hPhA (eA h p))
      (actual_cut_ray_in_eventualForbidden hd E (canonicalExteriorData_eq d hd) hPhB (eB h p))
  have hGen(h:ℕ)(hh:0<h)(a:ℂ)(ha:a ∈ T)(haOff:a∉FH h):
      ∃θ ∈ Ioo A B,
        ((∀k<h,criticalOrbit d a (n*k+1) ∈ narrowPuzzle hd a n A B)↔θ ∈ angularCore D A B S h)∧
        (∀w:List ℤ,w.length ≤ h→(∀i ∈ w,i ∈ S)→θ ≠ wordAngle D w A∧θ ≠ wordAngle D w B)∧
        (∀p:I h,a ∈ Gap h p↔θ ∈ Ioo p.val.1 p.val.2):=by
    obtain ⟨q,P,V,G,hRep⟩:=hGate ⟨a,ha⟩
    obtain ⟨b,θ,hθ,hbG,hbPhase,hEquiv⟩:=actual_generic_finite_survival_angle G hBP hRA hRB ha.2 hjA hjB h hh haOff
    have hDigits:=allowed_digits_same G₀ G jA jB
    have hEqS:allowedDigits hd a n A B jA jB=S:=hDigits.symm
    have hCrit(k:ℕ):criticalOrbit d a (n*k+1)=((criticalIter d a)^[n])^[k] a:=by
      change (criticalIter d a)^[n*k+1] 0=_
      rw [iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0<d),iterate_mul]
    have hbOff:b∉FH h:=connectedComponentIn_subset _ _ hbG
    refine ⟨θ,hθ,?_,?_,?_⟩
    · simpa only [hCrit,hEqS] using hEquiv
    · intro w hw wS
      constructor
      · intro he
        have hPh:=actual_word_endpoint_eventual hd hAP w hw
        have hPh':phaseAngle θ ∈ eventualPhaseSet d (n*h+1+n+n) n:=by
          rw [he];exact eventualPhaseSet_of_early_periodicity (j:=n*h) (by omega) hPh.1 hPh.2
        apply hbOff
        exact Or.inr (mem_iUnion.2 ⟨⟨phaseAngle θ,hPh'⟩,subset_closure hbPhase⟩)
      · intro he
        have hPh:=actual_word_endpoint_eventual hd hBP w hw
        have hPh':phaseAngle θ ∈ eventualPhaseSet d (n*h+1+n+n) n:=by
          rw [he];exact eventualPhaseSet_of_early_periodicity (j:=n*h) (by omega) hPh.1 hPh.2
        apply hbOff
        exact Or.inr (mem_iUnion.2 ⟨⟨phaseAngle θ,hPh'⟩,subset_closure hbPhase⟩)
    · intro p
      have hBnd:=hBounds h p
      exact (actual_same_gap_component (hGapCut h p) hbG).trans
        (actual_exterior_strict_gap_iff hd E (canonicalExteriorData_eq d hd) G₀.hB1 hBnd.1 hBnd.2.1 hBnd.2.2 hθ (eA h p) (eB h p) hbPhase)
  have hGapBad(h:ℕ)(hh:0<h)(a:ℂ)(ha:a ∈ T)(haOff:a∉FH h)
      (hFail:∃k<h,criticalOrbit d a (n*k+1)∉narrowPuzzle hd a n A B):∃p:I h,a ∈ Gap h p:=by
    obtain ⟨θ,hθ,hEq,hEnd,hSide⟩:=hGen h hh a ha haOff
    obtain ⟨k,hk,hBad⟩:=hFail
    have hNo:θ∉angularCore D A B S h:=fun h=>hBad ((hEq.2 h) k hk)
    obtain ⟨w,i,j,hw,hWS,hi,hj,hij,hNext,hL,hR⟩:=ActualFiniteAffineGapCoverage.finite_gap_coverage
      hD G₀.hAB hjA hjB hS hFirst hLast (angularCore D A B S) (wordAngle D) rfl (fun _=>rfl) (fun _=>rfl) (fun _ _ _=>rfl)
      h hθ hNo hEnd
    let p:I h:=⟨(wordAngle D (w++[i]) B,wordAngle D (w++[j]) A),⟨w,i,j,hw,hWS,hi,hj,hij,hNext,rfl⟩⟩
    exact ⟨p,(hSide p).2 ⟨hL,hR⟩⟩
  have hGapGood(h:ℕ)(hh:0<h)(a:ℂ)(ha:a ∈ T)(haOff:a∉FH h)
      (hGood:∀k<h,criticalOrbit d a (n*k+1) ∈ narrowPuzzle hd a n A B):∀p:I h,a∉Gap h p:=by
    obtain ⟨θ,hθ,hEq,_,hSide⟩:=hGen h hh a ha haOff
    have hθCore:=hEq.1 hGood
    intro p hp
    have hθGap:θ ∈ Ioo p.val.1 p.val.2:=(hSide p).1 hp
    obtain ⟨w,i,j,hw,hWS,hi,hj,hij,hNext,he⟩:=p.2
    rw [he] at hθGap
    have hDis:=actual_word_new_gap_disjoint hD G₀.hAB G₀.hB1 hjA hjB hS hi hj hij hNext w hWS
    exact disjoint_left.1 hDis hθGap (angularCore_antitone hD hjA hjB hS hw hθCore)
  have hAllRetain(h:ℕ)(p:I h):N⊆(Gap h p)ᶜ:=by
    have hh:0<h:=by
      obtain ⟨w,i,j,hw,_⟩:=p.2;omega
    have hBnd:=hBounds h p
    intro x hx
    by_cases he:x=r
    · subst x
      exact actual_ray_landing_avoids_gap hd E G₀.hB1 hBnd.1 hBnd.2.1 hBnd.2.2 ⟨le_rfl,G₀.hAB.le⟩
        (fun h=>not_lt_of_ge hBnd.1.le h.1) (eA h p) (eB h p) hRA
    · have hxT:x ∈ T:=hKinT x (hNK hx) he
      have hRec:∀k:ℕ,criticalOrbit d x (n*k+1) ∈ closure (narrowPuzzle hd x n A B):=(hx.2.resolve_left he).2
      obtain ⟨q,P,V,G,hRep⟩:=hGate ⟨x,hxT⟩
      have hCrit(k:ℕ):criticalOrbit d x (n*k+1)=((criticalIter d x)^[n])^[k] x:=by
        change (criticalIter d x)^[n*k+1] 0=_
        rw [iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0<d),iterate_mul]
      by_cases hBoundary:∃k:ℕ,criticalOrbit d x (n*k+1)∉narrowPuzzle hd x n A B
      · have hDigits:=allowed_digits_same G₀ G jA jB
        obtain ⟨θ,hθ,hAll,hRay⟩:=actual_boundary_survivor_retained_phase G hjA hjB
          (by simpa only [hCrit] using hRec) (by simpa only [hCrit] using hBoundary)
        have hθCore:θ ∈ closure (angularCore D A B S h):=by simpa only [←hDigits] using hAll h
        have hθOut:θ∉Ioo p.val.1 p.val.2:=by
          intro h
          obtain ⟨w,i,j,hw,hWS,hi,hj,hij,hNext,he'⟩:=p.2
          rw [he'] at h
          have hDis:=actual_word_new_gap_disjoint hD G₀.hAB G₀.hB1 hjA hjB hS hi hj hij hNext w hWS
          have hθC:=closure_mono (angularCore_antitone hD hjA hjB hS hw) hθCore
          exact disjoint_left.1 (hDis.closure_right isOpen_Ioo) h hθC
        exact actual_ray_landing_avoids_gap hd E G₀.hB1 hBnd.1 hBnd.2.1 hBnd.2.2 hθ hθOut (eA h p) (eB h p) hRay
      · have hGood:∀k<h,criticalOrbit d x (n*k+1) ∈ narrowPuzzle hd x n A B:=fun k hk=>by by_contra h;exact hBoundary ⟨k,h⟩
        obtain ⟨O,hO,hxO,hLocal⟩:=actual_gate_family_local_survival hd hn (T:=T) inter_subset_left G₀.hAB G₀.hB1 hAP hBP G₀.hAM hGate h hxT hGood
        apply no_gap_of_local_generic_survival hK.isPreconnected hKnon (hFfinite h) (hNK hx) (hGapOpen h p) (hO.inter hU) ⟨hxO,hxT.2⟩
        intro y hy
        have hyT:y ∈ T:=⟨hKM hy.1.1,hy.2.2⟩
        have hyOff:y∉FH h:=fun hg=>hy.1.2 ⟨hy.1.1,hg⟩
        exact hGapGood h hh y hyT hyOff (hLocal y ⟨hyT,hy.2.1⟩) p
  refine ⟨hNK,?_⟩
  intro x hx hxN
  have hxne:x ≠ r:=fun h=>hxN (h.symm ▸ hNroot)
  have hxT:x ∈ T:=hKinT x hx hxne
  have hFail:∃k:ℕ,criticalOrbit d x (n*k+1)∉closure (narrowPuzzle hd x n A B):=by
    by_contra! h
    exact hxN ⟨hxT.1,Or.inr ⟨hxT.2,h⟩⟩
  obtain ⟨k,hk⟩:=hFail
  let h:=k+1
  have hh:0<h:=by omega
  obtain ⟨O,hO,hxO,hLocal⟩:=actual_gate_family_local_failure hd hn (T:=T) inter_subset_left G₀.hAB G₀.hB1 hAP hBP G₀.hAM hGate k hxT hk
  letI:Finite (I h):=hFinite h
  obtain ⟨p,hxGap⟩:=finite_gap_of_local_generic_failure hK.isPreconnected hKnon (hFfinite h) (Gap h) (hGapOpen h) (hGapFront h)
    hx hxN (hO.inter hU) ⟨hxO,hxT.2⟩ (fun y hy=>by
      have hyT:y ∈ T:=⟨hKM hy.1.1,hy.2.2⟩
      have hyOff:y∉FH h:=fun hg=>hy.1.2 ⟨hy.1.1,hg⟩
      have hBad:criticalOrbit d y (n*k+1)∉narrowPuzzle hd y n A B:=fun hm=>hLocal y ⟨hyT,hy.2.1⟩ (subset_closure hm)
      exact hGapBad h hh y hyT hyOff ⟨k,by omega,hBad⟩)
  have hBnd:=hBounds h p
  have heq:=actual_gap_retained_side_complement hd E hBnd.2.1
    (show p.val.2<p.val.1+1 by linarith [hBnd.1,hBnd.2.2,G₀.hB1]) (eA h p) (eB h p)
  refine ⟨Cut E p.val.1 p.val.2 (e h p),e h p,parameterStrip E (1,(p.val.2+p.val.1+1)/2),hGapLine h p,?_,?_⟩
  · rw [heq]
    exact hAllRetain h p
  · rw [heq]
    exact fun he=>he hxGap

end GeneralMultibrot.ActualNarrowRetainedCutExport
