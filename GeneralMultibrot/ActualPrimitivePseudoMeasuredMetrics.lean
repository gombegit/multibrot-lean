/- Actual corrected measured source metric providers: same genuine
walks, exact projected Seg labels, one normalized source metric for
every selected class and every finite omitted-class test. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
public import GeneralMultibrot.ActualPrimitivePseudoCompletedGapEnds
public import GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
public import GeneralMultibrot.ActualPrimitivePseudoLiteralEndTest
public import GeneralMultibrot.ActualPrimitivePseudoAllEndTests
public import GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitivePseudoFineProjectionMarks GeneralMultibrot.ActualPrimitiveSegDomainTransport
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitiveSmoothGapAdapter GeneralMultibrot.ActualPrimitivePseudoUniformMetricTests
open GeneralMultibrot.ActualPrimitivePseudoLiteralEndTest GeneralMultibrot.ActualPrimitivePseudoCompletedGapEnds
open GeneralMultibrot.ActualPrimitiveTrimmedGapTails GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitivePseudoAllEndTests GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredMetrics
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M M':PseudoMarked d p c φ}(O₀:Outer M)(hd:2≤d)
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
variable {K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain O₀.U K
variable (C:PhysicalHoles O₀.U K)(H:Sys (physicalDomain O₀.U K) (physicalF O₀.U K) P h)
variable (L Lsmall:LowSystem H)(Ex:EndExhaustion (U:=O₀.U) (K:=K) P h)
variable (r₀:Option (Fin p)→ℝ)(hr₀:∀e,0≤r₀ e∧r₀ e<L.k e/2)(hrSmall:∀e,r₀ e<Lsmall.k e)
    (hrZero:r₀ none=0)(hrPos:∀i:Fin p,0<r₀ (some i))
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r₀}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r₀ e) (L.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r₀ (fun e=>radialPull (r₀ e) (L.k e/2)) x)
variable (hV:trimmed H L r₀=O₀.U\⋃i:ZMod p,closure (M.B i))
    (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)) '' Icc 0 1)
variable {q₀:ℕ}(e₀:Fin q₀≃M.level (τ*p))
variable {Ps:Option (Fin q₀)→ℂ→ℂ}{hs:Option (Fin q₀)→ℝ}
local notation "X₀"=>physicalDomain (F₀ ⁻¹' O₀.U) (fun i:Fin q₀=>closure (Subtype.val (e₀ i)))
local notation "X₁"=>pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) (trimmed H L r₀)
variable (Hs:Sys (physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' O₀.U) (fun i:Fin q₀=>closure (e₀ i).val))
    (physicalF (((criticalIter d c∘φ)^[τ*p]) ⁻¹' O₀.U) (fun i:Fin q₀=>closure (e₀ i).val)) Ps hs)
variable (Ls:LowSystem Hs)
variable (Es:EndExhaustion (U:=((criticalIter d c∘φ)^[τ*p]) ⁻¹' O₀.U) (K:=fun i:Fin q₀=>closure (e₀ i).val) Ps hs)
variable (he:physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' O₀.U) (fun i:Fin q₀=>closure (e₀ i).val)=
    pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) (trimmed H L r₀))
variable {κ Λ w Wout Cerr:ℝ}(hΛ:0<Λ)(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hY:IsOpen (physicalDomain O₀.U K))
variable (hWt:∀α,A.X α=(b α).wid-2)(hB:∀α,(b α).e=some (phase (A.asrc α)))(hB1:∀α,(b α).f=some (phase (A.atgt α)))
variable {β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)(hFd:ContDiff ℝ 1 ((criticalIter d c∘φ)^[(τ*p)]))
variable (hVreg:trimmed H L r₀⊆(actualPseudoValues (criticalIter d c∘φ) (τ*p))ᶜ)
variable (hCompact:∀C:Set ℂ,IsCompact C→C⊆physicalDomain O₀.U K→∀i,Cᶜ∈physicalF O₀.U K i)
variable (η:ℝ)(hη:0<η)(hη1:η+η<1)(hηCost:∀α,2*(η+η)*((b α).wid+1)≤1)
    (hηr:∀i:Fin p,r₀ (some i)<η*h (some i))
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable (W:PseudoWalkData O₀ hd H D e₀)
variable (DM:∀Y:M'.level (τ*p),PseudoEndModel (((criticalIter d c∘φ)^[τ*p]) ⁻¹' physicalDomain O₀.U K) (pseudoOriginalCore (M:=fun _=>M') (τ:=τ) Y)
  (P (some (phase (ov Y)))) ((criticalIter d c∘φ)^[τ*p]) (h (some (phase (ov Y)))) Λ ((M'.actualTower hd).deg d (τ*p) Y))
variable (O:M'.level (τ*p)→Set ℂ)(hO:∀Y,IsOpen (O Y))
variable (l r:∀j:EndTest A,j.val.2→ℝ)(ε:EndTest A→ℝ)(δ:ℝ)(hδ:0<δ)
    (hδH:∀i,δ<h i/2∧δ≤L.k i)(hδE:∀j,δ≤ε j*h (GeneralMultibrot.ActualPrimitivePseudoAllEndTests.e A j))
    (hJ:∀j u,Icc (l j u) (r j u)⊆(b u.val).J)
    (hFar:∀j u,∀z∈S (h (b u.val).e),z.re∈Icc (l j u) (r j u)→h (b u.val).e-δ<z.im→
      (b u.val).T z∈S (L.k (b u.val).f))
    (hMiddle:∀i j z v,z∈S (h i)→v∈S (Lsmall.k j)→P i z=P j v→z.im<δ∨h i-δ<z.im)
variable (hSeeds:∀Y j,∀z∈O Y∩(((criticalIter d c∘φ)^[τ*p]) ⁻¹' physicalDomain O₀.U K),
    ∃u∈S (DM Y).h,(DM Y).P u=z∧(DM Y).T u∈S (min (ε j*h (some (phase (ov Y)))) (L.k (some (phase (ov Y))))))
variable (hRef:∀V:M.level (τ*p),∃Y:M'.level (τ*p),ov Y=ov V∧closure V.val⊆O Y∧
    ((M.actualTower hd).deg d (τ*p) V)=((M'.actualTower hd).deg d (τ*p) Y)∧
    ∀j:EndTest A,j.val.1=ov V→∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (((M.actualTower hd).deg d (τ*p) V)*(budget A j+1))∧
      QRTargetLiftMetricControl (DM Y).P (DM Y).R (h (some (phase (ov Y)))) (ε j)
        ((·/(h (some (phase (ov Y))))) '' Cm (fun u=> -r j u) (fun u=> -l j u)) ρ)

local notation "Pr"=>literalProj hd H L r₀ (E:=E) e₀ Hs Ls he A b hneq hY
local notation "Aseg"=>ActualPrimitiveWalkBaseData.actualSeg Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W

include hΛ C Ex hr₀ hCompact hE hEi in
/-- A selected end model may be indexed by its known physical start
phase before applying the genuine selected-class length theorem. -/
theorem selected_with_named_end (s:Seg (sysCast he Hs) (lowCast he Hs Ls))(α:A.Arc)
    (hSel:proj (sysCast he Hs) (lowCast he Hs Ls) H L (pseudo_q H L r₀ (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
      (pseudo_q_proper H L r₀ (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY s=some α)
    {i:Option (Fin p)}(hi:(b α).e=i){K₀:Set ℂ}{n₀:ℕ}
    (M₀:PseudoEndModel (F₀ ⁻¹' Y₀) K₀ (P i) F₀ (h i) Λ n₀)
    (V:Set ℂ)(hV:V∈physicalF (F₀ ⁻¹' O₀.U) (fun j:Fin q₀=>closure (e₀ j).val) (some (src (sysCast he Hs) (lowCast he Hs Ls) s)))
    (hSeeds:∀z∈V∩(F₀ ⁻¹' Y₀),∃u∈S M₀.h,M₀.P u=z∧M₀.T u∈S (L.k i))
    (h0:r₀ i<η*h i)(h1:r₀ (b α).f<η*h (b α).f)(hη1:η+η<1)(hCost:2*(η+η)*((b α).wid+1)≤1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal ((b α).wid+1)∧
      ∀(s':GenuineSegment (sysCast he Hs) (lowCast he Hs Ls))(hSame:mk _ _ s'=s)(f v:ℝ→ℂ),
        (∀t:J,f t=(s'.path t:ℂ))→(∀t∈Ioo (0:ℝ) 1,HasDerivAt f (v t) t)→
        1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
  subst i
  obtain ⟨R⟩:=exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (b α)
  exact GeneralMultibrot.ActualPrimitivePseudoSelectedSegMetric.actual_pseudo_selected_seg_metric hd hΛ H L C Ex r₀ hr₀ hY hCompact hE hEi (sysCast he Hs) (lowCast he Hs Ls) b hneq
    s α hSel R M₀ V hV hSeeds η η h0 h1 hη1 hCost

include hΛ C Ex hr₀ hrPos hEi hV hFr hCompact hE hWt hη1 hηCost hηr hO hSeeds hRef hB1 in
/-- A single physical metric is selected for each exact genuine class.
Its unit path test applies to every occurrence in all measured leaves. -/
theorem actual_measured_selected_metric (s:Seg Hs Ls)(α:A.Arc)(hSel:Pr s=some α):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (A.X α+3)∧
    ∀ℓ:W.Leaf,∀j:Fin ((W.W ℓ).n),Aseg ℓ j=s→
      1≤normalizedLen (hd:=hd) (e:=e₀) (start:=W.start) (g:=W.g) (W:=W.W) ρ ℓ j:=by
  let V:=e₀ (src Hs Ls s)
  obtain ⟨Y,hYV,hCl,_,_⟩:=hRef V
  let S₁:=segCast he Hs Ls s
  have hSel':proj (sysCast he Hs) (lowCast he Hs Ls) H L (pseudo_q H L r₀ (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
      (pseudo_q_proper H L r₀ (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY S₁=some α:=
    (literal_proj_cast hd H L r₀ (E:=E) e₀ Hs Ls he A b hneq hY s).symm.trans hSel
  have hMark:=actual_fine_quotient_marks hd H L Ex r₀ hr₀ hrPos hEi hV hFr e₀ (sysCast he Hs) (lowCast he Hs Ls) b hneq hY S₁ α hSel'
  change (b α).e=some (label e₀ (src (sysCast he Hs) (lowCast he Hs Ls) S₁))∧
    (b α).f=(tgt (sysCast he Hs) (lowCast he Hs Ls) S₁).map (label e₀) at hMark
  have hM0:(b α).e=some (phase (ov Y)):=by
    rw [hMark.1,show src (sysCast he Hs) (lowCast he Hs Ls) S₁=src Hs Ls s from cast_src he Hs Ls s]
    exact congrArg (fun x=>some (phase x)) hYV.symm
  let i:=phase (A.atgt α)
  have hi:(b α).f=some i:=hB1 α
  have hN:O Y∈physicalF (F₀ ⁻¹' O₀.U) (fun j:Fin q₀=>closure (e₀ j).val) (some (src (sysCast he Hs) (lowCast he Hs Ls) S₁)):=by
    rw [show src (sysCast he Hs) (lowCast he Hs Ls) S₁=src Hs Ls s from cast_src he Hs Ls s]
    exact (hO Y).mem_nhdsSet.2 hCl
  let j₀:EndTest A:=⟨(ov V,∅),by simp⟩
  have hSeed:∀z∈O Y∩(F₀ ⁻¹' Y₀),∃u∈S (DM Y).h,(DM Y).P u=z∧(DM Y).T u∈S (L.k (some (phase (ov Y)))):=by
    intro z hz
    obtain ⟨u,hu,hP,hT⟩:=hSeeds Y j₀ z hz
    exact ⟨u,hu,hP,S_mono (min_le_right _ _) hT⟩
  obtain ⟨ρ,hρ,hArea,hTest⟩:=selected_with_named_end O₀ hd C H L Ex r₀ hr₀ hE hEi e₀ Hs Ls he hΛ A b hneq hY hCompact η
    S₁ α hSel' hM0 (DM Y) (O Y) hN hSeed (hηr _) (by rw [hi];exact hηr i) hη1 (hηCost α)
  have hEqArea:A.X α+3=(b α).wid+1:=by rw [hWt];ring
  refine ⟨ρ,hρ,hEqArea.symm ▸ hArea,?_⟩
  intro ℓ j hEq
  let G:RawGap (U:=F₀ ⁻¹' O₀.U) (K:=fun i:Fin q₀=>closure (e₀ i).val) (W.g ℓ) ((W.W ℓ).left j) ((W.W ℓ).right j) (some ((W.W ℓ).src j)) ((W.W ℓ).tgt j):=(W.W ℓ).seg j
  let J₀:=walkSegment Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ j
  have hMk:mk Hs Ls J₀=s:=by
    rw [←hEq]
    change mk Hs Ls (walkSegment Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ j)=mk Hs Ls (walkSegment Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ (ActualPrimitiveWalkBaseData.index e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ (j:ℕ)))
    rw [ActualPrimitiveWalkBaseData.index_eq e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ j.isLt]
  let J₁:=segmentCast he Hs Ls J₀
  have hMk':mk (sysCast he Hs) (lowCast he Hs Ls) J₁=S₁:=by rw [←cast_mk,hMk]
  have hLR:0<(W.W ℓ).left j∧(W.W ℓ).left j<(W.W ℓ).right j∧(W.W ℓ).right j<1:=(W.W ℓ).bounds j
  have hS:=actual_normalized_gap_smooth G hLR.1 hLR.2.1 hLR.2.2 (W.smooth ℓ) (W.smooth_deriv ℓ)
  exact hTest J₁ hMk' (normalizedGap G) (deriv (normalizedGap G)) (fun u=>by
    rw [segment_cast_path];exact normalized_gap_eq G u) hS.1

include hQC hFd C Ex hr₀ hrSmall hrZero hrPos hEi hY hCompact hVreg hFr hB hδ hδH hδE hJ hFar hMiddle hO hSeeds hRef in
/-- Every omitted physical class at one actual source component
passes the same finite selected-support-complement metric test. -/
theorem actual_measured_end_metric (V:M.level N₀)(J₀:Finset A.Arc)(hStart:∀α∈J₀,A.asrc α=ov V):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal
      ((M.actualTower hd).deg d N₀ V*(A.lw (ov V)-(∑α∈J₀,A.X α)+2*#J₀+2))∧
    ∀ℓ:W.Leaf,∀j:Fin ((W.W ℓ).n),e₀ ((W.W ℓ).src j)=V→
      (∀α∈J₀,Pr (Aseg ℓ j)≠some α)→
      1≤normalizedLen (hd:=hd) (e:=e₀) (start:=W.start) (g:=W.g) (W:=W.W) ρ ℓ j:=by
  let j₀:EndTest A:=⟨(ov V,J₀),hStart⟩
  obtain ⟨Y,hYV,hCl,_,hRefM⟩:=hRef V
  let i:=some (phase (ov Y))
  have hi:GeneralMultibrot.ActualPrimitivePseudoAllEndTests.e A j₀=i:=by simp [GeneralMultibrot.ActualPrimitivePseudoAllEndTests.e,i,j₀,hYV]
  obtain ⟨ρ,hρ,hArea,hMetric⟩:=hRefM j₀ rfl
  have hCost:budget A j₀+1=A.lw (ov V)-(∑α∈J₀,A.X α)+2*#J₀+2:=by simp only [budget,j₀];ring
  refine ⟨ρ,hρ,hCost ▸ hArea,?_⟩
  intro ℓ j hj hOmit
  let G:RawGap (U:=F₀ ⁻¹' O₀.U) (K:=fun i:Fin q₀=>closure (e₀ i).val) (W.g ℓ)
      ((W.W ℓ).left j) ((W.W ℓ).right j) (some ((W.W ℓ).src j)) ((W.W ℓ).tgt j):=(W.W ℓ).seg j
  let J₁:=walkSegment Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ j
  let J₂:=segmentCast he Hs Ls J₁
  have hMk:mk Hs Ls J₁=Aseg ℓ j:=by
    change mk Hs Ls (walkSegment Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ j)=mk Hs Ls (walkSegment Hs Ls Es e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ (ActualPrimitiveWalkBaseData.index e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ (j:ℕ)))
    rw [ActualPrimitiveWalkBaseData.index_eq e₀ (primaryIndex (τ:=τ) hd e₀ W.start) W.g W.W ℓ j.isLt]
  have hNo:∀α∈J₀,proj (sysCast he Hs) (lowCast he Hs Ls) H L (pseudo_q H L r₀ (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
    (pseudo_q_proper H L r₀ (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY (mk _ _ J₂)≠some α:=by
    intro α hα
    rw [←cast_mk,hMk,←literal_proj_cast hd H L r₀ (E:=E) e₀ Hs Ls he A b hneq hY]
    exact hOmit α hα
  have hBE:∀α:J₀,(b α.val).e=i:=by
    intro α
    rw [hB,hStart α.val α.property,←hYV]
  have hδε:δ≤ε j₀*h i:=hi ▸ hδE j₀
  have hε:0<ε j₀:=pos_of_mul_pos_left (hδ.trans_le hδε) (H.pos i).le
  have hG0:G.γ 0∈O Y:=hCl (hj ▸ G.start)
  have hG(t:J):G.γ (toClosed t)∈F₀ ⁻¹' Y₀:=by
    have hG':G.γ (toClosed t)∈X₀:=G.inner (toClosed t)
      (fun he=>t.property.1.ne' (congrArg Subtype.val he)) (fun he=>t.property.2.ne (congrArg Subtype.val he))
    exact (show G.γ (toClosed t)∈X₁ from he ▸ hG').1
  have hPath(t:J):(J₂.path t:ℂ)=G.γ (toClosed t):=by rw [segment_cast_path];rfl
  have hEnd:=actual_pseudo_raw_gap_end_witness hd e₀ r₀ hFr G
  have hEnd0:AtEnd (U:=O₀.U) (P:=P) r₀ (F₀ (G.γ 0)) i:=by simpa [i,hj,hYV] using hEnd.1
  have hLR:0<(W.W ℓ).left j∧(W.W ℓ).left j<(W.W ℓ).right j∧(W.W ℓ).right j<1:=(W.W ℓ).bounds j
  have hS:=actual_normalized_gap_smooth G hLR.1 hLR.2.1 hLR.2.2 (W.smooth ℓ) (W.smooth_deriv ℓ)
  exact actual_pseudo_literal_omitted_segment_length hd hQC M.φ0 hFd H L Lsmall r₀ hr₀ hrSmall hrZero hrPos hEi Ex hY hCompact hVreg
    (sysCast he Hs) (lowCast he Hs Ls) b hneq J₀ (DM Y).source.af
    (hY.preimage hFd.continuous) i (((W.W ℓ).tgt j).map (fun k=>phase (ov (e₀ k)))) (DM Y).Td.continuousOn (DM Y).Tm (DM Y).RT (DM Y).comm
    (l j₀) (r j₀) hBE (hJ j₀) hδ (hδH i).2 hδε hε (hFar j₀) hMiddle
    hMetric (hO Y) (hSeeds Y j₀) J₂ hNo G.γ hG0 hG hPath hEnd0 hEnd.2 (normalized_gap_eq G) hS.1 hS.2
end GeneralMultibrot.ActualPrimitivePseudoMeasuredMetrics
