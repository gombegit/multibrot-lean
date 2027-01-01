/- Exact primitive-core same-center link on any connected
punctured actual-copy locus using already checked independent-path
closed graph, true primitive phase exclusion, and littleFill geometry.
This avoids the parabolic root completely. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedGraphCoreLink
public import GeneralMultibrot.ActualGRLocalControlledReturn
public import GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
public import GeneralMultibrot.ActualGRStageSemicontinuity
public import GeneralMultibrot.ActualLittleFillProperties
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveClosedGraphCoreLink
open GeneralMultibrot.ActualGRSurvivorClosedGraph GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualGRLocalControlledReturn
namespace GeneralMultibrot.ActualPrimitiveRawFillUpper
set_option maxHeartbeats 3200000
theorem actual_primitive_raw_fill_upper {d p:ℕ}(hd:2≤d)(hp:2≤p)
    {T:Set ℂ}(hTM:T⊆multibrotSet d)
    {A B:ℝ}{Y:T→ℂ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) p∧1<‖cycleMultiplier d c (Y c) p‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c))(hB:∀c:T,B∈landingAngles d hd c (Y c))
    (hU:∀c:T,(c:ℂ)∈gapSector hd c (Y c) A B)
    (hEx:∀(c:T)(j:ℕ),∀α∈landingAngles d hd c (orbitPoint d c (Y c) j),α∉Ioo A B)
    (hAvoid:∀(c:T)(j:ℕ),∀α∈landingAngles d hd c (orbitPoint d c (Y c) j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c (Y c) j)) (gapSector hd c (Y c) A B))
    (R:∀c:T,MarkedReturnData d p c)
    (hDis:∀(c:T)(i:ℕ),i<p→∀j<p,i≠j→Disjoint
      ((criticalIter d c)^[i] ''littleFill (R c).L) ((criticalIter d c)^[j] ''littleFill (R c).L))
    (hEq:∀c:T,littleFill (R c).L={z:ℂ|∀j:ℕ,
      ((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    (c₀:T){O:Set ℂ}(hO:IsOpen O)(hK₀:littleFill (R c₀).L⊆O):
    ∀ᶠ c:T in 𝓝 c₀,littleFill (R c).L⊆O:=by
  let K:T→Set ℂ:=fun c=>littleFill (R c).L
  let Bval:T→Set ℂ:=fun c=>{z|∀j:ℕ,((criticalIter d c)^[p])^[j] z∈closure (narrowPuzzle hd c p A B)}
  have hp₀:0<p:=by omega
  have hG:IsClosed (setOf (fun q : Prod (↥T) ℂ => q.2 ∈ Bval q.1)):=by
    apply isClosed_iff_forall_filter.2
    intro q l hNe hMem hLim
    letI:NeBot l:=hNe
    have hP:Tendsto (Prod.fst : Prod (↥T) ℂ → T) l (𝓝 q.1):=(continuous_fst.tendsto q).mono_left hLim
    have hZ:Tendsto (Prod.snd : Prod (↥T) ℂ → ℂ) l (𝓝 q.2):=(continuous_snd.tendsto q).mono_left hLim
    exact actual_narrow_survivor_closed_graph_independent_path hd hp₀ hTM hAB hB1 hAP hBP hAM hY hA hB q.1
      (hU q.1) (hEx q.1) (hAvoid q.1) hP hZ (Filter.le_principal_iff.1 hMem)
  have hRaw(c:T):K c=(criticalIter d c)⁻¹' Bval c:=by
    rw[show K c=littleFill (R c).L from rfl,hEq c]
    ext z
    change (∀j,((criticalIter d c)^[p*j+1]) z∈_) ↔ (∀j,((criticalIter d c)^[p])^[j] (criticalIter d c z)∈_)
    constructor <;> intro h j
    · simpa only[←iterate_mul,←iterate_succ_apply] using h j
    · simpa only[←iterate_mul,←iterate_succ_apply] using h j
  have hGraph:IsClosed (setOf (fun q : Prod (↥T) ℂ => q.2 ∈ K q.1)):=by
    have hF:Continuous (fun q : Prod (↥T) ℂ => (q.1,criticalIter d q.1 q.2)):=continuous_fst.prodMk
      ((continuous_orbitPoint_joint d 1).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hEqG:(setOf (fun q : Prod (↥T) ℂ => q.2 ∈ K q.1))=(fun q : Prod (↥T) ℂ => (q.1,criticalIter d q.1 q.2))⁻¹'
      (setOf (fun q : Prod (↥T) ℂ => q.2 ∈ Bval q.1)):=by ext q;change q.2∈K q.1↔criticalIter d q.1 q.2∈Bval q.1;rw[hRaw];rfl
    rw[hEqG]
    exact hG.preimage hF
  have hBound(c:T):K c⊆closedBall (0:ℂ) 3:=by
    have hKF:K c⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hp₀ (R c).L
      (mem_littleCycle.2 ⟨0,hp₀,z,hz,by simp⟩)
    have hcn:‖(c:ℂ)‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd (hTM c.2))
    exact hKF.trans ((filledJuliaSet_subset_closedBall hd c).trans (closedBall_subset_closedBall (by linarith)))
  have hUpper:=actual_compact_graph_image_upper
    (F:=fun q : Prod (↥T) ℂ => q.2) continuous_snd hGraph hBound hO c₀
    (by simpa only[image_id'] using hK₀)
  filter_upwards[hUpper] with c hc
  simpa only[image_id'] using hc

end GeneralMultibrot.ActualPrimitiveRawFillUpper
