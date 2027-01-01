/- Source-only stronger actual near-class sequence recovery consumer, retaining literal inner and target room for fixed hybrid charts. The measured width
premise is on the literal complete canonical diagram of the
corrected real finite-horizon map. Every other input concerns the
given original returns or the actual normalized boundary hybrid
limit. The source does not assume connected original approximants
and does not straighten the globally repeatedly corrected map. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformCorrectedCycleMeasuredHeight
public import GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyMeasuredRoom
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
public import GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
public import GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical BigOperators
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
open GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyMeasuredRoom
open GeneralMultibrot.ActualPrimitiveUniformCorrectedCycleMeasuredHeight
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
open GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyNearClassRoom
set_option maxHeartbeats 5000000

/-- The recovered central room and outer target cap are selected
once from the degree-only corrected height alone, BEFORE the normalized
compact model K. All subsequent parameter sequences,
absolute periods, selected admissible sources and model chart
neighborhoods are universally quantified AFTER these constants. -/
theorem actual_degree_only_copy_near_class_room {d:ℕ}(hd:2≤d)
    : ∃b C:ℝ,0<b∧0<C∧
      ∀{K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
      (hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)(hK0:0∈K)
      {p:ℕ→ℕ}(hp:∀j,2≤p j){c Z a₀:ℕ→ℂ}
      (D:∀j,AdmissibleSource d (p j) (c j))
      (hE:∀j,(D j).E=connectedComponentIn (((criticalIter d (c j))^[p j])⁻¹'(D j).V) 0)
      (hVb:∀j,IsBounded (D j).V)(hVf:∀j,IsPreconnected (D j).Vᶜ)
      (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0)(hZ0:∀j,Z j≠0)
      {N:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)(hKN:K⊆N)
      (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
      {g:ℂ→ℂ}(hg:ContinuousOn g N)
      (hConv:TendstoLocallyUniformlyOn
        (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
      {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
      (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
      (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j))
      (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=p j) hd (a₀ j))),
      ∀ᶠ j in atTop,∃b₀ B ρ r:ℝ,0<b₀∧0<B∧0<ρ∧ρ<1∧0<r∧r<1∧
      ∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b₀ B ρ r,
        S.source.V⊆ball (0:ℂ) 8∧
        (∀z∈(fun x:ℂ=>Z j*x) ''K,
          ball z (b*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
        (∀z∈closure S.source.E,
          ball z (b*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.V)∧
        Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K):=by
  classical
  obtain ⟨ν,hν,hWidth⟩:=actual_uniform_corrected_cycle_measured_height d hd
  obtain ⟨b,e,C,hC,hb,hb16,he,heCap,hSample⟩:=
    actual_degree_only_copy_room_from_corrected_measured_height hd hν
  refine ⟨b,C,hb,hC,?_⟩
  intro K hK hConn hFull hNon hK0 p hp c Z a₀ D hE hVb hVf hZ hZ0 N hN hNc hKN hScale g hg hConv a J hJ0 hJ hConj hLink hCopy
  obtain ⟨_,hK1⟩:=actual_normalized_hybrid_critical_value hd hZ hZ0 hK0 hKN hConv hJ hConj
  have he4:e≤1/4:=(heCap.trans (min_le_left _ _)).trans (by norm_num)
  have hCycles:=actual_near_class_cycle_bundle hd hp D hE hVb hVf hZ hZ0
    hK hConn hFull hNon hK0 hN hNc hKN hScale hConv hJ0 hJ hConj hLink b hb hb16 e he he4
  filter_upwards[hCycles,hCopy] with j hj hCopyj
  obtain ⟨Copy⟩:=hCopyj
  obtain ⟨T,hc,hP,hC,hInv,hMark,hMem,hEnd,hCfg,hLinked⟩:=hj
  letI:NeZero (p j):=⟨by have:=hp j;omega⟩
  let F:=criticalIter d (c j)∘T.φ
  let A:=(fun z:ℂ=>Z j*z) ''K
  let Kᵢ:=fun i:Fin (p j)=>F^[i.val] ''A
  let O:=ball (0:ℂ) 8
  have hA0:(0:ℂ)∈A:=⟨0,hK0,by simp⟩
  obtain ⟨M⟩:=actual_pseudo_cycle_mark_data hd (hp j) T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val)
    (fun i=>T.phaseFull i.val i.isLt) (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j hij=>T.phaseDisjoint i.val i.isLt j.val j.isLt (fun h=>hij (Fin.ext h)))
    T.returnEq T.complete
  obtain ⟨β,hβ⟩:=qc_smallPerturbation T.smooth (fun z=>(T.derivative z).trans he4)
  have hQC:IsQCAnalytic T.φ β:=by
    convert hβ using 1
    funext z;exact T.eq z
  have hKO:∀i:Fin (p j),Kᵢ i⊆O:=fun i=>(hP i.val i.isLt).trans (closedBall_subset_ball (by norm_num))
  have hPre:F⁻¹'O⊆O:=(preimage_mono ball_subset_closedBall).trans hInv
  have hAllFull:IsPreconnected (⋃i:Fin (p j),Kᵢ i)ᶜ:=by
    let Lall:PhysicalHoles (univ:Set ℂ) Kᵢ:=⟨hp j,isOpen_univ,M.compact,fun _=>subset_univ _,fun i n h=>M.disjoint h⟩
    have heq:(⋃i,Kᵢ i)ᶜ=physicalDomain univ Kᵢ:=by ext z;simp[physicalDomain]
    rw[heq]
    exact physical_domain_preconnected Lall (convex_univ.isSimplyConnected univ_nonempty) M.connected M.full M.nontriv
  have hDiag:=hWidth (hp j) (D j) T hA0 hLinked Copy he.le heCap 4 (by norm_num)
      (fun i=>hP i.val i.isLt) hC (by rw [show (2:ℝ)*4=8 by norm_num];exact hPre)
  rw [show (2:ℝ)*4=8 by norm_num] at hDiag
  obtain ⟨P,h,H,φ',θ,E',B',Ex,_,hHeight0⟩:=hDiag
  have hpj:=hp j
  have hpz:phase (0:ZMod (p j))=(⟨0,by omega⟩:Fin (p j)):=by
    apply Fin.ext
    rw[phase_val,ZMod.val_zero]
  have hHeight:ν≤h (some ⟨0,by omega⟩):=by simpa only[hpz] using hHeight0
  exact hSample (hp j) (hZ0 j) hK hConn hK0 hK1 (D j) T hKO hPre (hZ j) hLinked H
    hHeight E' B' hAllFull

end GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyNearClassRoom
