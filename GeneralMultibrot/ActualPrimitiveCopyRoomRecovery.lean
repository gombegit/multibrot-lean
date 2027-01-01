/- Source-only stronger actual near-class sequence recovery consumer, retaining literal inner and target room for fixed hybrid charts. The measured width
premise is on the literal complete canonical diagram of the
corrected real finite-horizon map. Every other input concerns the
given original returns or the actual normalized boundary hybrid
limit. The source does not assume connected original approximants
and does not straighten the globally repeatedly corrected map. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformCorrectedCycleMeasuredHeight
public import GeneralMultibrot.ActualPrimitiveCappedRoomSample
public import GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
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
open GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
open GeneralMultibrot.ActualPrimitiveCappedRoomSample
open GeneralMultibrot.ActualPrimitiveUniformCorrectedCycleMeasuredHeight
open GeneralMultibrot.ActualPrimitivePseudoPreparedFromActualLinked
open GeneralMultibrot.ActualPrimitivePseudoCompleteDiagramJointRows
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
namespace GeneralMultibrot.ActualPrimitiveCopyRoomRecovery
set_option maxHeartbeats 5000000

theorem actual_uniform_copy_room_recovery_constants {d:ℕ}(hd:2≤d)
    {D₀:ℝ}(hD₀:0<D₀):
    ∃δ b₀ B ρ r C:ℝ,0<δ∧0<C∧0<b₀∧0<B∧ρ<1∧r<1∧
    ∀    {p:ℕ→ℕ}(hp:∀j,2≤p j){c Z a₀:ℕ→ℂ}
    (D:∀j,AdmissibleSource d (p j) (c j))
    (hE:∀j,(D j).E=connectedComponentIn
      (((criticalIter d (c j))^[p j])⁻¹' (D j).V) 0)
    (hVb:∀j,IsBounded (D j).V) (hVf:∀j,IsPreconnected (D j).Vᶜ)
    (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0) (hZ0:∀j,Z j≠0)
    {K N:Set ℂ}(hDiam:Metric.diam K=D₀)(hK:IsCompact K) (hConn:IsPreconnected K)
    (hFull:IsPreconnected Kᶜ) (hNon:K.Nontrivial) (hK0:0∈K)
    (hN:IsOpen N) (hNc:IsPreconnected N) (hKN:K⊆N)
    (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
    {g:ℂ→ℂ}(hg:ContinuousOn g N)
    (hConv:TendstoLocallyUniformlyOn
      (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0) (hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
    (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=p j) hd (a₀ j))),
      (∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b₀ B ρ r,
        S.source.V⊆ball (0:ℂ) 8∧
        (∀z∈(fun x:ℂ=>Z j*x) ''K,
          ball z (δ*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
        Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K))∧
      ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
        K⊆L.U∧K⊆L.source.φ ''closedBall (0:ℂ) r∧
        fill L=K∧EqOn P g (L.U∩N):=by
  classical
  obtain ⟨ν,hν,hWidth⟩:=actual_uniform_corrected_cycle_measured_height_eight d hd
  obtain ⟨b,e,b₀,B,ρ,r,C,hC,hb,hb16,he,heCap,hb₀,hB,hρ,hρ1,hr,hr1,hSample⟩:=
    actual_capped_room_sample_from_corrected_measured_height hd hν hD₀
  refine ⟨b,b₀,B,ρ,r,C,hb,hC,hb₀,hB,hρ1,hr1,?_⟩
  intro p hp c Z a₀ D hE hVb hVf hZ hZ0 K N hDiam hK hConn hFull hNon hK0 hN hNc hKN hScale g hg hConv a J hJ0 hJ hConj hLink hCopy
  obtain ⟨_,hK1⟩:=actual_normalized_hybrid_critical_value hd hZ hZ0 hK0 hKN hConv hJ hConj
  have he4:e≤1/4:=(heCap.trans (min_le_left _ _)).trans (by norm_num)
  have hCycles:=actual_near_class_cycle_bundle hd hp D hE hVb hVf hZ hZ0
    hK hConn hFull hNon hK0 hN hNc hKN hScale hConv hJ0 hJ hConj hLink b hb hb16 e he he4
  have hSamples:∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b₀ B ρ r,
      S.source.V⊆ball (0:ℂ) 8∧
      (∀z∈(fun x:ℂ=>Z j*x) ''K,ball z (b*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
      Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K):=by
    filter_upwards[hCycles,hCopy] with j hj hCopyj
    obtain ⟨Copy⟩:=hCopyj
    obtain ⟨T,hc,hP,hC,hInv,hMark,hMem,hEnd,hCfg,hLinked⟩:=hj
    letI:NeZero (p j):=⟨by have:=hp j;omega⟩
    let F:=criticalIter d (c j)∘T.φ
    let A:=(fun z:ℂ=>Z j*z) ''K
    let Kᵢ:=fun i:Fin (p j)=>F^[i.val] ''A
    let O:=ball (0:ℂ) 8
    have hA0:(0:ℂ)∈A:=⟨0,hK0,by simp⟩
    have hKO:∀i:Fin (p j),Kᵢ i⊆O:=fun i=>(hP i.val i.isLt).trans (closedBall_subset_ball (by norm_num))
    have hPre:F⁻¹'O⊆O:=(preimage_mono ball_subset_closedBall).trans hInv
    obtain ⟨P,h,H,φ',θ,E',B',Ex,hAllFull,hHeight⟩:=
      hWidth (hp j) (D j) T hA0 hLinked Copy he.le heCap
        (fun i=>hP i.val i.isLt) hC hPre
    exact hSample (hp j) (hZ0 j) hK hConn hK0 hK1 hDiam (D j) T hKO hPre (hZ j) hLinked H
      hHeight E' B' hAllFull
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have hl:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  have hPlain:∀ᶠ j in atTop,Nonempty (Sample d (p j) (c j) (Z j) (a₀ j) K b₀ B ρ r):=
    hSamples.mono fun _ hj=>let ⟨S,_⟩:=hj;⟨S⟩
  exact ⟨hSamples,
    actual_recovered_samples_limit l hd hb₀ hρ1 hr1 (hPlain.filter_mono hl) hN hg hKN
      (by
        intro u hu x hx
        obtain ⟨t,ht,he⟩ := hConv u hu x hx
        exact ⟨t,ht,he.filter_mono hl⟩) hK hConn hFull hNon hK0 hJ0 hJ hConj⟩

theorem actual_near_class_sequence_room_recovery_from_copy {d:ℕ}(hd:2≤d)
    {p:ℕ→ℕ}(hp:∀j,2≤p j){c Z a₀:ℕ→ℂ}
    (D:∀j,AdmissibleSource d (p j) (c j))
    (hE:∀j,(D j).E=connectedComponentIn
      (((criticalIter d (c j))^[p j])⁻¹' (D j).V) 0)
    (hVb:∀j,IsBounded (D j).V) (hVf:∀j,IsPreconnected (D j).Vᶜ)
    (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0) (hZ0:∀j,Z j≠0)
    {K N:Set ℂ}(hK:IsCompact K) (hConn:IsPreconnected K)
    (hFull:IsPreconnected Kᶜ) (hNon:K.Nontrivial) (hK0:0∈K)
    (hN:IsOpen N) (hNc:IsPreconnected N) (hKN:K⊆N)
    (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
    {g:ℂ→ℂ}(hg:ContinuousOn g N)
    (hConv:TendstoLocallyUniformlyOn
      (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0) (hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
    (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=p j) hd (a₀ j))):
    ∃δ b B ρ r C:ℝ,0<δ∧0<C∧0<b∧0<B∧ρ<1∧r<1∧
      (∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r,
        S.source.V⊆ball (0:ℂ) 8∧
        (∀z∈(fun x:ℂ=>Z j*x) ''K,
          ball z (δ*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
        Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K))∧
      ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
        K⊆L.U∧K⊆L.source.φ ''closedBall (0:ℂ) r∧
        fill L=K∧EqOn P g (L.U∩N) :=by
  have hDiam:0<Metric.diam K:=Metric.diam_pos hNon hK.isBounded
  obtain ⟨δ,b,B,ρ,r,C,hδ,hC,hb,hB,hρ,hr,hRoom⟩:=
    actual_uniform_copy_room_recovery_constants hd hDiam
  exact ⟨δ,b,B,ρ,r,C,hδ,hC,hb,hB,hρ,hr,
    hRoom hp D hE hVb hVf hZ hZ0 rfl hK hConn hFull hNon hK0 hN hNc hKN hScale hg hConv
      hJ0 hJ hConj hLink hCopy⟩

end GeneralMultibrot.ActualPrimitiveCopyRoomRecovery
