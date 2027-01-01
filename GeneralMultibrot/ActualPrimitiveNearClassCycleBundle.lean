/- All genuine near-class finite corrected-cycle data assembled in
the fixed physical disk of radius eight, with original critical
marks and literal existing linked-center persistence. The width
estimate is intentionally NOT an assumption or conclusion here;
the measured finite-degree geometry must prove it separately. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassCorrectionExistence
public import GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
public import GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
public import GeneralMultibrot.ActualPrimitivePseudoFixedOuterDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassCorrectionExistence
open GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
open GeneralMultibrot.ActualPrimitivePseudoFixedOuterDisk
open GeneralMultibrot.ActualPrimitiveLinkedPaths
namespace GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
set_option maxHeartbeats 4000000

theorem actual_near_class_cycle_bundle {d:ℕ}(hd:2≤d)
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
    {g:ℂ→ℂ}(hConv:TendstoLocallyUniformlyOn
      (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0) (hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
    (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j)):
    ∀b:ℝ,0<b→b≤1/16→∀e:ℝ,0<e→e≤1/4→∀ᶠ j in atTop,
    ∃T:ActualCycle d (p j) (c j) (D j) (Z j) K b e,
      let F:=criticalIter d (c j)∘T.φ
      let A:=(fun z:ℂ=>Z j*z) ''K
      ‖c j‖<4∧(∀i<p j,F^[i] ''A⊆closedBall (0:ℂ) 4)∧T.C⊆closedBall (0:ℂ) 4∧
      F⁻¹'closedBall (0:ℂ) 8⊆ball (0:ℂ) 8∧
      (∀i≤p j,F^[i] 0=criticalOrbit d (c j) i)∧
      (∀i<p j,criticalOrbit d (c j) i∈F^[i] '' A)∧
      criticalOrbit d (c j) (p j)∈A∧Config d (p j) (c j)∧
      (∀ V:Set ℂ,IsOpen V→A⊆V→Linked d (p j) (c j) V (a₀ j)):=by
  have hPpos:∀j,0<p j:=fun j=>by have h:=hp j;omega
  obtain ⟨_,hK1⟩:=actual_normalized_hybrid_critical_value hd hZ hZ0 hK0 hKN hConv hJ hConj
  intro b hb hb16 e he he4
  filter_upwards[actual_near_class_primitive_cycle hd hPpos D hE hVb hVf hZ hZ0
    hK hConn hFull hNon hK0 hN hNc hKN hScale hConv hJ0 hJ hConj b hb e he he4] with j hj
  obtain ⟨T⟩:=hj
  have hAE:(fun z:ℂ=>Z j*z) ''K⊆(D j).E:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hScale j z (hKN hz)
  obtain ⟨hc,hP,hC,hInv⟩:=actual_near_class_fixed_outer_disk hd (hPpos j) (D j) T hK0 hK1 he4 hb16
  obtain ⟨hMark,hMem,hEnd,hCfg⟩:=actual_virtual_cycle_original_marks (hPpos j) (D j) T hK0
  exact ⟨T,hc,hP,hC,hInv,hMark,hMem,hEnd,hCfg,
    actual_virtual_cycle_linked_every_neighborhood hd (hPpos j) (D j) (hE j) (hVb j) (hVf j)
      T hK0 hAE (hLink j)⟩
end GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
