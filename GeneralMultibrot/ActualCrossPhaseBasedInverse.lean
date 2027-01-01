/- Based inverse across two actual periodic phases of the next
level. The source inflated cap is constructed from the true
global inverse flower, not a selected hypothetical branch.
All grandchild obstacles and the exact original-plane relation
are preserved. -/
module
public import GeneralMultibrot.ActualChosenCrossPhaseFilledPair
public import GeneralMultibrot.ActualNormalizedCrossReturnCover
public import GeneralMultibrot.ActualCrossChildGapMaps
public import GeneralMultibrot.ActualNormalizedParentProjectionGlobalGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.CanonicalHyperbolic GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_cross_phase_based_inverse {d p r:ℕ}(hd:2≤d)(c:ℂ)
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(a:Fin p→ℂ)(ha:∀i,a i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hc:c∈B i₀)(hCycle:∀i j:Fin p,∃!s:Fin p,((σ:Fin p→Fin p)^[s.val]) i=j)
    {V:Set ℂ}(hV:IsOpen V)(hVb:IsBounded V)(hVc:IsPreconnected V)
    (hBV:∀i,B i⊆V)(hBack:(criticalIter d c)⁻¹'V⊆V)
    (t:ℕ)(i:Fin p):
    let i':= ((σ:Fin p→Fin p)^[t]) i
    let F:=((criticalIter d c)^[t])
    let Y:=V\⋃j,B j
    ∀(B₀:FilledEnd Y (B i))(B₁:FilledEnd Y (B i'))
      {b₀ b₁:ℂ}(D₀:DiskCoordinates B₀.D b₀)(D₁:DiskCoordinates B₁.D b₁)
      (T:Fin (p*r)→Set ℂ)(hT:∀i:Fin p,∀j:Fin r,T (childPhase i j)⊆B i)
      (hTc:∀k,IsCompact (T k))(next:Fin r→Fin r)
      (hTF:∀j,MapsTo F (T (childPhase i j)) (T (childPhase i' (next j))))
      (hCV:∀w, F w∈V\⋃k,T k→deriv F w≠0)
      (haF:F (a i)=a i'),
      let X₀:=ball (0:ℂ) 1\⋃j,D₀.ψ '' (B₀.H '' T (childPhase i j))
      let X₁:=ball (0:ℂ) 1\⋃j,D₁.ψ '' (B₁.H '' T (childPhase i' j))
      ∀{p₀ p₁:ℂ→ℂ}(hp₀:Univ X₀ p₀)(hp₁:Univ X₁ p₁)
      (hp₀a:p₀ 0=D₀.ψ (B₀.H (a i)))(hp₁a:p₁ 0=D₁.ψ (B₁.H (a i'))),
      ∃G:ℂ→ℂ,DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧G 0=0∧
        ∀z∈ball (0:ℂ) 1,F (B₀.Q (D₀.φ (p₀ (G z))))=B₁.Q (D₁.φ (p₁ z)):=by
  intro i' F Y B₀ B₁ b₀ b₁ D₀ D₁ T hT hTc next hTF hCV haF X₀ X₁ p₀ p₁ hp₀ hp₁ hp₀a hp₁a
  obtain ⟨A,e,he,⟨R⟩,⟨J⟩,hK⟩:=actual_chosen_cross_phase_filled_pair hd c σ B a ha hBc hBconn hBf hBn hBd hF
    hc hCycle hV hVb hVc hBV hBack t i B₀ B₁
  have haK:=hK (ha i)
  have haD:A.H (a i)∈A.D:=A.CD (A.HC ▸ mem_image_of_mem _ haK)
  obtain ⟨D⟩:=actual_disk_coordinates A.Dopen A.Dsimply A.Dbounded haD
  let g:=D₁.ψ ∘ R.G ∘ D.φ
  let f:=D₀.ψ ∘ J.G ∘ D.φ
  let U:=ball (0:ℂ) 1∩g⁻¹'X₁
  have hDis:Pairwise (Disjoint on B):=fun i j h=>hBd i j h
  have hGlob:=actual_normalized_parent_projection_global_gap B T hT hDis i' B₁ D₁ hBV
  have hX₁c:∀j:Fin r,IsCompact (D₁.ψ '' (B₁.H '' T (childPhase i' j))):=by
    intro j
    have H:IsCompact (B₁.H '' T (childPhase i' j)):= (hTc _).image B₁.H.continuous
    have hD:B₁.H '' T (childPhase i' j)⊆B₁.D:=(image_mono (hT _ _)).trans (B₁.HC.symm ▸ B₁.CD)
    exact H.image_of_continuousOn (D₁.ψd.continuousOn.mono hD)
  have hX₁:IsOpen X₁:=isOpen_ball.sdiff (isCompact_iUnion hX₁c).isClosed
  have hSafe:∀z∈X₁,∀w:ℂ,F w=B₁.Q (D₁.φ z)→deriv F w≠0:=by
    intro z hz w hEq
    exact hCV w (hEq.symm ▸ hGlob hz)
  have C:=actual_normalized_cross_return_cover A B₁ R D D₁ (iterate_holo d c t) hX₁ sdiff_subset hSafe
  have hMap:=actual_cross_child_normalized_gap_maps A B₀ B₁ R J hK
    (fun j=>T (childPhase i j)) (fun j=>T (childPhase i' j)) next (hT i) (hT i') hTF D D₀ D₁
  have haF':F (a i)∈B i':=by rw[haF];exact ha i'
  have hg0:g 0=p₁ 0:=by
    change D₁.ψ (R.G (D.φ 0))=p₁ 0
    rw[D.φ0,actual_marked_return_cap_point A B₁ R haK haF']
    change D₁.ψ (B₁.H (F (a i)))=p₁ 0
    rw[haF,hp₁a]
  have hf0:f 0=p₀ 0:=by
    change D₀.ψ (J.G (D.φ 0))=p₀ 0
    rw[D.φ0,J.phys _ (J.KO (ha i)),hp₀a]
  have h0U:(0:ℂ)∈U:=⟨h00,by change g 0∈X₁;rw[hg0];exact hp₁.maps h00⟩
  obtain ⟨L,G,_,_,_,hGd,hGm,hG0,_,_,hG⟩:=actual_cross_child_inverse_map A B₀ B₁ R J D D₀ D₁ hp₀ hp₁
    C.isOpen inter_subset_left sdiff_subset h0U hg0 hf0 C hMap
  exact ⟨G,hGd,hGm,hG0,hG⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
