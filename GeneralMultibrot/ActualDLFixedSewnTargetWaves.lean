/- Actual target waves on a previously fixed whole pruned target
ring, automatically constructing the entire selected twice-return
pruned source. The same target ring and finite side list are then
used by ALL inverse-petal obstacle registries at other times. -/
module
public import GeneralMultibrot.ActualDLPrunedSewnRings
public import GeneralMultibrot.ActualDLSewnPeriodicTargetWaves
public import GeneralMultibrot.ActualDLSewnObstacleFromPhysical
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDLSewnPeriodicTargetWaves GeneralMultibrot.ActualDLSewnObstacleFromPhysical
open GeneralMultibrot.ActualDLPrunedSewnRings GeneralMultibrot.ActualDLPrunedInverseConnected
open GeneralMultibrot.ActualDLFilledPrunedTreeCover GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLInverseFiniteSideMarks
open GeneralMultibrot.ActualDLPeriodicPetalLocalReturn GeneralMultibrot.ActualDLPhysicalFatComponents
namespace GeneralMultibrot.ActualDLFixedSewnTargetWaves
set_option maxHeartbeats 2400000

/-- Fixed true marked wave target. No free source choice or
reselection of target side coordinates in this record. -/
structure FixedTargetWaves {V Q T:Set ℂ}(d:ℕ)(D₀:RingCoordinates V Q)(D:RingCoordinates V T)
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)(M:ℝ)(Dmax m:ℕ) where
  r:Fin d→ℂ
  ri:Injective r
  rn:∀j,‖r j‖=1
  complete:∀q∈closure (D₀.theta ''(T\Q)),‖q‖=1→q∈range r
  Jt:ℂ→ℂ
  Jtd:DifferentiableOn ℂ Jt (S D.h)
  Jtm:MapsTo Jt (S D.h) (S D₀.h)
  Jti:InjOn Jt (S D.h)
  Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z
  Jtp:∀z∈S D.h,Jt (z+1)=Jt z+1
  JtIm:Jt '' S D.h=S D₀.h∩(D₀.P⁻¹'T)ᶜ
  s:ℕ→ℝ
  Z:TargetFreeSideList D₀ D Jt (n:=d) s
  so:∀i<d,s i<s (i+1)
  sp:s d=s 0+1
  cover:∀x:ℝ,RD₀.axisPhase x∈range r↔∃i:Fin d,∃l:ℤ,x=s i+l
  waves:∀i:Fin d,TargetSideWave D.h (Z.u i) (Z.v i) M Dmax m

/-- Entire selected pruned source annular ring on a FIXED target
ring. This is the shared source chart used by each fat or thin
obstacle registry at the chosen whole marked return time. -/
theorem actual_pruned_source_ring_fixed_target {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)(he:0<e)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hRet:L∩criticalValueSet d c t⊆T)
    (D:RingCoordinates B.D (B.H ''T)):
    let F:=(criticalIter d c)^[t]
    let W:=K∩F⁻¹'T
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧F ''W=T∧
    (∀z∈W,W=connectedComponentIn (F⁻¹'T) z)∧
    ∃C:RingCoordinates A.D (A.H ''W),
      Nonempty (ReflectedOrdinaryEnd C.theta C.P C.h)∧Nonempty (ActualWaveReturnCover C D R.G e):=by
  obtain ⟨hWC,hWc,hWf,hWn,hWF,hWcomp⟩:=actual_pruned_inverse_connected hd hL hLc hLf hLn hT hTc hTf hTn hTL hRet hx hK
  obtain ⟨C,RC⟩:=actual_sewn_ring_coordinates A hWC hWc hWf hWn inter_subset_left
  exact ⟨hWC,hWc,hWf,hWn,hWF,hWcomp,C,RC,
    actual_filled_pruned_tree_return_cover hd A B R he rfl hWC hTL hT hCV hRet C D⟩

theorem actual_cast_marked_return_projection {Y Y' K L:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    {F F':ℂ→ℂ}{e:ℕ}(h:F=F')(R:MarkedReturn A B F e):
    (show MarkedReturn A B F' e from h ▸ R).G=R.G:=by cases h;rfl

/-- Actual all-target-side periodic wave record for the fixed
target whole ring and periodic petal ring. The whole selected
twice-return source tree and all source rings are derived, rather
than stipulated. The reduced degree of the marked return is the
only outer degree input. -/
theorem actual_fixed_periodic_target_waves {d n:ℕ}{hd:2≤d}{c y:ℂ}{a b:ℝ}
    (hc:c∈multibrotSet d)(P:MarkedReturnData d n c)
    (G:Level (n:=n) hd c y a b (criticalIter d c ''littleFill P.L))
    (hY:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle a)^(d^n)=phaseAngle a)(i:Fin n)
    {Y Y' K L Q T:Set ℂ}(hQ:Q=(criticalIter d c)^[i.val+1] ''littleFill P.L)
    (A:FilledEnd Y K)(B:FilledEnd Y' L)(I:NestedInclusion A B)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hQT:Q⊆T)(hTK:T⊆K)(hTL:T⊆L)(hTA:Attached hd c T)
    (hN:Q.Nontrivial)(hTG:T⊆filledJuliaSet d c)
    (hStrip:T∩G.W i⊆(criticalIter d c)^[i.val] ''(criticalIter d c ''littleFill P.L))
    (hInv:MapsTo ((criticalIter d c)^[n]) T T)
    {x:ℂ}(hx:(criticalIter d c)^[n*2] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[n*2])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c (n*2)))(hRet:L∩criticalValueSet d c (n*2)⊆T)
    (D₀:RingCoordinates B.D (B.H ''Q))(D:RingCoordinates B.D (B.H ''T))
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {e Dmax m:ℕ}(he:0<e)(heDy:(e:ℝ)≤2^m)(heM:e≤Dmax)
    (R:MarkedReturn A B ((criticalIter d c)^[n*2]) e)
    {M:ℝ}(hM:0≤M)(hC:D.h⁻¹≤M):
    Nonempty (FixedTargetWaves d D₀ D RD₀ M Dmax m):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let W:=K∩((criticalIter d c)^[n*2])⁻¹'T
  obtain ⟨hWC,hWc,hWf,hWn,hWF,hWcomp,C,⟨RC⟩,⟨Ret⟩⟩:=actual_pruned_source_ring_fixed_target hd A B R he
    hL hLc hLf hLn hT hTc hTf hTn hTL hx hK hCV hRet D
  have hTW:T⊆W:=fun z hz=>⟨hTK hz,by change (criticalIter d c)^[n*2] z∈T;rw[iterate_mul];exact hInv.iterate 2 hz⟩
  have hFW:MapsTo (F^[2]) W T:=by rw[←iterate_mul];exact inter_subset_right
  have hWG:W⊆filledJuliaSet d c:=by
    have hh:W⊆((criticalIter d c)^[n*2])⁻¹'filledJuliaSet d c:=inter_subset_right.trans (preimage_mono hTG)
    rwa[iterate_filled_preimage hd c] at hh
  have hQK:Q⊆K:=hQT.trans hTK
  obtain ⟨_,hQC,hQc,hQf,_,_,_⟩:=actual_periodic_petal_degree_collar P G hY i
    A.Vjordan.isOpen A.Vjordan.isOpen (hQ ▸ hN) (hQ ▸ (hQK.trans A.KV)) (hQ ▸ (hQK.trans A.KV))
  obtain ⟨A₀,⟨RA⟩⟩:=actual_sewn_ring_coordinates A (hQ.symm ▸ hQC) (hQ.symm ▸ hQc) (hQ.symm ▸ hQf) hN hQK
  obtain ⟨B₀,⟨RB⟩⟩:=actual_sewn_ring_coordinates A hT hTc hTf hTn hTK
  have hIter:(criticalIter d c)^[n*2]=F^[2]:=iterate_mul _ _ _
  let R':MarkedReturn A B (F^[2]) e:=hIter ▸ R
  have hR'G:R'.G=R.G:=actual_cast_marked_return_projection A B hIter R
  let Ret':ActualWaveReturnCover C D R'.G e:=hR'G.symm ▸ Ret
  obtain ⟨r,ri,rn,hRC,Jt,Jtd,Jtm,Jti,Jte,Jtp,JtIm,s,Z,hs,hsp,hCover,hWaves⟩:=
    actual_sewn_periodic_petal_target_waves hc P G hY hAP i hQ A B I hT hWC hWc.isPreconnected hQT hTW
      inter_subset_left hTL hTA hN hWG hStrip hFW A₀ B₀ C D₀ D RA RB RC RD₀ he heDy heM R' Ret' hM hC
  exact ⟨⟨r,ri,rn,hRC,Jt,Jtd,Jtm,Jti,Jte,Jtp,JtIm,s,Z,hs,hsp,hCover,hWaves⟩⟩

end GeneralMultibrot.ActualDLFixedSewnTargetWaves
