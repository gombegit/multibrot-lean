/- Choose one true spiral free side from a physical old petal
Q sitting inside the old whole bush E, inside the genuine
pruned source tree W of the actual marked return. All local
degree/germ data come from the polynomial component itself. -/
module
public import GeneralMultibrot.ActualDLSpiralFixedPetalSide
public import GeneralMultibrot.ActualDLFixedSewnTargetWaves
@[expose] public section
noncomputable section
open Set Function Topology Filter Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLSewnInverseComponentGerm GeneralMultibrot.ActualDLPrunedSewnRings
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLFixedSewnTargetWaves GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualDLPhysicalSpiralFixedSide
set_option maxHeartbeats 2200000

theorem actual_spiral_fixed_side_from_actual_inverse_petal {d t:ℕ}{hd:2≤d}{c:ℂ}
    {Y Y' K L Q Q' E W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    {e Dmax m:ℕ}(R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQ':IsCompact Q')(hQ'c:IsConnected Q')(hQ'f:IsPreconnected Q'ᶜ)(hQ'n:Q'.Nontrivial)
    (hE:IsCompact E)(hQE:Q⊆E)(hEW:E⊆W)(hWK:W⊆K)(hQ'T:Q'⊆T)(hTL:T⊆L)
    (hW:IsCompact W)(hT:IsCompact T)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈Q')(hComp:Q=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q') x)
    {w:ℂ}(hw:w∈Q')(hwReg:w∉criticalValueSet d c t)
    (hWT:W⊆((criticalIter d c)^[t])⁻¹'T)
    (P:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''W))
    (D₀:RingCoordinates B.D (B.H ''Q'))(D:RingCoordinates B.D (B.H ''T))
    (RP:ReflectedOrdinaryEnd P.theta P.P P.h)(RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S C.h))(Jm:MapsTo J (S C.h) (S P.h))
    (Ji:InjOn J (S C.h))(Je:∀z∈S C.h,P.P (J z)=C.P z)
    (Jp:∀z∈S C.h,J (z+1)=J z+1)(JIm:J '' S C.h=S P.h∩(P.P ⁻¹'(A.H ''W))ᶜ)
    (Ret:ActualWaveReturnCover C D R.G e)
    {M:ℝ}(F:FixedTargetWaves d D₀ D RD₀ M Dmax m)
    {x₀:ℝ}(hOcc:RP.axisPhase x₀∈closure (P.theta '' ((A.H ''W)\(A.H ''E)))):
    ∃i:Fin d,∃a b:ℝ,∃β:ℝ→ℝ,∃j:ℤ,x₀≤a∧a<b∧b≤x₀+1∧
      StrictMonoOn β (Ioo a b)∧
      (∀x∈Ioo a b,Tendsto J (𝓝[S C.h] (β x:ℂ)) (𝓝 (x:ℂ)))∧
      (∀x∈Ioo a b,RP.axisPhase x∉closure (P.theta '' ((A.H ''W)\(A.H ''E))))∧
      ∀z∈Ioo (F.Z.u i) (F.Z.v i),∃u∈Ioo a b,Ret.ν (β u)=z+(j:ℝ):=by
  have hQW:=hQE.trans hEW
  obtain ⟨C₀,⟨R₀⟩⟩:=actual_sewn_ring_coordinates A hQ hQc hQf hQn (hQW.trans hWK)
  obtain ⟨he',X,hX,hKX,hMap,μ,hμc,hμm,hμs,hμp,L',hL⟩:=actual_sewn_inverse_component_global_germ hd A B R
    hQ hQc hQf hQn hQ' hQ'c hQ'f hQ'n (hQW.trans hWK) (hQ'T.trans hTL) hx hComp C₀ D₀ hw hwReg hWT
  have hWCap:A.H ''W⊆A.D:=(image_mono (hWK.trans A.KV)).trans A.HV
  have hTCap:B.H ''T⊆B.D:=(image_mono (hTL.trans B.KV)).trans B.HV
  have hCt:(range F.r).Finite:=finite_range _
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  have hCtn:(range F.r).Nonempty:=range_nonempty _
  have hCtN:∀q∈range F.r,‖q‖=1:=by rintro _ ⟨i,rfl⟩;exact F.rn i
  exact actual_spiral_fixed_side_from_local_petal A.Dopen (hQn.nonempty.image _) (hE.image A.H.continuous)
    (hW.image A.H.continuous) hWCap (image_mono hQE) (image_mono hEW) B.Dopen (hT.image B.H.continuous)
    hTCap (image_mono hQ'T) C₀ P C D₀ D R₀ RP RD₀ Jd Jm Ji Je Jp JIm Ret
    hX hKX he' hμc hμm hμs hμp (fun x=>(hL x).1) (fun x=>(hL x).2) hMap
    hCt hCtn hCtN F.complete F.Jtd F.Jtm F.Jti F.Jte F.Jtp F.JtIm F.s F.so F.sp F.cover F.Z hOcc

end GeneralMultibrot.ActualDLPhysicalSpiralFixedSide
