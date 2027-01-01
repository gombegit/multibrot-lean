/-
Actual H4 signed spiral prior registry: a single genuinely
calibrated physical free side and the true selected H4 completed
paths suffice. The same inflated-bush return mark and its exact
reference old attachment determine the integer translate for
each path, before transfer to the actual full pruned-tree
return. No per-curve side-selection or width premise.
-/
module
public import GeneralMultibrot.ActualDLSpiralIntermediateCorridor
public import GeneralMultibrot.ActualDLSpiralBudgetedRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLWaveArcAssembly
namespace GeneralMultibrot.ActualDLPhysicalSpiralRegistry
set_option maxHeartbeats 2200000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_physical_spiral_registry {r:ℝ}{q₀ f₀:ℂ→ℂ}{U K E T V Q V' Q':Set ℂ}
    (L:MarkedInitialLift r q₀ f₀ U)(hU:IsOpen U)(hUc:IsCompact (closure U))
    (hK:IsCompact K)(hKU:K⊆U)(hEc:IsCompact E)(hTc:IsCompact T)(hTU:T⊆U)(hKE:K⊆E)(hET:E⊆T)
    (A:RingCoordinates U K)(A':RingCoordinates U E)(B:RingCoordinates U T)
    (C:RingCoordinates V Q)(C':RingCoordinates V' Q')
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S A'.h))(J₀m:MapsTo J₀ (S A'.h) (S A.h))
    (J₀i:InjOn J₀ (S A'.h))(J₀e:∀z∈S A'.h,A.P (J₀ z)=A'.P z)
    (J₀p:∀z∈S A'.h,J₀ (z+1)=J₀ z+1)(J₀Im:J₀ '' S A'.h=S A.h∩(A.P ⁻¹'E)ᶜ)
    (hTop₀:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S A'.h, A'.h - δ < z.im → r < (J₀ z).im)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (Jp:∀z∈S B.h,J (z+1)=J z+1)(JIm:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀ r ∈ Ioo (0:ℝ) A.h, ∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {f f':ℂ→ℂ}{D D' Dmax m:ℕ}(hD:0<D)(hD':2≤D')(hDs:(D:ℝ)≤2^m)
    (R:ActualWaveReturnCover B C f D)(R':ActualWaveReturnCover A' C' f' D')
    {u v a c a₀:ℝ}{b:ℝ→ℝ}(huv:u<v)(hac:a<c)(ha:a₀≤a)(hc:c≤a₀+1)
    (hb:StrictMonoOn b (Ioo a c))
    (hBack:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (j:ℤ)(hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ))
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {g₀ γ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S A'.h∧g₀ t=J₀ (γ₀ t))
    (hC₀:ContactWitness A.h A'.h J₀ a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    {M Emax:ℝ}(hM:0≤M)(hE:0≤Emax)(hA:A.h⁻¹≤Emax*M)(H:TargetSideWave C.h u v M Dmax m)
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L K∪completePrefixFamily L K)
    (hH4:∀γ∈selectedCompletePrefixSourceFamily L K Γ,
      ∃P:SpiralCompletedPrefix (T:=E) A RA γ,∃g₁ γ₁:ℝ→ℂ,∃η:ℝ,
        ContinuousOn g₁ (Icc 0 1)∧(∀t∈Ipar,γ₁ t∈S A'.h∧g₁ t=J₀ (γ₁ t))∧
        ContactWitness A.h A'.h J₀ P.y (g₁ 0)∧Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
        ((17<P.x-a₀∧R'.ν η-R'.ν η₀≤P.x-a₀+1)∨
          (P.x-a₀< -17∧P.x-a₀-1≤R'.ν η-R'.ν η₀))):
    ∃(A₁:Fin D→Set (Curve Ipar ℂ))(C₁:Set (Curve Ipar ℂ)),
      (∀i,width volume (A₁ i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C₁≤ENNReal.ofReal (Emax*(M+1))∧
      ∀γ∈Γ,∃δ∈C₁∪⋃i,A₁ i,Subcurve γ δ:=by
  apply actual_selected_spiral_prefix_registry_budgeted L hUc hK hKU hTc A B C RA RB Jd Jm Ji Je JIm hTop hRegions
    hD hDs R huv hM hE hA H Γ hΓ
  intro γ hγ
  obtain ⟨P,g₁,γ₁,η,hgc,hg,hC,hη,hSp⟩:=hH4 γ hγ
  exact actual_spiral_corridor_through_inflated_bush hU hK hEc hTU hKE hET A A' B C C' RA
    J₀d J₀m J₀i J₀e J₀p J₀Im hTop₀ Jp hD' R R' hac ha hc hb hBack hFree j hCal hRegions
    P gc₀ hgc hg₀ hg hC₀ hC hη₀ hη hSp

end GeneralMultibrot.ActualDLPhysicalSpiralRegistry
