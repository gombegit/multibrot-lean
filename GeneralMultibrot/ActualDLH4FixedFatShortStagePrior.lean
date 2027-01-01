/- Actual short-depth H4 prior registry within the same original
phase cap. Every geometric input (pruned target, full inverse
petal, target waves, physical occupied/free sides) is selected
from the fixed Fat packet and literal measured native contact
family, not stipulated as a width hypothesis. -/
module
public import GeneralMultibrot.ActualDLH4DirectFullSpiralPriorRegistry
public import GeneralMultibrot.ActualDLH4FatShortInversePetal
public import GeneralMultibrot.ActualDLH4FatSelectedAttachmentRegions
public import GeneralMultibrot.ActualDLH4FatModelFullInverse
public import GeneralMultibrot.ActualDLH4FixedFatTargetWaves
public import GeneralMultibrot.ActualDLOriginalPrunedTargetPacket
@[expose] public section
open Set Function Filter Topology Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLPhysicalMarkContext
noncomputable section
open GeneralMultibrot.ActualDLPhysicalSide (sideConstant)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
open GeneralMultibrot.PolynomialCovering (criticalValueSet)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_fixed_fat_short_stage_prior
    {d base b:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (hParent:actualFlower Gn.R.L k⊆actualFlower Gp.R.L i)
    {K Ephys:Set ℂ}{x y:ℂ}
    (hK:K=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)])⁻¹'actualFlower Gp.R.L i) x)
    (hx:((criticalIter d c)^[towerPeriod base T.q (j+2)]) x∈actualFlower Gp.R.L i)
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)])⁻¹'actualFlower Gn.R.L k) y)
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (hBase:actualFlower Gn.R.L k⊆Ephys)(hEK:Ephys⊆K)
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base T.q (j+2)])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    (Ret:MarkedReturn A₀ Bprev ((criticalIter d c)^[towerPeriod base T.q (j+2)]) (d^(T.q (j+1))))
    {Dmax m:ℕ}(heM:d^(T.q (j+1))≤Dmax)(heDy:((d^(T.q (j+1)):ℕ):ℝ)≤2^m)
    (hWaveM:d^(2*(T.q (j+1)*T.q (j+2)))≤Dmax)
    (hWaveDy:((d^(2*(T.q (j+1)*T.q (j+2))):ℕ):ℝ)≤2^m)
    {M:ℝ}(hM:0≤M)(hReservoir:Bprev.h⁻¹≤M)
    (Aold:RingCoordinates A₀.D (A₀.H ''actualFlower Gn.R.L k))
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (N:NativeReturnData (d:=d) (t:=towerPeriod base T.q (j+2)) (e:=d) (c:=c) A₀ Anew Aold)
    {J₀:ℂ→ℂ}(J₀d:DifferentiableOn ℂ J₀ (S Anew.h))(J₀m:MapsTo J₀ (S Anew.h) (S Aold.h))
    (J₀i:InjOn J₀ (S Anew.h))(J₀e:∀z∈S Anew.h,Aold.P (J₀ z)=Anew.P z)
    (J₀p:∀z∈S Anew.h,J₀ (z+1)=J₀ z+1)
    (J₀Im:J₀ '' S Anew.h=S Aold.h∩(Aold.P ⁻¹'(A₀.H ''Ephys))ᶜ)
    {a₀:ℝ}{w₀:ℂ}(hOcc:MixedContactLabel (T:=A₀.H ''Ephys) Aold RA a₀ w₀)(hw₀:w₀∈S Aold.h)
    {g₀ γ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,γ₀ t∈S Anew.h∧g₀ t=J₀ (γ₀ t))
    (hC₀:ContactWitness Aold.h Anew.h J₀ a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto γ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    (Γ:Set (Curve Ipar ℂ))
    (hH4:∀γ∈Γ,
      ∃P:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold RA γ,∃g₁ γ₁:ℝ→ℂ,∃η:ℝ,
        ContinuousOn g₁ (Icc 0 1)∧(∀t∈Ipar,γ₁ t∈S Anew.h∧g₁ t=J₀ (γ₁ t))∧
        ContactWitness Aold.h Anew.h J₀ P.y (g₁ 0)∧Tendsto γ₁ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
        ((17<P.x-a₀∧N.ν η-N.ν η₀≤P.x-a₀+1)∨
          (P.x-a₀< -17∧P.x-a₀-1≤N.ν η-N.ν η₀))):
    ∃(A₁:Fin (d^(T.q (j+1)))→Set (Curve Ipar ℂ)),
      (∀i,SmoothFamilyIn A₀.D (A₁ i))∧
      (∀i,width volume (A₁ i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      ∀γ∈Γ,∃δ∈⋃i,A₁ i,Subcurve γ δ:=by
  classical
  let p:=towerPeriod base T.q (j+2)
  let e:=d^(T.q (j+1))
  let B:=actualFlower Gn.R.L k
  let L:=actualFlower Gp.R.L i
  let f:=criticalIter d c
  have he:0<e:=by dsimp[e];positivity
  obtain ⟨Tr⟩:=actual_original_pruned_targets Gp Gn Ga F hED hc k i hParent
  obtain ⟨D,D₀,RD₀,hD,⟨FW⟩⟩:=actual_H4_fixed_fat_target_waves Gp Gn Ga F k i Tr hc.1 1
    Bprev hWaveM hWaveDy hM hReservoir
  obtain ⟨hQc,hQp,hQf,hQn,hQ'c,hQ'p,hQ'f,hQ'n,hQB,hQ'B,z,hz,hzF,hComp,w,hw,hwReg⟩:=
    actual_H4_fat_short_inverse_petal F k
  have hKG:K⊆filledJuliaSet d c:=by
    have hSub:K⊆(f^[p])⁻¹'filledJuliaSet d c:=fun z hz=>
      Gp.global i (connectedComponentIn_subset ((f^[p])⁻¹'L) x (hK ▸ hz))
    rwa [iterate_filled_preimage hd c] at hSub
  obtain ⟨i₀,hi₀⟩:=Gp.cv
  have hCV:Disjoint (flowerComplement Gp.R.L 1) (criticalValueSet d c p):=by
    refine disjoint_left.2 ?_
    intro z hz hv
    exact hz.2 (GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_periodic_union_contains_critical_values hd c (finRotate _)
      (actualFlower Gp.R.L) Gp.maps hi₀ p hv)
  have hq:0<T.q (j+2):=by have:=(T.stage (j+2)).S.q_ge;omega
  have hE':Ephys=connectedComponentIn (f^[p*1] ⁻¹'B) y:=by simpa only[Nat.mul_one] using hE
  obtain ⟨_,hAtt,_⟩:=actual_H4_fat_selected_attachment_regions hc.1 F k hq A₀ hEK hE' hBase hEc hEp
    (Gn.compact k) (Gn.conn k) (Gn.global k)
  have hEW:Ephys⊆K∩(f^[p])⁻¹'Tr.Tf:=fun z hz=>
    ⟨hEK hz,Tr.baseRetained (connectedComponentIn_subset ((f^[p])⁻¹'B) y (hE ▸ hz))⟩
  exact actual_H4_direct_full_spiral_prior_registry hc.1 A₀ Bprev Ret he heM heDy hKG
    (Gp.compact i) ⟨(Gp.nontrivial i).nonempty,Gp.conn i⟩ (Gp.full i) (Gp.nontrivial i)
    Tr.fatGeom.1 Tr.fatGeom.2.1 Tr.fatGeom.2.2.1 Tr.fatGeom.2.2.2.1 Tr.fatGeom.2.2.2.2.1
    hx hK hCV (Tr.retained p).1 (Gn.compact k) (Gn.nontrivial k).nonempty hAtt
    hEc hBase hEW hQc hQp hQf hQn hQ'c hQ'p hQ'f hQ'n hQB (hQ'B.trans Tr.baseRetained)
    hzF hComp hw hwReg Aold Anew D₀ D RA RD₀ hM FW J₀d J₀m J₀i J₀e J₀p J₀Im hd N.ν
    N.νmono N.νdegree hOcc hw₀ gc₀ hg₀ hC₀ hη₀ Γ hH4

end GeneralMultibrot.ActualALMeasuredSelection
