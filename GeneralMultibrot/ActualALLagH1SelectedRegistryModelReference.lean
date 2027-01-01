/- Literal S3 selected registry Q j and two actual proper slides.
Complete the SAME inverse reference under the actual marked return,
transport its complete path into the original normalized model, and
identify its true inverse-star component AND its true fine component
endpoints. The anchor is the same physical star center, not an arbitrary
point of that inverse component. Source pending fresh verification. -/
module
public import GeneralMultibrot.ActualALLagH1InverseStarComponent
public import GeneralMultibrot.ActualALRegistryModelReference
public import GeneralMultibrot.ActualALRelativeLagFineTime

@[expose] public section
open Set Filter Topology Complex Function Bornology Metric unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualALRegistryModelReference
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualReturnDiskNormalForm
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)

local notation "J₀"=>A.support.J
local notation "B₀"=>A.time.A 0
local notation "g"=>criticalIter d A.support.a

abbrev actualSewnFineHole (t:ℕ)(D:RelativeFineTimeData A M t)(k:Fin D.P.m):Set ℂ:=
  (A.time.A t).H '' D.P.D k

abbrev actualSewnFineDomain (t:ℕ)(D:RelativeFineTimeData A M t):Set ℂ:=
  physicalDomain (A.time.A t).D (actualSewnFineHole A M t D)

theorem actual_AL_selected_fine_physical_holes (t:ℕ)(D:RelativeFineTimeData A M t):
    PhysicalHoles (A.time.A t).D (actualSewnFineHole A M t D):=by
  let B:=A.time.A t
  refine ⟨D.P.count,B.Dopen,fun k=>(D.P.compact k).image B.H.continuous,?_,?_⟩
  · intro k
    exact ((image_mono (D.P.sub k)).trans B.HC.le).trans B.CD
  · intro k l h
    exact Set.disjoint_image_of_injective B.H.injective (D.P.disjoint h)

theorem actual_AL_selected_fine_domain_eq (t:ℕ)(D:RelativeFineTimeData A M t):
    actualSewnFineDomain A M t D=(A.time.A t).D\((A.time.A t).H ''relativeTimeObstacle A M t):=by
  change (A.time.A t).D \ (⋃k,(A.time.A t).H '' D.P.D k)=_
  rw [D.P.sewnUnion] <;> rfl

theorem actual_AL_lag_H1_selected_registry_model_reference
    (t:ℕ)(D:RelativeFineTimeData A M t)(Lt:LagEmbeddedDisk A t)
    {Δ:Set ℂ}(hΔ:Δ⊆lagModelDisk A 0)
    (hΩ:Z.D₀.emb '' ((A.support.J).symm '' Δ)⊆(A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M)
    {x z:ℂ}(hx:x∈Δ)
    {W:Set ℂ}(hW:W=connectedComponentIn
      (actualSewnFineDomain A M t D∩D.R.G⁻¹'(Z.D₀.emb '' ((A.support.J).symm '' Δ))) z)
    (hz:z∈W)(hCenter:D.R.G z=Z.D₀.emb ((A.support.J).symm x))
    (γ ξ:C(I,ℂ))(hξ:∀s,ξ s∈(A.time.A 0).D)
    {i₀ i₁:Fin D.P.m}
    (hi₀:γ 0∈actualSewnFineHole A M t D i₀)
    (hi₁:γ 1∈actualSewnFineHole A M t D i₁)
    {q:ℕ}(Q:Fin q→ℂ→ℂ)(Good:Fin q→Prop)(k:Fin q)(hk:Good k)(r:ℝ)
    (βstar:Fin q→J→actualSewnFineDomain A M t D)
    (hc:Continuous (βstar k))
    (hLift:∀s:J,D.R.G (βstar k s)=ξ ⟨s.1,s.2.1.le,s.2.2.le⟩)
    (hβW:∀s:J,(βstar k s:ℂ)∈W)
    (L L':I×J→actualSewnFineDomain A M t D)
    (hL:IsProperMap L)(hL':IsProperMap L')
    (hL0:∀s:J,(L (0,s):ℂ)=γ ⟨s.1,s.2.1.le,s.2.2.le⟩)
    (hL1:∀s:J,(L (1,s):ℂ)=Q k ((r:ℂ)+(s.1:ℂ)*Complex.I))
    (hL'0:∀s:J,(L' (0,s):ℂ)=Q k ((r:ℂ)+(s.1:ℂ)*Complex.I))
    (hL'1:∀s:J,L' (1,s)=βstar k s):
    let P:=J₀∘(A.time.A t).Q
    let Wm:=connectedComponentIn ((g^[t])⁻¹'Δ) (P z)
    ∃β ψ:C(I,ℂ),Good k∧(∀s,β s∈(A.time.A t).D)∧
      (∀s,D.R.G (β s)=ξ s)∧
      (∀s:J,β ⟨s.1,s.2.1.le,s.2.2.le⟩=(βstar k s:ℂ))∧
      β 0∈actualSewnFineHole A M t D i₀∧β 1∈actualSewnFineHole A M t D i₁∧
      (∀s,ψ s=P (β s))∧ψ 0∈D.P.L i₀∧ψ 1∈D.P.L i₁∧
      (∀s∈Ioo (0:I) 1,β s∈W)∧(∀s∈Ioo (0:I) 1,ψ s∈Wm)∧
      W⊆Lt.O A∧P '' W=Wm∧g^[t] (P z)=x:=by
  classical
  intro P Wm
  let B:=A.time.A t
  have hX:=actual_AL_selected_fine_domain_eq A M t D
  have hz':z∈B.D\(B.H ''relativeTimeObstacle A M t):=by
    have hzC:z∈connectedComponentIn
        (actualSewnFineDomain A M t D∩D.R.G⁻¹'(Z.D₀.emb '' ((A.support.J).symm '' Δ))) z:=hW ▸ hz
    exact hX ▸ (connectedComponentIn_subset _ _ hzC).1
  obtain ⟨_,hSub,_,hComp,hCenter'⟩:=
    actual_AL_lag_H1_inverse_star_component A M R U C₀ C₁ L₀ L₁ Z t Lt D.R hΔ hΩ hz' hx hCenter
  have hWsub:W⊆Lt.O A:=by
    rw [hW,hX]
    exact (connectedComponentIn_subset _ _).trans hSub
  have hWimg:P '' W=Wm:=by
    rw [hW,hX]
    exact hComp
  have hdp:0<d^t:=pow_pos (by omega:0<d) _
  obtain ⟨β,ψ,hGood,hβD,hβEq,hβ,hi,hj,hψ,hψi,hψj⟩:=
    actual_AL_registry_model_reference hd hdp B B₀ D.R
      (actual_AL_selected_fine_physical_holes A M t D) B.Dbounded γ ξ hξ hi₀ hi₁
      Q Good k hk r βstar hc hLift L L' hL hL' hL0 hL1 hL'0 hL'1 (A.support.J).continuous
  have hEnd(s:I)(l:Fin D.P.m)(hs:β s∈actualSewnFineHole A M t D l):ψ s∈D.P.L l:=by
    obtain ⟨v,hv,he⟩:=hs
    have hvV:v∈B.V:=B.KV (D.P.sub l hv)
    rw [←D.P.image l,hψ s,←he,show B.Q ((A.time.A t).H v)=v from B.QH hvV]
    exact mem_image_of_mem _ hv
  have hβW'(s:I)(hs:s∈Ioo (0:I) 1):β s∈W:=by
    let a:J:=⟨s.1,hs.1,hs.2⟩
    have he:β s=(βstar k a:ℂ):=hβ a
    rw [he]
    exact hβW a
  have hψW(s:I)(hs:s∈Ioo (0:I) 1):ψ s∈Wm:=by
    rw [←hWimg,hψ s]
    exact mem_image_of_mem P (hβW' s hs)
  exact ⟨β,ψ,hGood,hβD,hβEq,hβ,hi,hj,hψ,hEnd 0 i₀ hi,hEnd 1 i₁ hj,
    hβW',hψW,hWsub,hWimg,hCenter'⟩

/-- The registry center obtained by lifting the chosen Riemann-chart
center is exactly the physical image of the SAME model star center. -/
theorem actual_AL_lag_H1_registry_center_from_chart
    {Δ:Set ℂ}{x y:ℂ}{F:ℂ→ℂ}
    (D:DiskCoordinates (Z.D₀.emb '' ((A.support.J).symm '' Δ)) (Z.D₀.emb ((A.support.J).symm x)))
    (h:F y=D.φ 0):F y=Z.D₀.emb ((A.support.J).symm x):=h.trans D.φ0

end GeneralMultibrot.ActualALMeasuredSelection
