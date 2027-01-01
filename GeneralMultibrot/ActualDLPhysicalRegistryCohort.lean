/- Actual DL geometry cohort. Exact original source units archived and independently recoverable. -/
module
public import GeneralMultibrot.ActualDLFixedTargetObstacleFamily
public import GeneralMultibrot.ActualDLFiniteGeometryCohort
public import GeneralMultibrot.ActualDLSewnThinNeighborGeometry
public import GeneralMultibrot.ActualDLTrueOtherIslandBudgetedRegistry
public import GeneralMultibrot.ActualDLActualThinStepThreePair
public import GeneralMultibrot.ActualDLSourcePrefixReservoir
public import GeneralMultibrot.ActualDLPhysicalExactWindowBand
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.ActualDLTranslatedSideCalibration
@[expose] public section
noncomputable section

/- Source unit: ActualDLPhysicalObstaclePalette; original SHA256 800b7ea3421075697d2ba944dfeddcb39762be8a4f98e19c0b73e0e708d140c5 -/
section
/- An entire actual marked physical inverse-petal palette.
Both the fat and thin instances share the chosen original
MarkedReturn but have their own genuinely pruned ring and
target wave list. Construct each full source ring internally
from retention of all actual critical values. -/
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLFixedTargetObstacleFamily GeneralMultibrot.ActualDLFixedSewnTargetWaves
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualDLPhysicalObstaclePalette
set_option maxHeartbeats 2600000

structure PhysicalObstaclePalette {d t:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K L W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (D:RingCoordinates B.D (B.H ''T))(M:ℝ)(Dmax m:ℕ)(ι:Type*) where
  source:ι→Set ℂ
  target:ι→Set ℂ
  sg:∀i,IsCompact (source i)∧IsConnected (source i)∧IsPreconnected (source i)ᶜ∧(source i).Nontrivial
  tg:∀i,IsCompact (target i)∧IsConnected (target i)∧IsPreconnected (target i)ᶜ∧(target i).Nontrivial
  sourceSub:∀i,source i⊆W
  targetSub:∀i,target i⊆T
  attached:∀i,Attached hd c (source i)
  component:∀i,∃x,((criticalIter d c)^[t]) x∈target i∧source i=connectedComponentIn (((criticalIter d c)^[t])⁻¹' target i) x
  D₀:∀i,RingCoordinates B.D (B.H ''target i)
  RD₀:∀i,ReflectedOrdinaryEnd (D₀ i).theta (D₀ i).P (D₀ i).h
  waves:∀i,FixedTargetWaves d (D₀ i) D (RD₀ i) M Dmax m

/-- The full chosen actual inverse palette receives all exact
marked side/deck data on its own true common pruned source
ring, as well as the fixed target wave intervals. -/
theorem actual_palette_obstacles_on_pruned_source {d t e:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K L T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (he:0<e){Dmax m:ℕ}(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hKG:K⊆filledJuliaSet d c)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hRet:L∩criticalValueSet d c t⊆T)
    (D:RingCoordinates B.D (B.H ''T)){M:ℝ}{ι:Type*}
    (P:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'T) A B D M Dmax m ι):
    ∃Z:ι→SewnStandardObstacleData A.D M Dmax m,
      ∀i,(Z i).K=A.H ''P.source i∧(Z i).T=A.H ''(K∩((criticalIter d c)^[t])⁻¹'T)∧
        (Z i).sourceN≤d*e∧(Z i).D=e∧
        ∃hn:(Z i).targetN=d,∀j:Fin d,(Z i).u (Fin.cast hn.symm j)=(P.waves i).Z.u j∧
          (Z i).v (Fin.cast hn.symm j)=(P.waves i).Z.v j:=by
  let W:=K∩((criticalIter d c)^[t])⁻¹'T
  obtain ⟨hW,hWc,hWf,hWn,hImg,hComp,C,⟨RC⟩,⟨Ret⟩⟩:=
    actual_pruned_source_ring_fixed_target hd A B R he hL hLc hLf hLn hT hTc hTf hTn hTL hx hK hCV hRet D
  exact actual_fixed_target_obstacle_family hc A B he heM heDy R hCV
    (show W⊆K from inter_subset_left) hTL hW hWc.isPreconnected (inter_subset_left.trans hKG)
    hT inter_subset_right P.source P.target P.sg P.tg P.sourceSub P.targetSub P.attached P.component
    C D RC Ret P.D₀ P.RD₀ P.waves

end GeneralMultibrot.ActualDLPhysicalObstaclePalette
end

/- Source unit: ActualDLPhysicalNoSpiralRegistry; original SHA256 6198d90ecee8d350f748535c5e0ab320cf740972054857dfe471d8b3c999d8a3 -/
section
/- Assembly of the actual no-spiral prior registry. Four marked
fat inverse petals and the two actual thin islands' complete
finite inverse-petal palettes are treated with their distinct
pruned physical source/target trees. The full curve classification
is derived from literal H4 endpoint positions and genuine
physical attachment sectors. -/
open Set Function Topology Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPhysicalObstaclePalette GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ActualDLSewnThinNeighborGeometry GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLPrunedInverseConnected
namespace GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
set_option maxHeartbeats 3500000
local notation "Ipar" => Ioo (0:ℝ) 1

structure ThinPhysicalContacts {d:ℕ}(hd:2≤d)(c:ℂ)
    (W E:Set ℂ)(P:Fin 4→Set ℂ) where
  left:Fin 4
  right:Fin 4
  leftSub:P left⊆W
  rightSub:P right⊆W
  R:RaySector hd c
  S:RaySector hd c
  Rmem:R.x∈E
  Smem:S.x∈E
  distinct:R.x≠S.x
  disR:Disjoint E R.reg
  disS:Disjoint E S.reg
  closeR:closure R.reg∩E={R.x}
  closeS:closure S.reg∩E={S.x}
  sideR:P left⊆R.reg
  sideS:P right⊆S.reg

/-- Construct the true physical no-spiral registry on the given
actual marked return, from fixed target waves and complete
finite physical inverse palettes. The prior curves are NOT
supplied and the true width/family comparison is derived. -/
theorem actual_physical_no_spiral_registry {d t e:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K L Tf Tn B₀:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (he:0<e){Dmax m:ℕ}(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hKG:K⊆filledJuliaSet d c)
    (hTf:IsCompact Tf)(hTfc:IsConnected Tf)(hTff:IsPreconnected Tfᶜ)(hTfn:Tf.Nontrivial)(hTfL:Tf⊆L)
    (hTn:IsCompact Tn)(hTnc:IsConnected Tn)(hTnf:IsPreconnected Tnᶜ)(hTnn:Tn.Nontrivial)(hTnL:Tn⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c t))
    (hRetf:L∩criticalValueSet d c t⊆Tf)(hRetn:L∩criticalValueSet d c t⊆Tn)
    (Df:RingCoordinates B.D (B.H ''Tf))(Dn:RingCoordinates B.D (B.H ''Tn)){M:ℝ}
    {ι₀ ι₁:Type}[Fintype ι₀][Fintype ι₁]
    (Pf:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'Tf) A B Df M Dmax m (Fin 4))
    (Pn₀:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'Tn) A B Dn M Dmax m ι₀)
    (Pn₁:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'Tn) A B Dn M Dmax m ι₁)
    (Gf:FiniteFatPrefixGeometry hd c (K∩((criticalIter d c)^[t])⁻¹'Tf) B₀)
    (hF:∀i,Pf.source i=Gf.C (Gf.t i))
    {κ:Type}[Finite κ](J:κ→Set ℂ)(thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    (hJ:∀j,IsCompact (J j))(hJd:Pairwise fun j l=>Disjoint (J j) (J l))
    (hJc:∀j:Fin 2,IsPreconnected (J (thin j)))
    (hJn:∀j:Fin 2,J (thin j)⊆K∩((criticalIter d c)^[t])⁻¹'Tn)
    (hUn₀:J (thin 0)=⋃i,Pn₀.source i)(hUn₁:J (thin 1)=⋃i,Pn₁.source i)
    (hAtt₀:∀i,AttachedMarked hd c a (Pn₀.source i))(hAtt₁:∀i,AttachedMarked hd c a (Pn₁.source i))
    (G₀:ThinPhysicalContacts hd c (K∩((criticalIter d c)^[t])⁻¹'Tn) (J (thin 0)) Pf.source)
    (G₁:ThinPhysicalContacts hd c (K∩((criticalIter d c)^[t])⁻¹'Tn) (J (thin 1)) Pf.source)
    (hBudget₀:width volume (actualOtherIslandFamily A.D (fun j=>A.H ''J j) (thin 0))≤ENNReal.ofReal ((e:ℝ)*M))
    (hBudget₁:width volume (actualOtherIslandFamily A.D (fun j=>A.H ''J j) (thin 1))≤ENNReal.ofReal ((e:ℝ)*M))
    {r:ℝ}{q f:ℂ→ℂ}(I:MarkedInitialLift r q f A.D)
    (hB₀:IsCompact B₀)(hB₀K:B₀⊆K)
    (C:RingCoordinates A.D (A.H ''B₀))(hM:0≤M)(hC:C.h⁻¹≤(e:ℝ)*M)
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily I (A.H ''B₀)∪completePrefixFamily I (A.H ''B₀))
    (hEndpoints:∀γ∈selectedCompletePrefixSourceFamily I (A.H ''B₀) Γ,
      ∃P:PhysicalPrefix A.D γ,∃u v:ℂ,u∈B₀∧v∈K∩((criticalIter d c)^[t])⁻¹'Tf∧
        P.g 0=A.H u∧P.g 1=A.H v∧∀i,v∈closure (Gf.V i).reg):
    ∃N≤(4+Fintype.card ι₀+Fintype.card ι₁)*d*e,
      ∃A':Fin N→Set (Curve Ipar ℂ),∃C':Set (Curve Ipar ℂ),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((2*(e:ℝ)+(e:ℝ))*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  classical
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let Wf:=K∩F⁻¹'Tf
  let Wn:=K∩F⁻¹'Tn
  obtain ⟨hWf,hWfc,_,_,_,_⟩:=actual_pruned_inverse_connected hd hL hLc hLf hLn hTf hTfc hTff hTfn hTfL hRetf hx hK
  obtain ⟨hWn,hWnc,_,_,_,_⟩:=actual_pruned_inverse_connected hd hL hLc hLf hLn hTn hTnc hTnf hTnn hTnL hRetn hx hK
  obtain ⟨Zf,hZf⟩:=actual_palette_obstacles_on_pruned_source hd hc A B R he heM heDy hL hLc hLf hLn hKG
    hTf hTfc hTff hTfn hTfL hx hK hCV hRetf Df Pf
  obtain ⟨Z₀,hZ₀⟩:=actual_palette_obstacles_on_pruned_source hd hc A B R he heM heDy hL hLc hLf hLn hKG
    hTn hTnc hTnf hTnn hTnL hx hK hCV hRetn Dn Pn₀
  obtain ⟨Z₁,hZ₁⟩:=actual_palette_obstacles_on_pruned_source hd hc A B R he heM heDy hL hLc hLf hLn hKG
    hTn hTnc hTnf hTnn hTnL hx hK hCV hRetn Dn Pn₁
  let Z:Fin 4⊕(ι₀⊕ι₁)→SewnStandardObstacleData A.D M Dmax m:=Sum.elim Zf (Sum.elim Z₀ Z₁)
  let iF:Fin 4→Fin 4⊕(ι₀⊕ι₁):=Sum.inl
  let j₀:ι₀→Fin 4⊕(ι₀⊕ι₁):=Sum.inr∘Sum.inl
  let j₁:ι₁→Fin 4⊕(ι₀⊕ι₁):=Sum.inr∘Sum.inr
  have hTarget:∀i,(Z i).targetN≤d:=by
    intro i
    rcases i with i|i
    · exact (hZf i).2.2.2.2.choose.le
    · rcases i with i|i
      · exact (hZ₀ i).2.2.2.2.choose.le
      · exact (hZ₁ i).2.2.2.2.choose.le
  have hDegree:∀i,(Z i).D≤e:=by
    intro i
    rcases i with i|i
    · exact (hZf i).2.2.2.1.le
    · rcases i with i|i
      · exact (hZ₀ i).2.2.2.1.le
      · exact (hZ₁ i).2.2.2.1.le
  obtain ⟨N₀⟩:=actual_sewn_thin_neighbor_registry hc A hWn hWnc.isPreconnected (inter_subset_left.trans hKG) inter_subset_left
    (hJ (thin 0)) (hJc 0) (hJn 0) Z iF Pn₀.source j₀ Pn₀.sg hUn₀ hAtt₀
    (fun i=>(hZ₀ i).1) (fun i=>(hZ₀ i).2.1)
    G₀.left G₀.right (hZf G₀.left).1 (hZf G₀.right).1 G₀.leftSub G₀.rightSub
    G₀.R G₀.S G₀.Rmem G₀.Smem G₀.distinct G₀.disR G₀.disS G₀.closeR G₀.closeS G₀.sideR G₀.sideS
  obtain ⟨N₁⟩:=actual_sewn_thin_neighbor_registry hc A hWn hWnc.isPreconnected (inter_subset_left.trans hKG) inter_subset_left
    (hJ (thin 1)) (hJc 1) (hJn 1) Z iF Pn₁.source j₁ Pn₁.sg hUn₁ hAtt₁
    (fun i=>(hZ₁ i).1) (fun i=>(hZ₁ i).2.1)
    G₁.left G₁.right (hZf G₁.left).1 (hZf G₁.right).1 G₁.leftSub G₁.rightSub
    G₁.R G₁.S G₁.Rmem G₁.Smem G₁.distinct G₁.disR G₁.disS G₁.closeR G₁.closeS G₁.sideR G₁.sideS
  let N:(j:Fin 2)→SewnThinNeighborRegistryData Z iF (A.H ''J (thin j)):=fun j=>Fin.cases N₀ (fun j=>Fin.cases N₁ (fun k=>False.elim (Nat.not_lt_zero _ k.isLt)) j) j
  have hFat:∀γ∈selectedCompletePrefixSourceFamily I (A.H ''B₀) Γ,∃P:PhysicalPrefix A.D γ,
      ∀i,¬P.hits (Z (iF i)).K→Nonempty ((Z (iF i)).Endpoints (P.g 0) (P.g 1)):=by
    intro γ hγ
    obtain ⟨P,u,v,hu,hv,huP,hvP,hWin⟩:=hEndpoints γ hγ
    exact ⟨P,actual_sewn_finite_fat_prefix_missed_contacts hc A hWf hWfc.isPreconnected (inter_subset_left.trans hKG)
      inter_subset_left Gf Z iF (fun i=>(hZf i).1.trans (congrArg (fun Q=>A.H ''Q) (hF i)))
      (fun i=>(hZf i).2.1) P hu hv huP hvP hWin⟩
  have hJP:∀j,IsClosed (A.H ''J j):=fun j=>((hJ j).image A.H.continuous).isClosed
  have hJPd:Pairwise fun j l=>Disjoint (A.H ''J j) (A.H ''J l):=
    fun j l h=>Set.disjoint_image_of_injective A.H.injective (hJd h)
  obtain ⟨A',C',hA',hC',hPrior⟩:=actual_selected_sewn_true_fat_thin_prefix_registry_budgeted I
    A.Dbounded.isCompact_closure (hB₀.image A.H.continuous) ((image_mono (hB₀K.trans A.KV)).trans A.HV) C
    hM (show 0≤(e:ℝ) by positivity) hC Z iF (fun j=>A.H ''J j) hJP hJPd thin hThin hBudget₀ hBudget₁ N Γ hΓ hFat
  refine ⟨Fintype.card (sewnObstacleRegistryIndex Z),?_ ,A',C',hA',hC',hPrior⟩
  have hCount:=actual_sewn_registry_card_le Z d e hTarget hDegree
  simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using hCount

end GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
end

/- Source unit: ActualDLNoSpiralFromGlobalIslands; original SHA256 bae8797a6d00e1feb67c61f94cedb5a3ae0511ad68f6ffed9b9b96268c2de62d -/
section
/-
End-to-end actual no-spiral prior registry, with the two chosen
physical thin inverse obstacles located in the complete actual
global refined inverse palette. Their true crossing widths
are constructed from the chosen original deeper peripheral
ends, not an assumed same-chart width bound.
-/
open Set Function Topology Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLPhysicalObstaclePalette GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
open GeneralMultibrot.ActualDLActualThinStepThreePair GeneralMultibrot.ActualDLSourcePrefixReservoir
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLWaveArcAssembly
namespace GeneralMultibrot.ActualDLNoSpiralFromGlobalIslands
set_option maxHeartbeats 3200000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_no_spiral_registry_from_global_islands {d t e p q:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    (B:Fin p→Set ℂ)(B':Fin q→Set ℂ)(b':Fin q→ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    (hB':∀i,IsCompact (B' i))(hB'c:∀i,IsConnected (B' i))(hB'f:∀i,IsPreconnected (B' i)ᶜ)
    (hB'n:∀i,(B' i).Nontrivial)(hB'd:Pairwise fun i j=>Disjoint (B' i) (B' j))(hb':∀i,b' i∈B' i)
    (idx:Fin q→Fin p)(hNested:∀j,B' j⊆B (idx j))(hMeet:∀i,(B i∩⋃j,B' j).Nonempty)
    {H:ℝ}(hH:0<H)(hBV:∀i,B i⊆{z:ℂ|greenPotential d c z<H})
    (hCV:criticalValueSet d c t⊆⋃j,B' j)
    {K:Set ℂ}{i:Fin p}{x:ℂ}
    (hx:((criticalIter d c)^[t]) x∈B i)
    (hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B i) x)
    (hKp:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKG:K⊆filledJuliaSet d c)
    (A:FilledEnd (((criticalIter d c)^[t])⁻¹'({z:ℂ|greenPotential d c z<H}\⋃j,B j)) K)
    (D:FilledEnd ({z:ℂ|greenPotential d c z<H}\⋃j,B j) (B i))
    (R:MarkedReturn A D ((criticalIter d c)^[t]) e)
    (he:0<e){Dmax m:ℕ}(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    {Tf Tn B₀:Set ℂ}
    (hTf:IsCompact Tf)(hTfc:IsConnected Tf)(hTff:IsPreconnected Tfᶜ)(hTfn:Tf.Nontrivial)(hTfL:Tf⊆B i)
    (hTn:IsCompact Tn)(hTnc:IsConnected Tn)(hTnf:IsPreconnected Tnᶜ)(hTnn:Tn.Nontrivial)(hTnL:Tn⊆B i)
    (hRetf:B i∩criticalValueSet d c t⊆Tf)(hRetn:B i∩criticalValueSet d c t⊆Tn)
    (Df:RingCoordinates D.D (D.H ''Tf))(Dn:RingCoordinates D.D (D.H ''Tn)){M:ℝ}
    {ι₀ ι₁:Type}[Fintype ι₀][Fintype ι₁]
    (Pf:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'Tf) A D Df M Dmax m (Fin 4))
    (Pn₀:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'Tn) A D Dn M Dmax m ι₀)
    (Pn₁:PhysicalObstaclePalette (t:=t) hd c (W:=K∩((criticalIter d c)^[t])⁻¹'Tn) A D Dn M Dmax m ι₁)
    (Gf:FiniteFatPrefixGeometry hd c (K∩((criticalIter d c)^[t])⁻¹'Tf) B₀)
    (hF:∀j,Pf.source j=Gf.C (Gf.t j))
    (E:Fin 2→Set ℂ)(j:Fin 2→Fin q)
    (hEn:∀v,(E v).Nonempty)(hEK:∀v,E v⊆K)(hEd:Disjoint (E 0) (E 1))
    (hE:∀v,∀z∈E v,E v=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B' (j v)) z)
    (hET:∀v,E v⊆K∩((criticalIter d c)^[t])⁻¹'Tn)
    (hUn₀:E 0=⋃i,Pn₀.source i)(hUn₁:E 1=⋃i,Pn₁.source i)
    (hAtt₀:∀i,AttachedMarked hd c a (Pn₀.source i))(hAtt₁:∀i,AttachedMarked hd c a (Pn₁.source i))
    (G₀:ThinPhysicalContacts hd c (K∩((criticalIter d c)^[t])⁻¹'Tn) (E 0) Pf.source)
    (G₁:ThinPhysicalContacts hd c (K∩((criticalIter d c)^[t])⁻¹'Tn) (E 1) Pf.source)
    (D':∀j:Fin q,FilledEnd ({z:ℂ|greenPotential d c z<H}\⋃l,B' l) (B' j))
    (hM:0≤M)(hM₀:D.h⁻¹≤M)(hM':∀j,(D' j).h⁻¹≤M)
    {r:ℝ}{q₀ f₀:ℂ→ℂ}(I:MarkedInitialLift r q₀ f₀ A.D)
    (hB₀:IsCompact B₀)(hB₀n:B₀.Nonempty)(hB₀K:B₀⊆K)
    (C:RingCoordinates A.D (A.H ''B₀))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily I (A.H ''B₀)∪completePrefixFamily I (A.H ''B₀))
    (hEndpoints:∀γ∈selectedCompletePrefixSourceFamily I (A.H ''B₀) Γ,
      ∃P:PhysicalPrefix A.D γ,∃u v:ℂ,u∈B₀∧v∈K∩((criticalIter d c)^[t])⁻¹'Tf∧
        P.g 0=A.H u∧P.g 1=A.H v∧∀l,v∈closure (Gf.V l).reg):
    ∃N≤(4+Fintype.card ι₀+Fintype.card ι₁)*d*e,
      ∃A':Fin N→Set (Curve Ipar ℂ),∃C':Set (Curve Ipar ℂ),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((2*(e:ℝ)+(e:ℝ))*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  classical
  have hCVdis:Disjoint ({z:ℂ|greenPotential d c z<H}\⋃j,B j) (criticalValueSet d c t):=by
    rw[disjoint_left]
    intro z hz hv
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hCV hv)
    exact hz.2 (mem_iUnion.2 ⟨idx j,hNested j hj⟩)
  obtain ⟨κ,hκ,J,k,thin,hJ,hJd,_,hThin,hSame,hBudget⟩:=
    actual_two_thin_step_three_budgets hd hc B B' b' hB hBc hBf hBn hBd hB' hB'c hB'f hB'n hB'd hb'
      idx hNested hMeet hH hBV hCV hx hK A D R E j hEn hEK hEd hE D' hM'
  letI:Fintype κ:=hκ
  have hJ₀:J (thin 0)=E 0:=(hSame 0).1
  have hJ₁:J (thin 1)=E 1:=(hSame 1).1
  have hC:=actual_source_prefix_reservoir hd c A D R hKp hKf hKn (hBc i).isPreconnected (hBf i) (hBn i)
    hCVdis hB₀K hB₀n C hM₀
  exact actual_physical_no_spiral_registry hd hc A D R he heM heDy (hB i) (hBc i) (hBf i) (hBn i) hKG
    hTf hTfc hTff hTfn hTfL hTn hTnc hTnf hTnn hTnL hx hK hCVdis hRetf hRetn Df Dn Pf Pn₀ Pn₁ Gf hF
    J thin hThin (fun v=>(hJ v).1) hJd (fun v=>(hJ (thin v)).2.1.isPreconnected)
    (fun v=>by rw[(hSame v).1];exact hET v) (hJ₀.trans hUn₀) (hJ₁.trans hUn₁) hAtt₀ hAtt₁
    (hJ₀.symm ▸ G₀) (hJ₁.symm ▸ G₁) (hBudget 0) (hBudget 1) I hB₀ hB₀K C hM hC Γ hΓ hEndpoints

end GeneralMultibrot.ActualDLNoSpiralFromGlobalIslands
end

/- Source unit: ActualDLPhysicalPaletteFromIndices; original SHA256 aad7dc0d65fb907f9d1dcc43f36a6d8ee8b975ed126b518541ef6f159951463d -/
section
/-
Select genuine source obstacle petals from a complete indexed
physical target wave list. The two thin palettes can use the
same target D, D₀ and fixed target wave objects; no separately
chosen target chart or side calibration for each source sheet.
-/
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalObstaclePalette GeneralMultibrot.ActualDLFixedSewnTargetWaves
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualDLPhysicalPaletteFromIndices
set_option maxHeartbeats 1200000

/-- A fixed exact periodic target wave palette serves all actual
source full inverse components of its indexed petals. -/
theorem actual_physical_palette_from_indexed_waves {d t:ℕ}{hd:2≤d}{c:ℂ}
    {Y Y' K L W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (D:RingCoordinates B.D (B.H ''T)){M:ℝ}{Dmax m:ℕ}
    {ι κ:Type*}(P:ι→Set ℂ)(Q:κ→Set ℂ)(I:ι→κ)
    (hP:∀i,IsCompact (P i)∧IsConnected (P i)∧IsPreconnected (P i)ᶜ∧(P i).Nontrivial)
    (hQ:∀j,IsCompact (Q j)∧IsConnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial)
    (hPW:∀i,P i⊆W)(hQT:∀j,Q j⊆T)(hAtt:∀i,Attached hd c (P i))
    (hComp:∀i,∀z∈P i,P i=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q (I i)) z)
    (D₀:∀j,RingCoordinates B.D (B.H ''Q j))
    (RD₀:∀j,ReflectedOrdinaryEnd (D₀ j).theta (D₀ j).P (D₀ j).h)
    (F:∀j,FixedTargetWaves d (D₀ j) D (RD₀ j) M Dmax m):
    ∃Z:PhysicalObstaclePalette (t:=t) hd c (W:=W) A B D M Dmax m ι,
      Z.source=P∧Z.target=(Q∘I):=by
  refine ⟨⟨P,Q∘I,hP,fun i=>hQ (I i),hPW,fun i=>hQT (I i),hAtt,?_,
    fun i=>D₀ (I i),fun i=>RD₀ (I i),fun i=>F (I i)⟩,rfl,rfl⟩
  intro i
  obtain ⟨z,hz⟩:=(hP i).2.2.2.nonempty
  refine ⟨z,?_,hComp i z hz⟩
  change z∈((criticalIter d c)^[t])⁻¹'Q (I i)
  exact connectedComponentIn_subset _ _ (hComp i z hz ▸ hz)

end GeneralMultibrot.ActualDLPhysicalPaletteFromIndices
end

/- Source unit: ActualDLPhysicalWindowTerminal; original SHA256 9b2d87150c04ffb9e7425a2934213edd00bb763b4b2e01acc668c823b0f551bb -/
section
/- Recenter the actual complete integer window band at the
specific H4 reference ideal mark (any true integer lift of
the same reference ordinary direction), and place the actual
completed physical terminal point in the closed window. -/
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLPhysicalWindowTerminal
set_option maxHeartbeats 1600000

/-- The actual integer band is independent of the integer lift
of the reference mark, with the return coordinate shifted by
its exact genuine degree. -/
theorem actual_recenter_physical_integer_band {U X V L W:Set ℂ}
    (A:RingCoordinates U X)(B:RingCoordinates V L)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {F:ℂ→ℂ}{D:ℕ}(R:ActualWaveReturnCover A B F D)
    {a a₀ M:ℝ}(hSame:RA.axisPhase a₀=RA.axisPhase a)
    (hBand:∀x:ℝ,|R.ν x-R.ν a|≤M→
      ∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (RA.axisPhase x))→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W):
    ∀x:ℝ,|R.ν x-R.ν a₀|≤M→
      ∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (RA.axisPhase x))→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W:=by
  obtain ⟨n,hn⟩:=RA.axisPhase_fibers.mp hSame.symm
  have hA₀:R.ν a₀=R.ν a+(n:ℝ)*(D:ℝ):=by rw[hn,actual_real_return_integer_period R.νp]
  intro x hx w hw hExt
  let y:=x-(n:ℝ)
  have hxy:x=y+n:=by dsimp[y];ring
  have hPhase:RA.axisPhase x=RA.axisPhase y:=by rw[hxy,RA.axisPhase_period]
  have hX:R.ν x=R.ν y+(n:ℝ)*(D:ℝ):=by rw[hxy,actual_real_return_integer_period R.νp]
  have hDiff:R.ν x-R.ν a₀=R.ν y-R.ν a:=by rw[hX,hA₀];ring
  exact hBand y (hDiff ▸ hx) w (hPhase ▸ hw) hExt

/-- The same true completed physical terminal access lies in
the closed marked physical window; arbitrary exterior tails at
its given ideal mark are included in the actual open band. -/
theorem actual_window_band_terminal {U X W:Set ℂ}(A:RingCoordinates U X)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {η:ℝ}{v:ℂ}{γ:ℝ→ℂ}
    (hγ:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 v))
    (hExt:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈Xᶜ)
    (hMark:Tendsto (A.theta∘γ) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase η)))
    (hBand:∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (RA.axisPhase η))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W):
    v∈closure W:=by
  have he:∀ᶠ t in 𝓝[>] (0:ℝ),(A.theta∘γ) t∈exterior:=
    hExt.mono fun t ht=>A.exteriorPair.theta_maps ht
  have hW:=hBand (A.theta∘γ) hMark he
  have hW':∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈W:=by
    filter_upwards [hExt,hW] with t ht hwt
    simpa only [Function.comp_apply,A.exteriorPair.right _ ht] using hwt
  exact mem_closure_of_tendsto hγ hW'

end GeneralMultibrot.ActualDLPhysicalWindowTerminal
end
