/- The short branch of the chosen two-depth decision produces
the final uniform VerifiedRecordData from SAME completed named
physical contacts, SAME original Fat packet and earlier cap.
Uniform width and registry count are derived by the genuine
fixed Fat short obstacle geometry, not assumed. -/
module
public import GeneralMultibrot.ActualB13H4ExactNamedContactReindex
public import GeneralMultibrot.ActualDLH4FixedFatShortStagePrior
public import GeneralMultibrot.ActualB13H4NamedShortRecord
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex MeasureTheory unitInterval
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
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 5400000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_named_short_from_actual_contacts
    {d base bnd:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {Twr:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData Twr j)(Gn:StageCyclicData Twr (j+1))(Ga:StageCyclicData Twr (j+2))
    (Fat:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(hb:∀n,Twr.q n≤bnd)
    (ph:Fin (towerPeriod base Twr.q (j+2)))(par:Fin (towerPeriod base Twr.q (j+1)))
    (hParent:actualFlower Gn.R.L ph⊆actualFlower Gp.R.L par)
    {K Ephys:Set ℂ}{x y:ℂ}
    (hK:K=connectedComponentIn (((criticalIter d c)^[towerPeriod base Twr.q (j+2)])⁻¹'actualFlower Gp.R.L par) x)
    (hx:((criticalIter d c)^[towerPeriod base Twr.q (j+2)]) x∈actualFlower Gp.R.L par)
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod base Twr.q (j+2)])⁻¹'actualFlower Gn.R.L ph) y)
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (hBaseE:actualFlower Gn.R.L ph⊆Ephys)(hEK:Ephys⊆K)
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base Twr.q (j+2)])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L par))
    (Ret:MarkedReturn A₀ Bprev ((criticalIter d c)^[towerPeriod base Twr.q (j+2)]) (d^(Twr.q (j+1))))
    {Y KR V L YT KT:Set ℂ}{R:FilledEnd Y KR}
    (Pal:CoherentDoubleSewnPalette R A₀ V L)(T:FilledEnd YT KT)(Inc:NestedInclusion R T)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {a:Arc P h}{b:Arc Q k}{f:ℂ→ℂ}
    (HS:Sys YS N P h)(HT:Sys YC N' Q k)
    (C₁:MarkedCoverIso (P a.e) (Q b.e) f (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) f (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (M:MarkedFlower HT b)(hW:5<M.R.W){q:ℂ→ℂ}
    (qi:InjOn q (Bx (M.R.W-2)))(hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    (TL:Set ℝ)(hTL:TL⊆Ioo 0 (M.R.W-2))
    (Seed:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=actualFlower Gn.R.L ph)
      (reindexFilled Pal.oldDomain Pal.oldCap R) T
      (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl Inc) Pal.C)
    (G:TL→SelectedLaggedPrefix (reindexFilled Pal.oldDomain Pal.oldCap R) T
      (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl Inc) Pal.C Seed)
    (hG:∀x,(G x).x=x.val)
    (J:∀x,LiteralSecondPrefix (G x))
    (Mid:∀x,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G x).v) C₁ M (G x).s)
    {W δ:ℝ}(hW₀:0≤W)(hδ:0≤δ)(hReservoir:Bprev.h⁻¹≤W)
    (Aold:RingCoordinates A₀.D (A₀.H ''actualFlower Gn.R.L ph))
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Nat:NativeReturnData (d:=d) (t:=towerPeriod base Twr.q (j+2)) (e:=d) (c:=c) A₀ Anew Aold)
    (hR:Aold.h⁻¹≤(degreeMax d bnd:ℝ)*W)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    {Jn:ℂ→ℂ}(Jnd:DifferentiableOn ℂ Jn (S Anew.h))(Jnm:MapsTo Jn (S Anew.h) (S Aold.h))
    (Jni:InjOn Jn (S Anew.h))(Jne:∀z∈S Anew.h,Aold.P (Jn z)=Anew.P z)
    (Jnp:∀z∈S Anew.h,Jn (z+1)=Jn z+1)
    (JnIm:Jn '' S Anew.h=S Aold.h∩(Aold.P ⁻¹'(A₀.H ''Ephys))ᶜ)
    {a₀:ℝ}{w₀:ℂ}(hOcc:MixedContactLabel (T:=A₀.H ''Ephys) Aold RA a₀ w₀)(hw₀:w₀∈S Aold.h)
    {g₀ ξ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,ξ₀ t∈S Anew.h∧g₀ t=Jn (ξ₀ t))
    (hC₀:ContactWitness Aold.h Anew.h Jn a₀ (g₀ 0))
    {η₀:ℝ}(hη₀:Tendsto ξ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    (xRaw ηRaw:TL→ℝ)
    (hSp:∀v:TL,(17<xRaw v-a₀∧Nat.ν (ηRaw v)-Nat.ν η₀≤xRaw v-a₀+1)∨
      (xRaw v-a₀< -17∧xRaw v-a₀-1≤Nat.ν (ηRaw v)-Nat.ν η₀))
    (hContact:∀v:TL,Full G J v→
      ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold RA
        (smoothCurve (Pal.emb.G∘(J v).L.g) (Pal.emb.Gd.continuousOn.comp (J v).L.gd.continuousOn (J v).L.gm)),
      ∃y∈Ephys,y∉actualFlower Gn.R.L ph∧(G v).v (G v).s=R.H y∧Aold.P (Z.g 1)=A₀.H y∧
        Z.g 1∈S Aold.h∧Z.x=xRaw v∧∃g ξ:ℝ→ℂ,ContinuousOn g (Icc 0 1)∧
        g 0=Z.g 1∧g 0∈S Aold.h∧(∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g 0)∧Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw v:ℂ))):
    Nonempty (VerifiedRecordData (M.R.W-2) W δ (registryMax d bnd)
      (degreeMax d bnd) (dyadicMax d bnd) (3*(degreeMax d bnd:ℝ))):=by
  classical
  have hb₀:0<bnd:=by
    have hq:2≤Twr.q (j+1):=(Twr.stage (j+1)).S.q_ge
    have hBound:=hb (j+1)
    omega
  have hTime:=actual_uniform_relative_time_bound (s:=1) hb₀ (hb (j+1)) (hb (j+2)) (hb (j+3)) (by omega)
  have hSmall:Twr.q (j+1)≤localTimeMax bnd:=by simpa only[one_mul] using hTime.1
  obtain ⟨heM,hdy⟩:=actual_relative_dyadic_bound (d:=d) (by omega) hSmall
  have heDy:((d^(Twr.q (j+1)):ℕ):ℝ)≤2^(dyadicMax d bnd):=
    (show ((d^(Twr.q (j+1)):ℕ):ℝ)≤(degreeMax d bnd:ℝ) by exact_mod_cast heM).trans hdy
  have hWave:2*(Twr.q (j+1)*Twr.q (j+2))≤localTimeMax bnd:=by simpa only[_root_.Nat.mul_assoc] using hTime.2.1
  obtain ⟨hWaveM,_⟩:=actual_relative_dyadic_bound (d:=d) (by omega) hWave
  have hWaveDy:((d^(2*(Twr.q (j+1)*Twr.q (j+2))):ℕ):ℝ)≤2^(dyadicMax d bnd):=
    (show ((d^(2*(Twr.q (j+1)*Twr.q (j+2))):ℕ):ℝ)≤(degreeMax d bnd:ℝ) by exact_mod_cast hWaveM).trans hdy
  have hH4:∀γ∈smoothProjectedFamily Pal.emb.Gd (fullSource G J),
      ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold RA γ,∃g ξ:ℝ→ℂ,∃η:ℝ,
        ContinuousOn g (Icc 0 1)∧(∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g 0)∧Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
        ((17<Z.x-a₀∧Nat.ν η-Nat.ν η₀≤Z.x-a₀+1)∨
          (Z.x-a₀< -17∧Z.x-a₀-1≤Nat.ν η-Nat.ν η₀)):=by
    apply actual_H4_literal_projected_full_family G J (reindexFilled Pal.earlierDomain rfl A₀) Pal.emb
    intro v hv
    obtain ⟨Z,y,hy,hyoff,hV,hP,hZ,hX,g,ξ,gc,hg,hgS,hPair,hC,hLim⟩:=hContact v hv
    exact ⟨Z,g,ξ,ηRaw v,gc,hPair,hC,hLim,hX.symm ▸ hSp v⟩
  obtain ⟨Side,hSide,hSidew,hPrior⟩:=actual_H4_fixed_fat_short_stage_prior (b:=bnd) Gp Gn Ga Fat hED hc ph par
    hParent hK hx hE hEc hEp hBaseE hEK A₀ Bprev Ret heM heDy hWaveM hWaveDy hW₀ hReservoir
    Aold Anew RA Nat Jnd Jnm Jni Jne Jnp JnIm hOcc hw₀ gc₀ hg₀ hC₀ hη₀
    (smoothProjectedFamily Pal.emb.Gd (fullSource G J)) hH4
  exact actual_H4_named_short_record (hd:=hd) (bnd:=bnd) Pal T Inc HS HT C₁ C₂ hSq M hW qi hBase TL hTL
    Seed G hG (Gn.compact ph) (hBaseE.trans hEK) J Mid heM hW₀ hδ Aold hR hMass ⟨Side,hSide,hSidew,hPrior⟩

end GeneralMultibrot.ActualALMeasuredSelection
