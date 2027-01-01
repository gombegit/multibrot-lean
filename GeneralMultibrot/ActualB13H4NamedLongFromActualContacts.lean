/- The long branch of the chosen two-depth decision produces
the final uniform VerifiedRecordData from SAME completed named
physical contacts, SAME original Fat packet and earlier cap.
Uniform width and registry count are derived by the genuine
fixed Fat long obstacle geometry, not assumed. -/
module
public import GeneralMultibrot.ActualB13H4ExactNamedContactReindex
public import GeneralMultibrot.ActualDLH4FixedFatLongTerminalRegistry
public import GeneralMultibrot.ActualDLH4LongRecordSameRegistry
public import GeneralMultibrot.ActualB13H4NamedLongRecord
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

theorem actual_H4_named_long_from_actual_contacts
    {d base bnd:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {Twr:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData Twr j)(Gn:StageCyclicData Twr (j+1))(Ga:StageCyclicData Twr (j+2))
    (Fat:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(hb:∀n,Twr.q n≤bnd)
    (ph:Fin (towerPeriod base Twr.q (j+2)))(par:Fin (towerPeriod base Twr.q (j+1)))
    (hParent:actualFlower Gn.R.L ph⊆actualFlower Gp.R.L par)
    (s:ℕ)(hsDiv:Twr.q (j+2)∣s)(hsLo:3*Twr.q (j+2)+10≤s)(hsHi:s<4*Twr.q (j+2)+10)
    {K Ephys:Set ℂ}{x y:ℂ}
    (hK:K=connectedComponentIn (((criticalIter d c)^[towerPeriod base Twr.q (j+2)*s])⁻¹'actualFlower Gp.R.L par) x)
    (hx:((criticalIter d c)^[towerPeriod base Twr.q (j+2)*s]) x∈actualFlower Gp.R.L par)
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod base Twr.q (j+2)*s])⁻¹'actualFlower Gn.R.L ph) y)
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (hBaseE:actualFlower Gn.R.L ph⊆Ephys)(hEK:Ephys⊆K)
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base Twr.q (j+2)*s])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L par))
    (Ret:MarkedReturn A₀ Bprev ((criticalIter d c)^[towerPeriod base Twr.q (j+2)*s]) (d^(s*Twr.q (j+1))))
    (Bnext:∀r:Fin (towerPeriod base Twr.q (j+3)),FilledEnd (flowerComplement Ga.R.L 1) (actualFlower Ga.R.L r))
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
    {W δ:ℝ}(hW₀:0≤W)(hδ:0≤δ)(hReservoir:Bprev.h⁻¹≤W)(hNext:(Bnext Ga.center).h⁻¹≤W)
    (Aold:RingCoordinates A₀.D (A₀.H ''actualFlower Gn.R.L ph))
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Nat:NativeReturnData (d:=d) (t:=towerPeriod base Twr.q (j+2)*s) (e:=d^s) (c:=c) A₀ Anew Aold)
    (RD:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (R₀:ReflectedOrdinaryEnd Nat.source.theta Nat.source.P Nat.source.h)
    (R₁:ReflectedOrdinaryEnd Nat.target.theta Nat.target.P Nat.target.h)
    (hR:Aold.h⁻¹≤(degreeMax d bnd:ℝ)*W)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    (hN:N a.e=𝓝ˢ (R.H ''Ephys))
    {u:ℂ}(Γ:Path ((Fat.C ph).H.symm ((Fat.fat ph).V (s+1)).x) u)
    (hΓ:∀t:I,0<t→Γ t∈Ephysᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩))
    {η₀:ℝ}(hOrd:Tendsto (Anew.theta∘A₀.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η₀)))
    {Jn:ℂ→ℂ}(Jnm:MapsTo Jn (S Anew.h) (S Aold.h))
    (Jne:∀z∈S Anew.h,Aold.P (Jn z)=Anew.P z)
    (xRaw ηRaw:TL→ℝ)(hNear:∀v:TL,|Nat.ν (ηRaw v)-Nat.ν η₀|≤(18:ℝ))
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
  have hq:2≤Twr.q (j+2):=(Twr.stage (j+2)).S.q_ge
  have hD:36<d^s:=by
    have hs:6≤s:=by omega
    calc
      36<2^6:=by norm_num
      _≤d^6:=_root_.Nat.pow_le_pow_left hd _
      _≤d^s:=_root_.Nat.pow_le_pow_right (by omega) hs
  have hb₀:0<bnd:=by have hBound:=hb (j+2);omega
  have hTime:=actual_uniform_relative_time_bound hb₀ (hb (j+1)) (hb (j+2)) (hb (j+3)) hsHi.le
  obtain ⟨heM,_⟩:=actual_relative_dyadic_bound (d:=d) (by omega) hTime.1
  have hPre:∀v:{v:TL // Full G J v},∃y:ℂ,∃g ξ:ℝ→ℂ,
    y∈Ephys∧(G v.val).v (G v.val).s=R.H y∧ContinuousOn g (Icc 0 1)∧
    (∀t∈Ipar,ξ t∈S Anew.h∧g t=Jn (ξ t))∧
    Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw v.val:ℂ))∧
    g 0∈S Aold.h∧Aold.P (g 0)=A₀.H y∧|Nat.ν (ηRaw v.val)-Nat.ν η₀|≤(18:ℝ):=by
    intro v
    obtain ⟨Z,y,hy,hyoff,hV,hP,hZ,hX,g,ξ,gc,hg,hgS,hPair,hC,hLim⟩:=hContact v.val v.property
    exact ⟨y,g,ξ,hy,hV,gc,hPair,hLim,hgS,(by rw [hg,hP]),hNear _⟩
  choose Yf gf ξf hYf hVf hgc hPair hLim hS hP hBand using hPre
  obtain ⟨Wf,Gf,hEw,hWindow,⟨Reg⟩⟩:=actual_H4_fixed_fat_long_terminal_registry Gp Gn Ga Fat hED hc hb
    ph par hParent s hsDiv hsLo hsHi hD hK hx hE hEc hEp hBaseE hEK A₀ Bprev Ret Bnext
    hW₀ hReservoir hNext Aold Anew Nat RD R₀ R₁ Γ hΓ hΓi hOrd Jnm Jne
    Yf gf ξf (fun v=>ηRaw v.val) hYf (fun v=>⟨hgc v,hPair v,hLim v,hS v,hP v,hBand v⟩)
  obtain ⟨Reg',hReg'⟩:=actual_H4_reindex_same_long_registry Pal.earlierDomain A₀ Gf Reg
  have hWin:∀v:TL,Full G J v→∀y∈Ephys,(G v).v (G v).s=R.H y→∀l,y∈closure (Gf.V l).reg:=by
    intro v hv y _ he l
    let z:{v:TL // Full G J v}:=⟨v,hv⟩
    have hy:y=Yf z:=R.H.injective (he.symm.trans (hVf z))
    rw [hy]
    exact hWindow z l
  exact actual_H4_named_long_record (hd:=hd) (bnd:=bnd) hc.1 Pal T Inc HS HT C₁ C₂ hSq M hW qi hBase TL hTL
    Seed G hG (Gn.compact ph) (hBaseE.trans hEK) J Mid hEc hEw hN Gf heM hW₀ hδ Reg' Aold hR hMass hWin

end GeneralMultibrot.ActualALMeasuredSelection
