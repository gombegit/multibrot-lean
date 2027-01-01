/- The actual long native contact bound is consumed by the same
original fixed-Fat stage registry. The four test-window
memberships are genuine physical terminal consequences, not
new assumed inputs. The auxiliary reference starts at the
exact Fat zero marker; the selected long marker palette has
that identical vertex by its zero field. -/
module
public import GeneralMultibrot.ActualDLH4FatSelectedAttachmentRegions
public import GeneralMultibrot.ActualDLH4FixedFatNoSpiralStageRegistry
public import GeneralMultibrot.ActualDLH4ZeroReferenceNativePhase
public import GeneralMultibrot.ActualDLH4LaggedSelectedContactNative
@[expose] public section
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
open GeneralMultibrot.ActualDLPhysicalMarkContext
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 5000000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_fixed_fat_long_terminal_registry
    {d base b:ℕ}{hd:2≤d}{ED:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd ED c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hED:∀c,ED.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (hb:∀j,T.q j≤b)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (hParent:actualFlower Gn.R.L k⊆actualFlower Gp.R.L i)
    (s:ℕ)(hsDiv:T.q (j+2)∣s)(hsLo:3*T.q (j+2)+10≤s)(hsHi:s<4*T.q (j+2)+10)
    (hD:36<d^s)
    {K Ephys:Set ℂ}{x y:ℂ}
    (hK:K=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gp.R.L i) x)
    (hx:((criticalIter d c)^[towerPeriod base T.q (j+2)*s]) x∈actualFlower Gp.R.L i)
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gn.R.L k) y)
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (hBase:actualFlower Gn.R.L k⊆Ephys)(hEK:Ephys⊆K)
    (A₀:FilledEnd (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'flowerComplement Gp.R.L 1) K)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    (Ret:MarkedReturn A₀ Bprev ((criticalIter d c)^[towerPeriod base T.q (j+2)*s]) (d^(s*T.q (j+1))))
    (Bnext:∀r:Fin (towerPeriod base T.q (j+3)),FilledEnd (flowerComplement Ga.R.L 1) (actualFlower Ga.R.L r))
    {M:ℝ}(hM:0≤M)(hMprev:Bprev.h⁻¹≤M)(hMnext:(Bnext Ga.center).h⁻¹≤M)
    (Aold:RingCoordinates A₀.D (A₀.H ''actualFlower Gn.R.L k))
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))
    (N:NativeReturnData (d:=d) (t:=towerPeriod base T.q (j+2)*s) (e:=d^s) (c:=c) A₀ Anew Aold)
    (RD:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (R₀:ReflectedOrdinaryEnd N.source.theta N.source.P N.source.h)
    (R₁:ReflectedOrdinaryEnd N.target.theta N.target.P N.target.h)
    {u:ℂ}(Γ:Path ((F.C k).H.symm ((F.fat k).V (s+1)).x) u)
    (hΓ:∀t:I,0<t→Γ t∈Ephysᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩))
    {η₀:ℝ}(hOrd:Tendsto (Anew.theta∘A₀.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η₀)))
    {J:ℂ→ℂ}(Jm:MapsTo J (S Anew.h) (S Aold.h))(Je:∀z∈S Anew.h,Aold.P (J z)=Anew.P z)
    {ι:Type*}(Y:ι→ℂ)(g ξ:ι→ℝ→ℂ)(η:ι→ℝ)
    (hy:∀a,Y a∈Ephys)
    (hC:∀a,ContinuousOn (g a) (Icc 0 1)∧
      (∀t∈Ipar,ξ a t∈S Anew.h∧g a t=J (ξ a t))∧
      Tendsto (ξ a) (𝓝[>] (0:ℝ)) (𝓝 (η a:ℂ))∧
      g a 0∈S Aold.h∧Aold.P (g a 0)=A₀.H (Y a)∧
      |N.ν (η a)-N.ν η₀|≤(18:ℝ)):
    ∃Wf:Set ℂ,∃Gf:FiniteFatPrefixGeometry hd c Wf (actualFlower Gn.R.L k),
      Ephys⊆Wf∧
      (∀a,∀l,Y a∈closure (Gf.V l).reg)∧
      Nonempty (OriginalNoSpiralSourceRegistry A₀ Gf M (degreeMax d b) (dyadicMax d b)
        (d^(s*T.q (j+1))) (registryMax d b)):=by
  classical
  have hq:2≤T.q (j+2):=(T.stage (j+2)).S.q_ge
  obtain ⟨W⟩:=actual_original_long_window F k hq hsLo hE hBase (Gn.compact k) (Gn.conn k) (Gn.nontrivial k).nonempty hD
  obtain ⟨hEG,_,_⟩:=actual_H4_fat_selected_attachment_regions hc.1 F k (lt_of_lt_of_le (by decide : 0 < 2) hq) A₀ hEK hE hBase hEc hEp
    (Gn.compact k) (Gn.conn k) (Gn.global k)
  let Γ':Path (W.P ⟨0,by omega⟩).x u:=Γ.cast W.zero rfl
  have hΓ':∀t:I,0<t→Γ' t∈Ephysᶜ:=hΓ
  have hΓi':InjOn Γ' (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=hΓi
  have hOrd':Tendsto (Anew.theta∘A₀.H∘Γ'.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η₀)):=hOrd
  obtain ⟨a₀,ha₀,hZero⟩:=actual_H4_zero_reference_native_phase W hc.1 A₀ hEc hEG Anew Aold N RD R₀
    Γ' hΓ' hΓi' hOrd'
  have hDeep:∀a,Y a∈closure ((F.fat k).W (2*T.q (j+2)+2)).S.reg:=by
    intro a
    obtain ⟨gc,hg,hη,hg0,hV,hNear⟩:=hC a
    have hWin:=actual_H4_native_long_window_terminal hc.1 hD A₀ hEc hEG (Gn.compact k) (Gn.global k)
      Anew Aold N RD R₀ R₁ W.Base W.baseMember W.P W.W W.pinj W.marks W.pW W.Wmem W.material W.ordered W.oneTurn
      W.right W.left W.power ha₀ hZero Jm Je gc hg hη (hy a) hg0 hV hNear
    exact W.deepest (Y a) (hy a) hWin
  obtain ⟨Tr,Bbase,hBbase,Gf,hWindow,hReg⟩:=actual_H4_fixed_fat_original_no_spiral_stage_registry
    Gp Gn Ga F hED hc hb k i hParent s hsDiv hsLo hsHi hK hx hE hBase
    ((Gn.nontrivial k).nonempty.mono hBase) hEK A₀ Bprev Ret Bnext hM hMprev hMnext
  have hEw:Ephys⊆K∩((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'Tr.Tf:=fun z hz=>
    ⟨hEK hz,Tr.baseRetained (connectedComponentIn_subset (((criticalIter d c)^[towerPeriod base T.q (j+2)*s])⁻¹'actualFlower Gn.R.L k) y (hE ▸ hz))⟩
  subst Bbase
  exact ⟨_,Gf,hEw,fun a=>hWindow (Y a) (hy a) (hDeep a),hReg⟩

end GeneralMultibrot.ActualALMeasuredSelection
