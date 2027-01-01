/- Genuine target wave lists for every actual chosen periodic
petal of one pruned tree inside the previous outer periodic
flower. Choose the SAME target ring for all petals and the
SAME actual chosen outer FilledEnd. Its twice-return source
cap, mapping degree and nested inclusion are constructed
at their true relative depths. -/
module
public import GeneralMultibrot.ActualDLChosenFilledParentPairAllDepths
public import GeneralMultibrot.ActualDLFixedSewnTargetWaves
public import GeneralMultibrot.ActualDLInnerRingMono
@[expose] public section
noncomputable section
open Set Topology Function Complex
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLFixedSewnTargetWaves GeneralMultibrot.ActualDLPrunedSewnRings
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalFullContinuum (ReflectedOrdinaryEnd)
namespace GeneralMultibrot.ActualDLActualFixedWavePalette
set_option maxHeartbeats 3000000

theorem actual_fixed_target_wave_palette {d p r n:ℕ}(hd:2≤d)(hr:0<r)(hn:n=p*r){c:ℂ}(hc:c∈multibrotSet d)
    (σ:Fin p≃Fin p)(B:Fin p→Set ℂ)(b:Fin p→ℂ)(hb:∀i,b i∈B i)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:Fin p}(hcrit:c∈B i₀)(hCycle:∀i j:Fin p,∃!r:Fin p,((σ:Fin p→Fin p)^[r.val]) i=j)
    {V:Set ℂ}(hVo:IsOpen V)(hVb:Bornology.IsBounded V)(hVc:IsPreconnected V)
    (hBV:∀i,B i⊆V)(hBack:(criticalIter d c)⁻¹'V⊆V)
    (i:Fin p)(A₀:FilledEnd (V\⋃j,B j) (B i))
    (P:MarkedReturnData d n c){y:ℂ}{a b':ℝ}(G:Level (n:=n) hd c y a b' (criticalIter d c ''littleFill P.L))
    (hy:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle a)^(d^n)=phaseAngle a)
    {T:Set ℂ}(hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTL:T⊆B i)(hTA:Attached hd c T)(hTG:T⊆filledJuliaSet d c)
    (hInv:MapsTo ((criticalIter d c)^[n]) T T)
    (hRet:B i∩criticalValueSet d c (n*2)⊆T)
    {ι:Type*}(j:ι→Fin n)
    (hQ:∀i:ι,let Q:=(criticalIter d c)^[(j i).val+1] ''littleFill P.L
      IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧Q⊆T)
    (hStrip:∀i:ι,T∩G.W (j i)⊆(criticalIter d c)^[(j i).val] ''(criticalIter d c ''littleFill P.L))
    {Dmax m:ℕ}(heM:d^(2*r)≤Dmax)(heDy:((d^(2*r):ℕ):ℝ)≤2^m)
    {M:ℝ}(hM:0≤M)(hA:A₀.h⁻¹≤M):
    let Q:ι→Set ℂ:=fun i=>(criticalIter d c)^[(j i).val+1] ''littleFill P.L
    ∃D:RingCoordinates A₀.D (A₀.H ''T),D.h⁻¹≤M∧Nonempty (ReflectedOrdinaryEnd D.theta D.P D.h)∧
      ∃D₀:(i:ι)→RingCoordinates A₀.D (A₀.H ''Q i),
      ∃RD₀:(i:ι)→ReflectedOrdinaryEnd (D₀ i).theta (D₀ i).P (D₀ i).h,
      ∀i:ι,Nonempty (FixedTargetWaves d (D₀ i) D (RD₀ i) M Dmax m):=by
  let f:=criticalIter d c
  let e:=d^(2*r)
  let F:=f^[2*r*p]
  let K:=connectedComponentIn (F⁻¹'B i) (b i)
  let Q:ι→Set ℂ:=fun j₀=>f^[(j j₀).val+1] ''littleFill P.L
  obtain ⟨A,⟨R⟩,⟨I⟩,hBK⟩:=actual_chosen_filled_parent_pair_all_depths hd c σ B b hb hBc hBconn hBf hBn hBd
    hF hcrit hCycle hVo hVb hVc hBV hBack (2*r) i A₀
  have hTime:2*r*p=n*2:=by rw[hn];ring
  have hFun:F=f^[n*2]:=by dsimp[F];rw[hTime]
  let R':MarkedReturn A A₀ (f^[n*2]) e:=hFun ▸ R
  have hK:K=connectedComponentIn ((f^[n*2])⁻¹'B i) (b i):=by dsimp[K];rw[hFun]
  have hCycleRet:((σ:Fin p→Fin p)^[2*r*p]) i=i:=actual_full_cycle_iterate_return σ hCycle (2*r) i
  have hbRet:f^[n*2] (b i)∈B i:=by
    rw[←hTime]
    have hret := actual_cycle_iterate_maps σ B hF (2*r*p) i (hb i)
    rw [hCycleRet] at hret
    exact hret
  have hCV:=actual_periodic_union_contains_critical_values hd c σ B hF hcrit
  have hDis:Disjoint (V\⋃i,B i) (criticalValueSet d c (n*2)):=by
    rw[disjoint_left]
    exact fun z hz hv=>hz.2 (hCV (n*2) hv)
  obtain ⟨D,⟨RD⟩⟩:=actual_sewn_ring_coordinates A₀ hT hTc hTf hTn hTL
  obtain ⟨C₀,hC₀⟩:=actual_filled_cap_ring_coordinates A₀ (hBconn i).isPreconnected (hBf i) (hBn i)
  have hDC:A₀.H ''T⊆A₀.C:=(image_mono hTL).trans A₀.HC.le
  have hDB:D.h⁻¹≤M:=(actual_nested_inner_ring_width hDC (hTn.nonempty.image _) D C₀).trans (by rwa[hC₀])
  have hEach(i':ι):∃D':RingCoordinates A₀.D (A₀.H ''Q i'),∃RD':ReflectedOrdinaryEnd D'.theta D'.P D'.h,
      Nonempty (FixedTargetWaves d D' D RD' M Dmax m):=by
    obtain ⟨hQc,hQconn,hQf,hQn,hQT⟩:=hQ i'
    obtain ⟨D',⟨RD'⟩⟩:=actual_sewn_ring_coordinates A₀ hQc hQconn hQf hQn (hQT.trans hTL)
    exact ⟨D',RD',actual_fixed_periodic_target_waves hc P G hy hAP (j i') rfl A A₀ I
      (hBc i) (hBconn i) (hBf i) (hBn i) hT hTc hTf hTn hQT (hTL.trans hBK) hTL hTA hQn hTG
      (hStrip i') hInv hbRet hK hDis hRet D' D RD' (show 0<e by positivity) heDy heM R' hM hDB⟩
  choose D₀ RD₀ hWaves using hEach
  exact ⟨D,hDB,⟨RD⟩,D₀,RD₀,hWaves⟩

end GeneralMultibrot.ActualDLActualFixedWavePalette
