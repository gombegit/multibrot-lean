/- Uniformly thick connected physical core built from the genuine
return disk chart and actual closed ordinary child disks. Every
small metric ball in this core stays in the true ambient reservoir. -/
module
public import GeneralMultibrot.ActualClosedOrdinaryDiskFull
public import GeneralMultibrot.ActualDiskChartCoreGeometry
public import GeneralMultibrot.ActualReturnAnalyticCollars
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualReturnAnalyticCollars
open GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_thick_physical_core {q:ℕ}(hq:2≤q)
    {U S:Set ℂ}{Y:Fin q→Set ℂ}
    (hY:∀i,IsCompact (Y i))(hYc:∀i,IsPreconnected (Y i))(hYn:∀i,(Y i).Nontrivial)
    {φ θ:Fin q→ℂ→ℂ}(E:∀i,ExteriorPair (Y i) (φ i) (θ i))
    {b:ℂ}(C:DiskCoordinates U b)
    {t T r:ℝ}(ht:0<t)(htT:t<T)(hT:T<1)(hr:1<r)
    (hIn:∀i,closedOrdinaryDisk (Y i) (θ i) r⊆C.φ '' ball (0:ℂ) t)
    (hDis:∀i j,i≠j → Disjoint (closedOrdinaryDisk (Y i) (θ i) r) (closedOrdinaryDisk (Y j) (θ j) r))
    (hSafe:U\⋃i,Y i⊆S)
    {s α β δ L:ℝ}(hs:0<s)(hα:0<α)(hβ:0<β)(hδ:0<δ)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    (hαs:α*s≤‖deriv C.φ 0‖)(hβs:‖deriv C.φ 0‖≤β*s)
    (hDiam:∀i,δ*s≤Metric.diam (Y i)):
    let Core:= (C.φ '' ball (0:ℂ) t)\⋃i,closedOrdinaryDisk (Y i) (θ i) r
    let gap:=((T-t)/2)*((1-t)/(1+t)^3)/4
    let ε:=Real.exp (-(2*π*roundEnergyBound r L+1))
    let μ:=min (gap*α) (δ*ε/2)
    IsPreconnected Core∧0<μ∧
      (∀z∈Core,ball z (μ*s)⊆S)∧
      (∀z∈Core,dist z b≤(β/(1-T)^2)*s):=by
  intro Core gap ε μ
  let V:=C.φ '' ball (0:ℂ) t
  let A:=fun i:Fin q=>closedOrdinaryDisk (Y i) (θ i) r
  have ht1:t<1:=htT.trans hT
  have hVGeo:=actual_analytic_subdisk C (show t∈Ioo (0:ℝ) 1 from ⟨ht,ht1⟩)
  have hVJ:TauCeti.IsJordanDomain V:=
    ⟨hVGeo.1,⟨⟨b,⟨0,mem_ball_self ht,C.φ0⟩⟩,hVGeo.2.1⟩,
      hVGeo.2.2.1.isBounded.subset subset_closure,hVGeo.2.2.2.2.2.2.1⟩
  have hA:=fun i=>actual_closed_ordinary_disk (hY i) (hYc i) (hYn i).nonempty (E i) hr
  have hAn:∀i,(A i).Nontrivial:=fun i=>(hYn i).mono (hA i).2.2
  have hH:PhysicalHoles V A:=⟨hq,hVJ.isOpen,fun i=>(hA i).1,hIn,hDis⟩
  have hC:IsPreconnected Core:=physical_domain_preconnected hH hVJ.isSimplyConnected
    (fun i=>(hA i).2.1) (fun i=>actual_closed_ordinary_disk_full (E i) hr) hAn
  have hgap:0<gap:=by
    dsimp[gap]
    have h1:0<T-t:=sub_pos.2 htT
    have h2:0<1-t:=sub_pos.2 ht1
    positivity
  have hε:0<ε:=Real.exp_pos _
  have hμ:0<μ:=lt_min (mul_pos hgap hα) (by positivity)
  have hGeo:=actual_disk_chart_compact_subdisk_geometry C ht.le htT hT
  refine ⟨hC,hμ,?_,?_⟩
  · intro z hz w hw
    obtain ⟨v,hv,hzv⟩:=hz.1
    have hvN:‖v‖≤t:=(mem_ball_zero_iff.1 hv).le
    have hRad:μ*s≤gap*‖deriv C.φ 0‖:=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans
        (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hαs hgap.le)
    have hwU:w∈U:=by
      have hwI:w∈C.φ '' ball (0:ℂ) T:=hGeo.1 v hvN
        ((ball_subset_ball hRad) (by rwa [hzv] ))
      obtain ⟨u,hu,rfl⟩:=hwI
      exact C.φb.mapsTo (ball_subset_ball hT.le hu)
    apply hSafe
    refine ⟨hwU,?_⟩
    intro hYw
    obtain ⟨i,hi⟩:=mem_iUnion.1 hYw
    have hzOut:z∉roundInside (Y i) (θ i) r:=by
      intro H
      apply hz.2
      refine mem_iUnion.2 ⟨i,?_⟩
      rw [ordinaryNorm_roundInside_eq hr] at H
      exact (show ordinaryNorm (Y i) (θ i) z<r from H).le
    have hSep:=actual_round_inside_metric_separation (hY i) (hYc i) (hYn i).nonempty (E i) hr hL0 hL
    have hd:=actual_collar_external_center_separation hε hSep hi hzOut
    have hLow:μ*s≤dist w z:=by
      calc
        _≤(δ*ε/2)*s:=mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
        _=ε/2*(δ*s):=by ring
        _≤ε/2*Metric.diam (Y i):=mul_le_mul_of_nonneg_left (hDiam i) (by positivity)
        _≤_:=hd
    exact (not_lt_of_ge hLow) (mem_ball.1 hw)
  · intro z hz
    obtain ⟨v,hv,rfl⟩:=hz.1
    calc _≤‖deriv C.φ 0‖/(1-T)^2:=hGeo.2 v (ball_subset_ball htT.le hv)
         _≤(β*s)/(1-T)^2:=div_le_div_of_nonneg_right hβs (sq_nonneg _)
         _=β/(1-T)^2*s:=by ring

end GeneralMultibrot.ActualCircleEnergySeparation
