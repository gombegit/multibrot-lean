/- Actual B8 one-step metric cross disk on the retained full-axis
charts. Relabel a genuine marked child ring by an integer to pin
one common middle point, preserving the precise physical projection
and recording the literal shifted germ. No relative homotopy
claim is made for the shift before actual rank/cap synchronization.
Reconstructed unverified proof. -/
module
public import GeneralMultibrot.ActualB13B8RetainedPhaseProvider
public import GeneralMultibrot.ActualB13CommonMiddleDeckShift
public import GeneralMultibrot.ActualB8CommonCrossDisk
public import GeneralMultibrot.ActualParentChildGlobalEndLink
public import GeneralMultibrot.ActualNextAxisNestedLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_retained_B8_cross_one {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0 < m)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {Hlink C':ℝ}
    (J:ActualNextAxisLink ((V.full (n+1) (T.child n i j)).data.outer)
      ((V.W n i).childH j) Hlink C' ((V.W n i).σ∘(V.W n i).childP j)):
    let A:=V.W n i
    let N:=V.W (n+1) (T.child n i j)
    let M:=(V.full (n+1) (T.child n i j)).data.outer
    ∃τ:EndTransport (A.childP j) N.A.P A.σ (A.childH j) N.A.h,
      ∀u:Fin (T.q (n+1)),∃k:ℤ,∃G:ℂ→ℂ,
        DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤C+C'+π/m∧
        (∀z∈𝔻,N.Φ (G z)=A.Φ z)∧
        (∀z∈S (A.childH j),G ((A.g j).T' z)=M.l u (J.ξ (z+k)))∧
        (∀z∈S (A.childH j),N.p (G ((A.g j).T' z))=N.R.P (τ.T z)):=by
  intro A N M
  let V₀:=(outer d c 1)ᶜ
  let K₀:=T.K n
  let K₁:=T.K (n+1)
  have hK:∀i:Fin (T.p n),∀j:Fin (T.q n),K₁ (T.child n i j)⊆K₀ i:=T.child_subset hc n
  have hGeo:=actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n) (show (0:ℝ) < 1 by norm_num)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n)
  have hDis:Pairwise (Disjoint on K₀):=fun i j hij=>
    ((T.cell n).disjoint hij).mono (hGeo i).2.2.2.2.2.2 (hGeo j).2.2.2.2.2.2
  have hpq:T.p (n+1)>0:=T.p_pos (n+1)
  have hBase:littleFill (T.L (n+1))⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled hpq (T.L (n+1)) (mem_littleCycle.2 ⟨0,hpq,z,hz,by simp⟩)
  have hMap:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    change z∈(criticalIter d c)⁻¹' filledJuliaSet d c
    exact (preimage_filledJuliaSet hd c).symm ▸ hz
  have hBV:∀i,K₀ i⊆V₀:=by
    intro i z hz
    obtain ⟨k,w,hw,rfl⟩:=mem_iUnion.1 hz
    have H:=greenPotential_zero_of_mem_filled hd ((hMap.iterate (k.val*T.p n+i.val+1)) (hBase hw))
    change ¬1≤greenPotential d c ((criticalIter d c)^[k.val*T.p n+i.val+1] w)
    rw[H];norm_num
  obtain ⟨τ⟩:=actual_parent_global_child_end_link K₀ K₁ hK hDis i A.A A.D hBV j N.A.U (A.childEnd j)
  refine ⟨τ,?_⟩
  intro u
  let L:=A.g j
  let l:=M.l u∘J.ξ
  have hld:DifferentiableOn ℂ l (S (A.childH j)):=(M.hAcs u).holo.comp J.diff J.maps
  have hlm:MapsTo l (S (A.childH j)) 𝔻:=(M.hAcs u).maps.comp J.maps
  obtain ⟨w,hw,hwi,hNear⟩:=A.hNear j
  obtain ⟨v,hv,hvi,hNear'⟩:=J.near u
  obtain ⟨k,hwk,hLnear⟩:=actual_common_middle_by_integer_relabel hm (A.hHeight j).1 L hld hlm hw hv hwi hvi hNear hNear'
  let l':ℂ→ℂ:=fun z=>l (z+k)
  have hShift:MapsTo (fun z:ℂ=>z+k) (S (A.childH j)) (S (A.childH j)):=fun z hz=>add_mem hz k
  have hl'd:DifferentiableOn ℂ l' (S (A.childH j)):=hld.comp (by fun_prop) hShift
  have hl'm:MapsTo l' (S (A.childH j)) 𝔻:=hlm.comp hShift
  have hRing:∀z∈S (A.childH j),N.p (l' z)∈𝔻\N.D.ψ '' N.A.C:=by
    intro z hz
    change M.p (M.l u (J.ξ (z+k)))∈𝔻\M.D.ψ '' M.B.C
    rw[(M.hAcs u).proj _ (J.maps (hShift hz))]
    exact M.ring.chart.af.maps (J.maps (hShift hz))
  have hCommon:∀z∈S (A.childH j),A.Φ (L.T' z)=N.Φ (l' z):=by
    intro z hz
    change A.σ (A.p ((A.g j).T' z))=M.B.Q (M.D.φ (M.p (M.l u (J.ξ (z+k)))))
    rw[A.child_proj j _ hz,J.projects u _ (hShift hz)]
    change A.σ (A.childP j z)=A.σ (A.childP j (z+k))
    rw[(A.childEnd j).af.per hz k]
  obtain ⟨G,hGd,hGm,hGnear,hGphys,hGeq,hGown⟩:=
    actual_common_marked_cross_disk_from_parent K₀ K₁ hK hDis i A.A A.D hBV A.cover j N.A N.D
      (fun u=>T.K (n+2) (T.child (n+1) (T.child n i j) u))
      (T.child_subset hc (n+1) (T.child n i j)) N.cover N.R N.hR N.hProj
      L.diff' L.maps' hl'd hl'm hCommon hw (hRing _ hw) hNear hLnear
  have hCal:∀z∈S (A.childH j),M.ring.P (J.ξ z)=N.R.P (τ.T z):=
    actual_calibrated_child_own_ring N.A N.D N.R M.ring N.hR N.hProj
      ((A.childEnd j).af.h_pos) τ J.diff J.maps J.low J.physical
  have hEq:∀z∈S (A.childH j),G (L.T' z)=M.l u (J.ξ (z+k)):=hGeq
  refine ⟨k,G,hGd,hGm,by linarith,hGphys,hEq,?_⟩
  intro z hz
  rw[hEq _ hz]
  change M.p (M.l u (J.ξ (z+k)))=N.R.P (τ.T z)
  rw[(M.hAcs u).proj _ (J.maps (hShift hz)),hCal _ (hShift hz),
    actual_nested_lift_period_int τ.per z hz k]
  exact N.R.chart.af.per (by rw[N.hR];exact τ.m hz) k

end GeneralMultibrot.ActualNormalizedFilledEnd
