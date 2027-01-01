/- SOURCE ONLY. Choose the returned-beta cross once from the actual
selected child mark Smark and common-middle point, keeping its very
same low path. Parameters i,j specialize to the zero parent and zero
child of the retained B10 round. No independent B8 relabeling. -/
/- Actual B8 one-step metric cross disk on the retained full-axis
charts. Relabel a genuine marked child ring by an integer to pin
one common middle point, preserving the precise physical projection
and recording the literal shifted germ. No relative homotopy
claim is made for the shift before actual rank/cap synchronization.
Reconstructed unverified proof. -/
module
public import GeneralMultibrot.ActualB13B8RetainedPhaseProvider
public import GeneralMultibrot.ActualSelectedChildAxisData
public import GeneralMultibrot.ActualB13SinglePhysicalPin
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

theorem actual_B13_retained_beta_cross_once {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {Hlink C' Emax:ℝ}
    (J:ActualNextAxisLink ((V.full (n+1) (T.child n i j)).data.outer)
      ((V.W n i).childH j) Hlink C' ((V.W n i).σ∘(V.W n i).childP j))
    {β:ℝ}{Γ zret:ℝ→ℂ}
    (Smark:ActualSelectedChildAxisData ((V.full (n+1) (T.child n i j)).data.outer) J β Γ)
    (hΓ:∀ᶠ t in 𝓝[>] (0:ℝ),Γ t∈S ((V.W n i).childH j))
    (hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻)
    (hΓret:∀ᶠ t in 𝓝[>] (0:ℝ),Γ t=((V.W n i).g j).T (zret t))
    {w:ℂ}(hw:w∈S ((V.W n i).childH j))
    (hMiddle:dd 0 (((V.W n i).g j).T' w)≤Emax∧dd 0 (Smark.B w)≤Emax):
    let A:=V.W n i
    let N:=V.W (n+1) (T.child n i j)
    ∃G₀:ℂ→ℂ,DifferentiableOn ℂ G₀ 𝔻∧MapsTo G₀ 𝔻 𝔻∧
      dd 0 (G₀ 0)≤Emax+Emax∧
      (∀z∈𝔻,N.Φ (G₀ z)=A.Φ z)∧
      EqOn (G₀∘(A.g j).T') Smark.B (S (A.childH j))∧
      MapsTo (N.p∘G₀) 𝔻 (𝔻\N.D.ψ '' N.A.C)∧
      Tendsto (fun t=>G₀ (zret t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  intro A N
  let M:=(V.full (n+1) (T.child n i j)).data.outer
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
  have hStrip:=actual_embedded_marked_strip_holo Smark.embed
  have hRing:∀z∈S (A.childH j),N.p (Smark.B z)∈𝔻\N.D.ψ '' N.A.C:=by
    intro z hz
    change M.p (Smark.B z)∈𝔻\M.D.ψ '' M.B.C
    rw[Smark.eq _ hz,Smark.L.proj _ (J.maps hz)]
    exact M.ring.chart.af.maps (J.maps hz)
  have hCommon:∀z∈S (A.childH j),A.Φ ((A.g j).T' z)=N.Φ (Smark.B z):=by
    intro z hz
    change A.σ (A.p ((A.g j).T' z))=M.B.Q (M.D.φ (M.p (Smark.B z)))
    rw[A.child_proj j _ hz]
    exact (Smark.proj _ hz).symm
  obtain ⟨G₀,hGd,hGm,hBound,hPhysical,hEq,hOwnRing⟩:=
    actual_common_marked_cross_disk_from_parent K₀ K₁ hK hDis i A.A A.D hBV A.cover j N.A N.D
      (fun u=>T.K (n+2) (T.child (n+1) (T.child n i j) u))
      (T.child_subset hc (n+1) (T.child n i j)) N.cover N.R N.hR N.hProj
      (A.g j).diff' (A.g j).maps' hStrip.1 hStrip.2 hCommon hw (hRing _ hw) hMiddle.1 hMiddle.2
  exact ⟨G₀,hGd,hGm,hBound,hPhysical,hEq,hOwnRing,
    actual_B13_Gzero_low_from_retained_gamma (A.g j) hΓ hret hΓret hEq Smark.low⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
