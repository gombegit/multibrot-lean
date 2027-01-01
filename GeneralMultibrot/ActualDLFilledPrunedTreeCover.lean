/- The genuine filled-cap return remains an actual annular covering
of its pruned physical target tree and the ENTIRE selected inverse
tree. Exact degree is preserved from the true original cap return;
all relevant critical values are retained in the target tree.
This works in sewn ψ-PL coordinates, not just plane inclusion. -/
module
public import GeneralMultibrot.ActualDLSelectedCapTreeInverse
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.ActualFilledReturnExactHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualDLFilledPrunedTreeCover
set_option maxHeartbeats 2150000

/-- Exact full physical tree preimage in the actual sewn source cap.
The cap projection is injective only on the compact mark; that is
sufficient to identify the complete preimage. -/
theorem actual_filled_cap_pruned_preimage_eq {d t e:ℕ}{c:ℂ}
    {Y Y' K L:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    {T:Set ℂ}(hTL:T⊆L):
    A.D∩R.G⁻¹'(B.H ''T)=A.H ''(K∩((criticalIter d c)^[t])⁻¹'T):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  have hTC:B.H ''T⊆B.C:=(image_mono hTL).trans B.HC.le
  have hQH_A:∀z∈K,A.Q (A.H z)=z:=fun z hz=>A.QH (A.KV hz)
  have hQH_B:∀z∈L,B.Q (B.H z)=z:=fun z hz=>B.QH (B.KV hz)
  ext z;constructor
  · rintro ⟨hz,hGz⟩
    have hzC:z∈A.C:=by by_contra h;exact (R.ann ⟨hz,h⟩).2 (hTC hGz)
    obtain ⟨v,hv,he⟩:=A.HC.symm ▸ hzC
    obtain ⟨w,hw,hwe⟩:=hGz
    have hF:F v=w:=by
      have h1:=R.rel z hz
      rw[←hwe,hQH_B _ (hTL hw),←he,hQH_A _ hv] at h1
      exact h1.symm
    exact ⟨v,⟨hv,by change F v∈T;rw[hF];exact hw⟩,he⟩
  · rintro ⟨v,hv,rfl⟩
    have hvC:A.H v∈A.C:=A.HC ▸ mem_image_of_mem _ hv.1
    have hvD:A.H v∈A.D:=A.CD hvC
    have hFt:F v∈T:=hv.2
    have hGC:R.G (A.H v)∈B.C:=R.cap hvC
    have hHC:B.H (F v)∈B.C:=hTC (mem_image_of_mem _ hFt)
    have he:B.H (F v)=R.G (A.H v):=by
      apply B.Qcap.injOn hHC hGC
      rw[hQH_B _ (hTL hFt),R.rel _ hvD,hQH_A _ hv.1]
    exact ⟨hvD,⟨F v,hFt,he⟩⟩

/-- Genuine pruned-tree annular covering of the chosen actual
filled cap rings. The source physical W is the ENTIRE selected
inverse T, whose connectivity/fullness is separate actual geometry.
Target T retains every physical postcritical value inside L.
Degree e is literally the MarkedReturn cap degree. -/
theorem actual_filled_pruned_tree_return_cover {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)(he:0<e)
    (hW:W=K∩((criticalIter d c)^[t])⁻¹'T)(hWC:IsCompact W)
    (hTL:T⊆L)(hTC:IsCompact T)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hRet:L∩criticalValueSet d c t⊆T)
    (C:RingCoordinates A.D (A.H ''W))(D:RingCoordinates B.D (B.H ''T)):
    Nonempty (ActualWaveReturnCover C D R.G e):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let X:=A.H ''W
  let Z:=B.H ''T
  have hXC:IsCompact X:=hWC.image A.H.continuous
  have hZC:IsCompact Z:=hTC.image B.H.continuous
  have hXA:X⊆A.C:=(image_mono (hW ▸ (inter_subset_left:K∩F⁻¹'T⊆K))).trans A.HC.le
  have hZB:Z⊆B.C:=(image_mono hTL).trans B.HC.le
  have hXD:X⊆A.D:=hXA.trans A.CD
  have hZD:Z⊆B.D:=hZB.trans B.CD
  have hExact:A.D∩R.G⁻¹'Z=X:=by dsimp[X,Z];rw[hW];exact actual_filled_cap_pruned_preimage_eq A B R hTL
  have hMap:MapsTo R.G X Z:=fun z hz=>(hExact.symm ▸ hz).2
  have hAvoid:∀z∈B.D\Z,B.Q z∉criticalValueSet d c t:=by
    intro z hz hCVz
    by_cases hzC:z∈B.C
    · have hzL:B.Q z∈L:=B.Qcap.mapsTo hzC
      have hzT:B.Q z∈T:=hRet ⟨hzL,hCVz⟩
      have hBz:B.H (B.Q z)∈B.C:=hZB (mem_image_of_mem _ hzT)
      have he':B.H (B.Q z)=z:=B.Qcap.injOn hBz hzC (B.QH (B.KV hzL))
      exact hz.2 ⟨B.Q z,hzT,he'⟩
    · exact disjoint_left.1 hCV (B.exterior ⟨hz.1,hzC⟩) hCVz
  have hDomEq:A.D∩R.G⁻¹'(B.D\Z)=A.D\X:=by
    ext z;constructor
    · rintro ⟨hz,hFz⟩;exact ⟨hz,fun h=>hFz.2 (hMap h)⟩
    · rintro ⟨hz,hn⟩;exact ⟨hz,R.maps hz,fun h=>hn (hExact ▸ (show z∈A.D∩R.G⁻¹'Z from ⟨hz,h⟩))⟩
  have hM:MapsTo R.G (A.D\X) (B.D\Z):=fun z hz=>(hDomEq.symm ▸ hz).2
  have hXo:IsOpen (A.D\X):=A.Dopen.sdiff hXC.isClosed
  have hZo:IsOpen (B.D\Z):=B.Dopen.sdiff hZC.isClosed
  let u:ℂ:=(B.h/2:ℝ)
  have hu:u∈verticalStrip B.h:=by simp[u,verticalStrip,B.U.af.h_pos,half_pos B.U.af.h_pos,half_lt_self B.U.af.h_pos]
  let w₀:=B.J (annularExp u)
  have hw₀:w₀∈B.D\B.C:=B.Jbij.mapsTo (annularExp_maps hu)
  have hwZ:w₀∈B.D\Z:=⟨hw₀.1,fun h=>hw₀.2 (hZB h)⟩
  have hConn:IsPreconnected (B.D\Z):=D.exteriorPair.conn_sdiff hZC.isClosed B.Dopen B.Dsimply.isPathConnected.isConnected.isPreconnected hZD
  have hPath:IsPathConnected (B.D\Z):=hZo.isConnected_iff_isPathConnected.1 ⟨⟨w₀,hwZ⟩,hConn⟩
  have hCounts:=actual_filled_fine_cover_degree hd c A.Dopen B.Dopen hZC.isClosed A.Qdiff B.Qdiff R.diff R.maps R.proper
    A.Qregular R.rel hAvoid hPath hwZ (R.count w₀ hw₀)
  have hCov:IsCoveringMap hM.restrict:=by
    let E:↥(A.D\X)≃ₜ↥(A.D∩R.G⁻¹'(B.D\Z)):=Homeomorph.setCongr hDomEq.symm
    exact hCounts.2.2.2.1.comp_homeomorph E
  have hReg:∀z∈A.D\X,deriv R.G z≠0:=fun z hz=>
    noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen A.Qdiff B.Qdiff R.diff R.maps A.Qregular R.rel hz.1 (hAvoid _ (hM hz))
  have hFib:∀v∈B.D\Z,{z:ℂ|z∈A.D\X∧R.G z=v}.ncard=e:=by
    intro v hv
    have hEq:{z:ℂ|z∈A.D\X∧R.G z=v}={z:ℂ|z∈A.D∧R.G z=v}:=by
      ext z;constructor
      · rintro ⟨hz,hF⟩;exact ⟨hz.1,hF⟩
      · rintro ⟨hz,hF⟩;exact ⟨⟨hz,fun h=>hv.2 (hF ▸ hMap h)⟩,hF⟩
    rw[hEq];exact (hCounts.2.2.2.2 _ hv).2
  exact actual_global_return_ring_cover A.Dopen hXC hXD C D R.diff.continuousOn hMap
    (R.diff.mono sdiff_subset) hReg hM hCov he hFib

end GeneralMultibrot.ActualDLFilledPrunedTreeCover
