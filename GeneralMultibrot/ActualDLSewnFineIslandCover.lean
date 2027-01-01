/- The genuine full marked sewn return restricted away from
ALL selected true fine island holes is a proper unramified
cover with exact degree e. At each selected hole this supplies
the actual filled local crossing budget once its target filled
end width is bounded. The global sewn projection need not be
injective anywhere outside the compact caps. -/
module
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
public import GeneralMultibrot.ActualDLPhysicalTwoIslandBudget
public import GeneralMultibrot.ActualFilledFineCover
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot.ActualDLSewnFineIslandFamily GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLFilledPrunedTreeCover
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualDLSewnFineIslandCover
set_option maxHeartbeats 2400000

/-- Actual regular finite cover of a complete multi-hole sewn
restriction, with the genuine whole marked degree e. -/
theorem actual_sewn_multi_hole_cover {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L Z:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hZ:IsCompact Z)(hZL:Z⊆L)(hRet:L∩criticalValueSet d c t⊆Z)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hPath:IsPathConnected (B.D\(B.H ''Z))):
    let X:=A.H ''(K∩((criticalIter d c)^[t])⁻¹'Z)
    let Z':=B.H ''Z
    ∃hm:MapsTo R.G (A.D\X) (B.D\Z'),
      IsCoveringMap hm.restrict∧(∀v∈A.D\X,deriv R.G v≠0)∧
      ∀w∈B.D\Z',({z:ℂ|z∈A.D\X∧R.G z=w}).Finite∧{z:ℂ|z∈A.D\X∧R.G z=w}.ncard=e:=by
  let X:=A.H ''(K∩((criticalIter d c)^[t])⁻¹'Z)
  let Z':=B.H ''Z
  have hZC:Z'⊆B.C:=(image_mono hZL).trans B.HC.le
  have hZ'c:IsCompact Z':=hZ.image B.H.continuous
  have hExact:A.D∩R.G⁻¹'Z'=X:=actual_filled_cap_pruned_preimage_eq A B R hZL
  have hMap:MapsTo R.G X Z':=fun z hz=>(hExact.symm ▸ hz).2
  have hDomEq:A.D∩R.G⁻¹'(B.D\Z')=A.D\X:=by
    ext z;constructor
    · rintro ⟨hz,hFz⟩;exact ⟨hz,fun h=>hFz.2 (hMap h)⟩
    · rintro ⟨hz,hn⟩;exact ⟨hz,R.maps hz,fun h=>hn (hExact ▸ (show z∈A.D∩R.G⁻¹'Z' from ⟨hz,h⟩))⟩
  let hm:MapsTo R.G (A.D\X) (B.D\Z'):=fun z hz=>(hDomEq.symm ▸ hz).2
  have hAvoid:∀v∈B.D\Z',B.Q v∉criticalValueSet d c t:=by
    intro v hv h
    by_cases hvC:v∈B.C
    · have hvL:B.Q v∈L:=B.Qcap.mapsTo hvC
      have hvZ:B.Q v∈Z:=hRet ⟨hvL,h⟩
      have he:B.H (B.Q v)=v:=B.Qcap.injOn (hZC (mem_image_of_mem _ hvZ)) hvC (B.QH (B.KV hvL))
      exact hv.2 ⟨B.Q v,hvZ,he⟩
    · exact disjoint_left.1 hCV (B.exterior ⟨hv.1,hvC⟩) h
  let u:ℂ:=(B.h/2:ℝ)
  have hu:u∈verticalStrip B.h:=by simp[u,verticalStrip,B.U.af.h_pos,half_pos B.U.af.h_pos,half_lt_self B.U.af.h_pos]
  let w₀:=B.J (annularExp u)
  have hw₀:w₀∈B.D\B.C:=B.Jbij.mapsTo (annularExp_maps hu)
  have hwZ:w₀∈B.D\Z':=⟨hw₀.1,fun h=>hw₀.2 (hZC h)⟩
  have hCounts:=actual_filled_fine_cover_degree hd c A.Dopen B.Dopen hZ'c.isClosed A.Qdiff B.Qdiff R.diff R.maps R.proper
    A.Qregular R.rel hAvoid hPath hwZ (R.count w₀ hw₀)
  have hCov:IsCoveringMap hm.restrict:=by
    let E:↥(A.D\X)≃ₜ↥(A.D∩R.G⁻¹'(B.D\Z')):=Homeomorph.setCongr hDomEq.symm
    exact hCounts.2.2.2.1.comp_homeomorph E
  have hReg:∀z∈A.D\X,deriv R.G z≠0:=fun z hz=>
    noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen A.Qdiff B.Qdiff R.diff R.maps A.Qregular R.rel hz.1 (hAvoid _ (hm hz))
  refine ⟨hm,hCov,hReg,?_⟩
  intro v hv
  have hEq:{z:ℂ|z∈A.D\X∧R.G z=v}={z:ℂ|z∈A.D∧R.G z=v}:=by
    ext z;constructor
    · rintro ⟨hz,hF⟩;exact ⟨hz.1,hF⟩
    · rintro ⟨hz,hF⟩;exact ⟨⟨hz,fun h=>hv.2 (hF ▸ hMap h)⟩,hF⟩
  rw[hEq];exact hCounts.2.2.2.2 _ hv

/-- Actual local crossing cover at any designated selected
source island in the true full multi-hole sewn return. Target
filled end is the already chosen physical reservoir for this
target island. Source filled end and full regular cover are
constructed from genuine compact physical inverse data. -/
theorem actual_sewn_selected_island_crossing_cover {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    {ι κ:Type*}[Fintype ι][Fintype κ]
    (P:ι→Set ℂ)(Q:κ→Set ℂ)(j:ι→κ)
    (hP:∀i,IsCompact (P i))(hPc:∀i,IsPreconnected (P i))(hPf:∀i,IsPreconnected (P i)ᶜ)
    (hPn:∀i,(P i).Nontrivial)(hPK:∀i,P i⊆K)(hPd:Pairwise fun i j=>Disjoint (P i) (P j))
    (hQ:∀k,IsCompact (Q k))(hQc:∀k,IsPreconnected (Q k))(hQf:∀k,IsPreconnected (Q k)ᶜ)
    (hQn:∀k,(Q k).Nontrivial)(hQL:∀k,Q k⊆L)(hQd:Pairwise fun i j=>Disjoint (Q i) (Q j))
    (hAll:(⋃i,P i)=K∩((criticalIter d c)^[t])⁻¹'(⋃j,Q j))
    (hPQ:∀i,MapsTo ((criticalIter d c)^[t]) (P i) (Q (j i)))
    (hRet:L∩criticalValueSet d c t⊆⋃j,Q j)(hCV:Disjoint Y' (criticalValueSet d c t))
    (i:ι){Dmax:ℕ}(he:e≤Dmax){M:ℝ}
    (E:FilledEnd (B.D\⋃k,B.H ''Q k) (B.H ''Q (j i)))(hM:E.h⁻¹≤M):
    Nonempty (IslandLocalCover (A.D\⋃i,A.H ''P i) (A.H ''P i) Dmax M):=by
  let P':ι→Set ℂ:=fun i=>A.H ''P i
  let Q':κ→Set ℂ:=fun k=>B.H ''Q k
  let X:=A.D\⋃i,P' i
  let Z:=B.D\⋃k,Q' k
  have hP'C:∀i,P' i⊆A.C:=fun i=>(image_mono (hPK i)).trans A.HC.le
  have hQ'C:∀i,Q' i⊆B.C:=fun i=>(image_mono (hQL i)).trans B.HC.le
  have hP'D:∀i,P' i⊆A.D:=fun i=>(hP'C i).trans A.CD
  have hQ'D:∀i,Q' i⊆B.D:=fun i=>(hQ'C i).trans B.CD
  have hP'c:∀i,IsCompact (P' i):=fun i=>(hP i).image A.H.continuous
  have hQ'c:∀i,IsCompact (Q' i):=fun i=>(hQ i).image B.H.continuous
  have hP'p:∀i,IsPreconnected (P' i):=fun i=>A.H.isPreconnected_image.mpr (hPc i)
  have hQ'p:∀i,IsPreconnected (Q' i):=fun i=>B.H.isPreconnected_image.mpr (hQc i)
  have hP'f:∀i,IsPreconnected (P' i)ᶜ:=fun i=>by dsimp[P'];rw[←Set.image_compl_eq A.H.bijective];exact A.H.isPreconnected_image.mpr (hPf i)
  have hQ'f:∀i,IsPreconnected (Q' i)ᶜ:=fun i=>by dsimp[Q'];rw[←Set.image_compl_eq B.H.bijective];exact B.H.isPreconnected_image.mpr (hQf i)
  have hP'n:∀i,(P' i).Nontrivial:=fun i=>(hPn i).image A.H.injective
  have hQ'n:∀i,(Q' i).Nontrivial:=fun i=>(hQn i).image B.H.injective
  have hP'd:Pairwise (fun i j=>Disjoint (P' i) (P' j)):=fun i j h=>Set.disjoint_image_of_injective A.H.injective (hPd h)
  have hQ'd:Pairwise (fun i j=>Disjoint (Q' i) (Q' j)):=fun i j h=>Set.disjoint_image_of_injective B.H.injective (hQd h)
  have hXn:X.Nonempty:=by
    let u:ℂ:=(A.h/2:ℝ)
    have hu:u∈verticalStrip A.h:=by simp[u,verticalStrip,A.U.af.h_pos,half_pos A.U.af.h_pos,half_lt_self A.U.af.h_pos]
    obtain ⟨h1,h2⟩:=A.Jbij.mapsTo (annularExp_maps hu)
    exact ⟨_,h1,fun h=>h2 (iUnion_subset hP'C h)⟩
  have hZn:Z.Nonempty:=by
    let u:ℂ:=(B.h/2:ℝ)
    have hu:u∈verticalStrip B.h:=by simp[u,verticalStrip,B.U.af.h_pos,half_pos B.U.af.h_pos,half_lt_self B.U.af.h_pos]
    obtain ⟨h1,h2⟩:=B.Jbij.mapsTo (annularExp_maps hu)
    exact ⟨_,h1,fun h=>h2 (iUnion_subset hQ'C h)⟩
  have hZo:IsOpen Z:=B.Dopen.sdiff (isCompact_iUnion hQ'c).isClosed
  have hZc:IsPreconnected Z:=by
    classical
    simpa using actual_disjoint_holes_exterior_preconnected B.Dopen B.Dsimply.isPathConnected.isConnected.isPreconnected
      Q' hQ'c hQ'p hQ'f hQ'n hQ'D hQ'd Finset.univ
  have hZpath:IsPathConnected Z:=hZo.isConnected_iff_isPathConnected.1 ⟨hZn,hZc⟩
  have hZc':IsCompact (⋃k,Q k):=isCompact_iUnion hQ
  have hZL:(⋃k,Q k)⊆L:=iUnion_subset hQL
  have hImQ:B.H ''(⋃k,Q k)=⋃k,Q' k:=image_iUnion
  have hImP:A.H ''(K∩((criticalIter d c)^[t])⁻¹'(⋃k,Q k))=⋃i,P' i:=by rw[←hAll,image_iUnion]
  have hPath:IsPathConnected (B.D\(B.H ''(⋃k,Q k))):=by rw[hImQ];exact hZpath
  have hFull:=actual_sewn_multi_hole_cover hd A B R hZc' hZL hRet hCV hPath
  dsimp only at hFull
  rw[hImP,hImQ] at hFull
  obtain ⟨hm,hCov,hReg,hFib⟩:=hFull
  have hFC:MapsTo R.G (P' i) (Q' (j i)):=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwA:A.H w∈A.C:=A.HC ▸ mem_image_of_mem _ (hPK i hw)
    have hwB:B.H ((criticalIter d c)^[t] w)∈B.C:=B.HC ▸ mem_image_of_mem _ (hQL (j i) (hPQ i hw))
    have hEq:R.G (A.H w)=B.H ((criticalIter d c)^[t] w):=by
      apply B.Qcap.injOn (R.cap hwA) hwB
      rw[R.rel _ (A.CD hwA),show A.Q (A.H w)=w from A.QH (A.KV (hPK i hw)),
        show B.Q (B.H ((criticalIter d c)^[t] w))=(criticalIter d c)^[t] w from B.QH (B.KV (hQL (j i) (hPQ i hw)))]
    rw[hEq];exact mem_image_of_mem _ (hPQ i hw)
  obtain ⟨A'⟩:=actual_filled_finite_hole_end A.Dopen A.Dbounded A.Dsimply.isPathConnected.isConnected.isPreconnected
    P' hP'c hP'p hP'f hP'n hP'D hP'd hXn i
  exact ⟨⟨Z,Q' (j i),A.D,A',E,A.Dopen.sdiff (isCompact_iUnion hP'c).isClosed,
    (fun z hz h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)),hP'c i,hP'p i,hP'f i,hP'n i,
    A.Dopen,sdiff_subset,hP'D i,R.G,R.diff.continuousOn,hFC,R.diff.mono sdiff_subset,hReg,hm,hCov,
    fun v hv=>⟨(hFib v hv).1,(hFib v hv).2.le.trans he⟩,hM⟩⟩

end GeneralMultibrot.ActualDLSewnFineIslandCover
