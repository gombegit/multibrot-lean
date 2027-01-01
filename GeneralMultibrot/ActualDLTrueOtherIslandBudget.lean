/- Complete source-correct Step3 estimate for one designated
genuine inverse island in the sewn cap. The original refined
peripheral end is used, with its true relative degree bound
from the same regular physical cap fiber in the old marked
return. The larger sewn projection may have infinitely many
physical sheets outside its compact cap. -/
module
public import GeneralMultibrot.ActualDLTrueOtherIslandRegistry
public import GeneralMultibrot.ActualDLRelativeGlobalPeripheralBudget
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLSewnFineIslandFamily GeneralMultibrot.ActualDLRelativeGlobalPeripheralBudget
open GeneralMultibrot.ActualDLSewnGlobalCrossingWidth GeneralMultibrot.ActualDLSewnInjectiveEndTransport
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLTrueOtherIslandBudget
set_option maxHeartbeats 3500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The literal other-compact-island crossing family has width
bounded by the true OLD relative marked return degree times the
original deeper global peripheral reservoir. -/
theorem actual_true_other_island_sewn_budget {d t e p:ℕ}(hd:2≤d)(c:ℂ)
    {V L:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:Bornology.IsBounded V)
    (hL:IsCompact L)(hLK:L⊆⋃j,K j)
    (hK:∀j,IsCompact (K j))(hKc:∀j,IsPreconnected (K j))
    (hKf:∀j,IsPreconnected (K j)ᶜ)(hKn:∀j,(K j).Nontrivial)
    (hKV:∀j,K j⊆V)(hKDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (hMeet:∀j,(K j∩L).Nonempty)
    (A:FilledEnd (V\⋃j,K j) (K i))
    {Y' K' Z' Q:Set ℂ}(B:FilledEnd Y' K')(R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    {ι:Type*}[Fintype ι](P:ι→Set ℂ)
    (hP:∀j,IsCompact (P j))(hPc:∀j,IsPreconnected (P j))
    (hPf:∀j,IsPreconnected (P j)ᶜ)(hPn:∀j,(P j).Nontrivial)
    (hPd:Pairwise fun j l=>Disjoint (P j) (P l))
    (hAll:(⋃j,P j)=K i∩L)(j:ι)
    (C:FilledEnd (V\L) (P j))(D:FilledEnd Z' Q)
    (hQ:Q⊆K')(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hFd:Differentiable ℂ ((criticalIter d c)^[t]))
    (hFn:∀z∈V\L,deriv ((criticalIter d c)^[t]) z≠0)
    (hFM:MapsTo ((criticalIter d c)^[t]) (V\L) Z')(hCov:IsCoveringMap hFM.restrict)
    (hFP:MapsTo ((criticalIter d c)^[t]) (P j) Q)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hCV':Disjoint Z' (criticalValueSet d c t))
    {M:ℝ}(hM:D.h⁻¹≤M):
    width volume (actualOtherIslandFamily A.D (fun j=>A.H ''P j) j)≤ENNReal.ofReal ((e:ℝ)*M):=by
  let P':ι→Set ℂ:=fun j=>A.H ''P j
  let U:=A.D\⋃l,P' l
  have hPK(l:ι):P l⊆K i∩L:=hAll ▸ subset_iUnion P l
  have hP'C(l:ι):P' l⊆A.C:=(image_mono ((hPK l).trans inter_subset_left)).trans A.HC.le
  have hP'D(l:ι):P' l⊆A.D:=(hP'C l).trans A.CD
  have hP'c(l:ι):IsCompact (P' l):=(hP l).image A.H.continuous
  have hP'p(l:ι):IsPreconnected (P' l):=A.H.isPreconnected_image.mpr (hPc l)
  have hP'f(l:ι):IsPreconnected (P' l)ᶜ:=by dsimp[P'];rw[←A.H.image_compl];exact A.H.isPreconnected_image.mpr (hPf l)
  have hP'n(l:ι):(P' l).Nontrivial:=(hPn l).image A.H.injective
  have hP'd:Pairwise fun j l=>Disjoint (P' j) (P' l):=fun j l h=>Set.disjoint_image_of_injective A.H.injective (hPd h)
  have hUn:U.Nonempty:=by
    let v:ℂ:=(A.h/2:ℝ)
    have hv:v∈verticalStrip A.h:=by simp[v,verticalStrip,A.U.af.h_pos,half_pos A.U.af.h_pos,half_lt_self A.U.af.h_pos]
    have hw:=A.Jbij.mapsTo (annularExp_maps hv)
    exact ⟨A.J (annularExp v),hw.1,fun h=>hw.2 (iUnion_subset hP'C h)⟩
  obtain ⟨A'⟩:=actual_filled_finite_hole_end A.Dopen A.Dbounded A.Dsimply.isPathConnected.isConnected.isPreconnected
    P' hP'c hP'p hP'f hP'n hP'D hP'd hUn j
  have hEq:U=A.D\A.H ''(K i∩L):=by dsimp[U,P'];rw[←hAll,image_iUnion]
  let A₀:FilledEnd (A.D\A.H ''(K i∩L)) (P' j):=hEq ▸ A'
  obtain ⟨E,hEi⟩:=actual_sewn_refined_univalent_lift i hV hVs hVb hL hLK hK hKc hKf hKn hKV hKDis hMeet
    (hPK j) A A₀.U C.U
  have hUo:IsOpen (A.D\A.H ''(K i∩L)):=hEq ▸ A.Dopen.sdiff (isCompact_iUnion hP'c).isClosed
  -- Exclusion uses the exact image of the whole compact younger union.
  have hAvoid':A.D\A.H ''(K i∩L)⊆(P' j)ᶜ:=fun z hz h=>hz.2 (image_mono (hPK j) h)
  let Γ:=actualOtherIslandFamily A.D P' j
  have hWidth:width volume Γ≤(ENNReal.ofReal C.h)⁻¹:=by
    apply actual_sewn_global_crossing_width A₀ C hUo hAvoid' (hP'c j) (hPc j) (hPf j) (hPn j) E hEi Γ
    intro γ hγ
    obtain ⟨a,b,β,βd,ha,hbNot,hbAll,hβ,rfl⟩:=hγ
    obtain ⟨l,hl⟩:=mem_iUnion.1 hbAll
    have hbD:b∈A.D:=hP'D l hl
    obtain ⟨w,hw,he⟩:=hl
    have hwK: w∈K i:=(hPK l hw).1
    have hwL:w∈L:=(hPK l hw).2
    have hbQ:A.Q b=w:=by rw[←he];exact A.QH (A.KV hwK)
    have hwb:w∉P j:=fun he' =>hbNot (he ▸ mem_image_of_mem _ he')
    exact ⟨a,b,β,βd,ha,A.Qdiff.continuousOn.continuousAt (A.Dopen.mem_nhds hbD),
      hbQ.symm ▸ hwb,hbQ.symm ▸ (fun h=>h.2 hwL),fun t ht=>hEq ▸ hβ t ht,rfl⟩
  have hCVfin:(criticalValueSet d c t).Finite:=(Set.finite_Icc 1 t).image _
  obtain ⟨a,ha,haNC⟩:∃a,a∈Q∧a∉criticalValueSet d c t:=by
    by_contra! h
    exact (hQc.infinite_of_nontrivial hQn) (hCVfin.subset h)
  have hH:=actual_relative_global_peripheral_budget hd c A B R C D ((hPK j).trans inter_subset_left) hQ
    (hPc j) (hPf j) (hPn j) hQc hQf hQn (hV.sdiff hL.isClosed) hFd hFn hFM hCov hFP hCV hCV' ha haNC
  rw[←ENNReal.ofReal_inv_of_pos C.U.af.h_pos] at hWidth
  exact hWidth.trans (ENNReal.ofReal_le_ofReal (hH.trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg e))))

end GeneralMultibrot.ActualDLTrueOtherIslandBudget
