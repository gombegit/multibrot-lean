/-
Private general-degree Multibrot AL S4. Exact relation between the
actual peripheral degree of a constructed filled return and a
regular marked point of its physical compact cap. Delete exactly
its finitely many physical postcritical values inside the target
cap; proper-cover monodromy transports the known exterior fiber
count to the regular marked target. This avoids any local-degree
claim based only on the absolute iterate period or on hypothetical
real boundary landing.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.ActualFilledFineObstacles
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.ActualFilledFineObstacles GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
noncomputable section
namespace GeneralMultibrot.ActualFilledCapDegree
set_option maxHeartbeats 1800000

/-- For an actual marked proper filled return of any polynomial iterate,
the true peripheral degree equals the number of genuine physical
preimages inside the source compact hole of any regular target mark. -/
theorem actual_filled_peripheral_degree_eq_regular_cap_fiber {d t:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hCV:Disjoint Y' (criticalValueSet d c t))
    {G:ℂ→ℂ}(GM:MapsTo G A.D B.D)(hG:DifferentiableOn ℂ G A.D)(hProp:IsProperMap GM.restrict)
    (hGcap:MapsTo G A.C B.C)(hGann:MapsTo G (A.D\A.C) (B.D\B.C))
    (hRel:∀z∈A.D,B.Q (G z)=((criticalIter d c)^[t]) (A.Q z))
    {e:ℕ}(hCard:∀z∈B.D\B.C,{v:ℂ|v∈A.D∧G v=z}.ncard=e)
    {a:ℂ}(ha:a∈K')(haNC:a∉criticalValueSet d c t):
    {z:ℂ|z∈K∧((criticalIter d c)^[t]) z=a}.ncard=e:=by
  let F:=((criticalIter d c)^[t])
  let CV:=criticalValueSet d c t
  let Z:=B.H '' (K'∩CV)
  have hQH_A:∀z∈K,A.Q (A.H z)=z:=fun z hz=>A.QH (A.KV hz)
  have hQH_B:∀z∈K',B.Q (B.H z)=z:=fun z hz=>B.QH (B.KV hz)
  have hZ:B.D∩B.Q ⁻¹'CV=Z:=exact_fine_obstacle_in_filled_chart B.CD B.HC hQH_B B.exterior hCV
  have hCVfin:CV.Finite:=(Set.finite_Icc 1 t).image _
  have hZfin:Z.Finite:=(hCVfin.subset inter_subset_right).image _
  have hZC:Z⊆B.C:=(image_mono inter_subset_left).trans B.HC.le
  let u:ℂ:=(B.h/2:ℝ)
  have hu:u∈verticalStrip B.h:=by simp [u,verticalStrip,B.U.af.h_pos,half_pos B.U.af.h_pos,half_lt_self B.U.af.h_pos]
  let w₀:=B.J (annularExp u)
  have hw₀:w₀∈B.D\B.C:=B.Jbij.mapsTo (annularExp_maps hu)
  have hwY:w₀∈B.D\Z:=⟨hw₀.1,fun h=>hw₀.2 (hZC h)⟩
  have hBpc:IsPreconnected B.D:=B.Dsimply.isPathConnected.isConnected.isPreconnected
  have hPc:IsPreconnected (B.D\Z):=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
    (by simp [Complex.rank_real_complex]) B.Dopen hBpc hZfin.isClosed hZfin.isDiscrete
  have hPath:IsPathConnected (B.D\Z):=(B.Dopen.sdiff hZfin.isClosed).isConnected_iff_isPathConnected.1 ⟨⟨w₀,hwY⟩,hPc⟩
  have hAvoid:∀z∈B.D\Z,B.Q z∉CV:=fun z hz hv=>hz.2 (hZ ▸ (show z∈B.D∩B.Q ⁻¹'CV from ⟨hz.1,hv⟩))
  have hCounts:=actual_filled_fine_cover_degree hd c A.Dopen B.Dopen hZfin.isClosed A.Qdiff B.Qdiff hG GM hProp
    A.Qregular hRel hAvoid hPath hwY (hCard w₀ hw₀)
  have hwC:B.H a∈B.C:=B.HC ▸ mem_image_of_mem B.H ha
  have hwa:B.H a∈B.D\Z:=by
    refine ⟨B.CD hwC,?_⟩
    intro he
    have hh:B.H a∈B.D∩B.Q ⁻¹'CV:=hZ.symm ▸ he
    exact haNC (hQH_B a ha ▸ hh.2)
  have hExact:{v:ℂ|v∈A.D∧G v=B.H a}.ncard=e:= (hCounts.2.2.2.2 _ hwa).2
  let S:Set ℂ:={z:ℂ|z∈K∧F z=a}
  have hEq:A.H '' S={v:ℂ|v∈A.D∧G v=B.H a}:=by
    ext v;constructor
    · rintro ⟨z,hz,rfl⟩
      have hzC:A.H z∈A.C:=A.HC ▸ mem_image_of_mem A.H hz.1
      have hzD:=A.CD hzC
      refine ⟨hzD,B.Qcap.injOn (hGcap hzC) hwC ?_⟩
      rw [hRel _ hzD,hQH_A _ hz.1,hQH_B _ ha]
      exact hz.2
    · intro hv
      have hvC:v∈A.C:=by
        by_contra hn
        exact (hGann ⟨hv.1,hn⟩).2 (hv.2.symm ▸ hwC)
      obtain ⟨z,hz,rfl⟩:v∈A.H '' K:=A.HC.symm ▸ hvC
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      rw [←hQH_A _ hz]
      change ((criticalIter d c)^[t]) (A.Q (A.H z))=a
      rw [←hRel _ hv.1,hv.2,hQH_B _ ha]
  calc
    S.ncard=(A.H '' S).ncard:=(Set.ncard_image_of_injective S A.H.injective).symm
    _=e:=hEq.symm ▸ hExact

end GeneralMultibrot.ActualFilledCapDegree
