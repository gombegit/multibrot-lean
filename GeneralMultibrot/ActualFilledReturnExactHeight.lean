/- Exact modulus scaling of the two literal filled cap annuli
under a genuine proper marked return. Although the underlying
unfilled physical domain can have many holes, the filled annuli
have complete cyclic fibers; the precise multiplier is the true
peripheral degree. -/
module
public import GeneralMultibrot.ActualFilledPairChildCycle
public import GeneralMultibrot.ActualNormalizedFilledEnd
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.ActualAnnularHeightDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularHeightDegree
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_filled_cap_ring_coordinates {Y K:Set ℂ}(A:FilledEnd Y K)
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial):
    ∃C:RingCoordinates A.D A.C,C.h=A.h:=by
  have hCc:IsPreconnected A.C:=A.HC ▸ hKc.image _ A.H.continuous.continuousOn
  have hCf:IsPreconnected A.Cᶜ:=by
    rw [←A.HC,←A.H.image_compl]
    exact hKf.image _ A.H.continuous.continuousOn
  have hCn:A.C.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hKn
    exact ⟨A.H x,A.HC ▸ mem_image_of_mem _ hx,A.H y,A.HC ▸ mem_image_of_mem _ hy,
      fun H=>hne (A.H.injective H)⟩
  obtain ⟨C⟩:=actual_ring_coordinates_exists A.Dopen A.Dsimply A.Dbounded A.Ccompact hCc hCf hCn A.CD
  exact ⟨C,actual_ring_height_of_round_chart C A.Dopen A.Ccompact A.U.af.h_pos A.Jdiff A.Jbij⟩

theorem actual_filled_return_exact_height {d t:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hK'c:IsPreconnected K')(hK'f:IsPreconnected K'ᶜ)(hK'n:K'.Nontrivial)
    {e:ℕ}(R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hCV:Disjoint Y' (criticalValueSet d c t)):
    (e:ℝ)*A.h=B.h:=by
  obtain ⟨C,hC⟩:=actual_filled_cap_ring_coordinates A hKc hKf hKn
  obtain ⟨C',hC'⟩:=actual_filled_cap_ring_coordinates B hK'c hK'f hK'n
  let X:=A.D\A.C
  let W:=B.D\B.C
  have hXo:IsOpen X:=A.Dopen.sdiff A.Ccompact.isClosed
  have hWo:IsOpen W:=B.Dopen.sdiff B.Ccompact.isClosed
  have hAvoid:∀w∈W,B.Q w∉criticalValueSet d c t:=fun w hw hz=>
    disjoint_left.1 hCV (B.exterior hw) hz
  have hPre:A.D∩R.G⁻¹'W=X:=by
    ext z
    constructor
    · rintro ⟨hz,hGz⟩
      exact ⟨hz,fun h=>hGz.2 (R.cap h)⟩
    · intro hz
      exact ⟨hz.1,R.ann hz⟩
  obtain ⟨_,_,_,hCov,_⟩:=actual_filled_fine_cover hd c A.Dopen B.Dopen B.Ccompact.isClosed
    A.Qdiff B.Qdiff R.diff R.maps R.proper A.Qregular R.rel hAvoid
  have hCov':IsCoveringMap R.ann.restrict:=by
    let E:↥X≃ₜ↥(A.D∩R.G⁻¹'W):=Homeomorph.setCongr hPre.symm
    have H:=hCov.comp_homeomorph E
    exact H
  have hReg:∀z∈X,deriv R.G z≠0:=fun z hz=>
    noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen A.Qdiff B.Qdiff
      R.diff R.maps A.Qregular R.rel hz.1 (hAvoid _ (R.ann hz))
  have hEnd:=actual_local_physical_cover_end_approach A.Dopen (show X⊆A.D from sdiff_subset)
    A.CD R.diff.continuousOn R.cap C.chart.af
  have hCount:∀w∈W,{z:ℂ|z∈X∧R.G z=w}.ncard=e:=by
    intro w hw
    have he:{z:ℂ|z∈X∧R.G z=w}={z:ℂ|z∈A.D∧R.G z=w}:=by
      ext z
      constructor
      · rintro ⟨hz,hGz⟩
        exact ⟨hz.1,hGz⟩
      · rintro ⟨hz,hGz⟩
        exact ⟨⟨hz,fun h=>hw.2 (hGz ▸ R.cap h)⟩,hGz⟩
    rw [he]
    exact R.count w hw
  have H:=actual_full_annular_degree_height C.chart C'.chart C.fibers C'.fibers hXo
    (R.diff.mono sdiff_subset) hReg R.ann hCov' hEnd hCount
  rwa [hC,hC'] at H

end GeneralMultibrot.ActualNormalizedFilledEnd
