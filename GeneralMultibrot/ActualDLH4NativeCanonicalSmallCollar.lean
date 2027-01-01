/- The physical small common collar is selected from the SAME
entire periodic inflated compact and all other actual fine
holes. This discharges the open collar and native canonical
comparison inputs without truncating the original fine AF. -/
module
public import GeneralMultibrot.ActualDLH4NativeCanonicalRealComparison
public import GeneralMultibrot.ActualDLOldHoleClamp
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
@[expose] public section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLOldHoleClamp GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalCoreArea (physicalDomain)
namespace GeneralMultibrot.ActualDLRealAttachment
noncomputable section
set_option maxHeartbeats 3500000

theorem actual_H4_native_canonical_small_collar
    {m:ℕ}{YR KR YA KA:Set ℂ}(R:FilledEnd YR KR)(A:FilledEnd YA KA)
    (K:Fin m→Set ℂ)(l:Fin m)
    (hK:∀j,IsCompact (K j))(hConn:IsPreconnected (K l))
    (hFull:IsPreconnected (K l)ᶜ)(hNon:(K l).Nontrivial)
    (hDis:Pairwise (Disjoint on K))
    (hKR:K l⊆KR)(hKA:K l⊆KA):
    ∃W:Set ℂ,IsOpen W∧K l⊆W∧W⊆R.V∧W⊆A.V∧
      Nonempty (RingCoordinates W (K l))∧
      MapsTo R.H (W\K l) (physicalDomain R.D (fun j=>R.H ''K j)):=by
  classical
  let E:=K l
  let L:=⋃j:{j:Fin m // j≠l},K j.val
  let O:=R.V∩A.V∩Lᶜ
  have hLc:IsCompact L:=isCompact_iUnion fun j=>hK j.val
  have hOo:IsOpen O:=(R.Vjordan.isOpen.inter A.Vjordan.isOpen).inter hLc.isClosed.isOpen_compl
  have hEO:E⊆O:=by
    intro z hz
    refine ⟨⟨R.KV (hKR hz),A.KV (hKA hz)⟩,?_⟩
    intro hZ
    obtain ⟨j,hj⟩:=mem_iUnion.1 hZ
    exact disjoint_left.1 (hDis j.property) hj hz
  obtain ⟨φ,θ,Ex⟩:=exterior_pair_exists (hK l) hConn hFull hNon
  obtain ⟨a,ha,hLow⟩:=Ex.low hOo hEO
  let r:ℝ:=(1+Real.exp a)/2
  have hA:1<Real.exp a:=Real.one_lt_exp_iff.2 ha
  have hr:1<r:=by dsimp[r];linarith
  have hrA:r<Real.exp a:=by dsimp[r];linarith
  let W:=roundInside E θ r
  have hW:=actual_round_disk_jordan (hK l) hConn hNon.nonempty Ex hr
  have hWO:W⊆O:=by
    intro z hz
    by_cases h:z∈E
    · exact hEO h
    · have hn:‖θ z‖<r:=by rcases hz with hz|hz;exact False.elim (h hz);exact hz.2
      rw [←Ex.right z h]
      exact hLow _ (Ex.theta_maps h) (hn.trans hrA)
  have hWR:W⊆R.V:=hWO.trans (inter_subset_left.trans inter_subset_left)
  have hWA:W⊆A.V:=hWO.trans (inter_subset_left.trans inter_subset_right)
  obtain ⟨X⟩:=actual_ring_coordinates_exists hW.1.isOpen hW.1.isSimplyConnected hW.1.isBounded
    (hK l) hConn hFull hNon hW.2.1
  refine ⟨W,hW.1.isOpen,hW.2.1,hWR,hWA,⟨X⟩,?_⟩
  intro z hz
  refine ⟨R.HV (mem_image_of_mem _ (hWR hz.1)),?_⟩
  rintro hBad
  obtain ⟨j,hj⟩:=mem_iUnion.1 hBad
  obtain ⟨w,hw,he⟩:=hj
  have hzw:w=z:=R.H.injective he
  by_cases h:j=l
  · exact hz.2 (h ▸ (hzw ▸ hw))
  · exact (hWO hz.1).2 (mem_iUnion.2 ⟨⟨j,h⟩,hzw ▸ hw⟩)

end
end GeneralMultibrot.ActualDLRealAttachment
