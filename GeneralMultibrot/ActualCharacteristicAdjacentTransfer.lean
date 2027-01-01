/-
The true characteristic gap of a nontrivial actual periodic portrait
iterates to one of its immediately adjacent gaps whenever a third phase
exists. This is the geometric core of EMS Lemma 2.7: actual c-free
inverse sheets, actual nesting, and genuine unlinking replace an
abstract formal-portrait assumption.
-/
module
public import GeneralMultibrot.ActualCriticalGapAncestor

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualCriticalGapAncestor GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualCharacteristicAdjacentTransfer
set_option maxHeartbeats 2200000

/-- Actual c-containing characteristic sector and the opposite angular
sample of another orbit gap imply its sector misses the critical value.
No schematic sector assumption enters. -/
theorem sector_misses_c_of_outside_sample {d:ℕ} (hd:2≤d) {c x y:ℂ}
    (hc:c∈multibrotSet d) {A B C D t:ℝ}
    (hAB:A<B) (hB1:B<A+1) (hCD:C<D) (hD1:D<C+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hC:C∈landingAngles d hd c y) (hD:D∈landingAngles d hd c y)
    (hcU:c∈gapSector hd c x A B)
    (hAvoidC:Disjoint (actualClosedRay hd c C y) (gapSector hd c x A B))
    (hAvoidD:Disjoint (actualClosedRay hd c D y) (gapSector hd c x A B))
    (ht:t∈Ioo A B) {k:ℤ} (ht':t+k∈Ioo D (C+1)) : c∉gapSector hd c y C D := by
  intro hcV
  let U:=gapSector hd c x A B
  let V:=gapSector hd c y C D
  have hOff:U⊆(actualClosedRay hd c C y∪actualClosedRay hd c D y)ᶜ := by
    intro z hz hzcut
    rcases hzcut with h|h
    · exact Set.disjoint_left.mp hAvoidC h hz
    · exact Set.disjoint_left.mp hAvoidD h hz
  have hUsub:U⊆V := by
    have hh:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hcU hOff
    have he:=connectedComponentIn_eq hcV
    rwa [←he] at hh
  have hAL:Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL:Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray]; exact hB
  have hCL:Tendsto (fun s=>physicalStrip hd c (s,C)) (𝓝[>] 0) (𝓝 y) := by simp only [physicalStrip_eq_angle_ray]; exact hC
  have hDL:Tendsto (fun s=>physicalStrip hd c (s,D)) (𝓝[>] 0) (𝓝 y) := by simp only [physicalStrip_eq_angle_ray]; exact hD
  obtain ⟨_,_,_,_,hLeft,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨_,_,hDis,_,_,hRight⟩ := dynamical_ray_pair_two_components hd hc hCD hD1 hCL hDL
  have hz:physicalStrip hd c (1,t)∈U := hLeft ⟨(1,t),⟨one_pos,ht⟩,rfl⟩
  have hz':physicalStrip hd c (1,t+k)∈V := by rw [physical_turn]; exact hUsub hz
  exact Set.disjoint_left.mp hDis hz' (hRight ⟨(1,t+k),⟨one_pos,ht'⟩,rfl⟩)

/-- The shorter actual neighboring gap has the characteristic gap as
its critical-value ancestor. Endpoint phase transfer is exact and the
iterate is a positive multiple of the actual orbit period. -/
theorem actual_characteristic_maps_to_neighbor {d p:ℕ} (hd:2≤d) {c x:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c x p) (hμ:cycleMultiplier d c x p≠0)
    {a A B b:ℝ}
    (hI:NextGap (landingAngles d hd c x) A B) (hB1:B<A+1)
    (hL:NextGap (landingAngles d hd c x) a A) (hR:NextGap (landingAngles d hd c x) B b)
    (hOrder:b≤a+1)
    (hcU:c∈gapSector hd c x A B)
    (hMin:∀i:ℕ,∀s t:ℝ,s∈landingAngles d hd c (orbitPoint d c x i)→
      t∈landingAngles d hd c (orbitPoint d c x i)→s<t→t<s+1→B-A≤t-s)
    (hEx:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),s∉Ioo A B)
    (hAvoid:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),
      Disjoint (actualClosedRay hd c s (orbitPoint d c x i)) (gapSector hd c x A B)) :
    ∃ r:ℕ,0<r ∧
      (((phaseAngle A)^(d^(p*r))=phaseAngle a ∧ (phaseAngle B)^(d^(p*r))=phaseAngle A) ∨
       ((phaseAngle A)^(d^(p*r))=phaseAngle B ∧ (phaseAngle B)^(d^(p*r))=phaseAngle b)) := by
  have hAB:=hI.2.2.1
  have haA:=hL.2.2.1
  have hBb:=hR.2.2.1
  have hL1:A<a+1 := (hAB.trans hBb).trans_le hOrder
  have hR1:b<B+1 := hOrder.trans_lt (by linarith)
  have hAt (s:ℝ) (hs:s∈landingAngles d hd c x) := hAvoid 0 s (show s∈landingAngles d hd c (orbitPoint d c x 0) from hs)
  have hcL:c∉gapSector hd c x a A := by
    apply sector_misses_c_of_outside_sample hd hc hAB hB1 haA hL1 hI.1 hI.2.1 hL.1 hL.2.1 hcU (hAt _ hL.1) (hAt _ hL.2.1)
      (t:=(A+B)/2) (k:=0)
    · constructor <;> linarith
    · simp only [Int.cast_zero,add_zero];constructor <;> linarith
  have hcR:c∉gapSector hd c x B b := by
    apply sector_misses_c_of_outside_sample hd hc hAB hB1 hBb hR1 hI.1 hI.2.1 hR.1 hR.2.1 hcU (hAt _ hR.1) (hAt _ hR.2.1)
      (t:=(A+B)/2) (k:=1)
    · constructor <;> linarith
    · simp only [Int.cast_one];constructor <;> linarith
  have hAux (s t:ℝ) (hG:NextGap (landingAngles d hd c x) s t) (ht1:t<s+1)
      (hcG:c∉gapSector hd c x s t) (hLeL:t-s≤A-a) (hLeR:t-s≤b-B) :
      ∃ r:ℕ,0<r ∧ (phaseAngle A)^(d^(p*r))=phaseAngle s ∧ (phaseAngle B)^(d^(p*r))=phaseAngle t := by
    have hG0:NextGap (landingAngles d hd c (orbitPoint d c x 0)) s t := hG
    obtain ⟨j,k,C,D,hGC,hD1,hcC,hLen,hPC,hPD,hK⟩ := actual_critical_gap_ancestor hd hc hp.periodic hμ
      (sub_pos.2 hAB) (fun i u v hg hv=>hMin i u v hg.1 hg.2.1 hg.2.2.1 hv) hG0 ht1
    have hk:0<k := hK hcG
    let y:=orbitPoint d c x j
    have hC:=hGC.1
    have hD:=hGC.2.1
    have hCD:=hGC.2.2.1
    obtain ⟨ℓ,hCls,hDls⟩ := actual_critical_gap_angle_contains hd hc hAB hB1 hCD hD1 hI.1 hI.2.1 hC hD hcU hcC
      (hAvoid j C hC) (hAvoid j D hD) (fun l=>hEx j _ (landingAngles_add_int hC l)) (fun l=>hEx j _ (landingAngles_add_int hD l))
    let C':=C+(ℓ:ℝ)
    let D':=D+(ℓ:ℝ)
    have hGC':NextGap (landingAngles d hd c y) C' D' := nextGap_shift (fun _ hz k=>landingAngles_add_int hz k) hGC ℓ
    have hLenLess:D'-C'<t-s := by
      have hPow:1<(d:ℝ)^k := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hk.ne'
      have he:=mul_lt_mul_of_pos_right hPow (sub_pos.2 hCD)
      rw [one_mul,hLen] at he
      dsimp [C',D'];linarith
    have hEq:y=x := by
      by_contra hne
      have hCs:C'<A := by
        apply lt_of_le_of_ne hCls
        intro he
        have hL1':C'∈landingAngles d hd c x := by
          change C'=A at he
          rw [he];exact hI.1
        exact hne (tendsto_nhds_unique hGC'.1 hL1')
      have hDs:B<D' := by
        apply lt_of_le_of_ne hDls
        intro he
        have hL2':D'∈landingAngles d hd c x := by
          change B=D' at he
          rw [←he];exact hI.2.1
        exact hne (tendsto_nhds_unique hGC'.2.1 hL2')
      have hCleft:a<C' := by linarith
      have hDright:D'<b := by linarith
      exact actual_unlink_real hd hc (Ne.symm hne) haA hL1 hL.1 hL.2.1 hGC'.1 hGC'.2.1
        ⟨hCleft,hCs⟩ ⟨hAB.trans hDs,hDright.trans_le hOrder⟩
    have hGCx:NextGap (landingAngles d hd c x) C' D' := hEq ▸ hGC'
    have hCA:C'=A := by
      apply le_antisymm hCls
      by_contra! he
      exact hGCx.2.2.2.2 A hI.1 ⟨he,hAB.trans_le hDls⟩
    have hDB:D'=B := by
      apply le_antisymm ?_ hDls
      by_contra! he
      exact hGCx.2.2.2.2 B hI.2.1 ⟨hCls.trans_lt hAB,he⟩
    have hPA:phaseAngle A=phaseAngle C := by rw [←hCA]; exact phaseAngle_add_int C ℓ
    have hPB:phaseAngle B=phaseAngle D := by rw [←hDB]; exact phaseAngle_add_int D ℓ
    rw [←hPA] at hPC
    rw [←hPB] at hPD
    have hIt:orbitPoint d c x k=x := by
      have he:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) k hI.1
      rw [hPC] at he
      exact tendsto_nhds_unique he hG.1
    obtain ⟨r,hr⟩ := (show IsPeriodicPt (criticalIter d c) k x from hIt).minimalPeriod_dvd
    rw [hp.2] at hr
    have hr0:0<r := Nat.pos_of_ne_zero (fun he=>by rw [he,mul_zero] at hr; exact hk.ne' hr)
    rw [hr] at hPC hPD
    exact ⟨r,hr0,hPC,hPD⟩
  by_cases hshort:A-a≤b-B
  · obtain ⟨r,hr,hPA,hPB⟩:=hAux a A hL hL1 hcL le_rfl hshort
    exact ⟨r,hr,Or.inl ⟨hPA,hPB⟩⟩
  · obtain ⟨r,hr,hPA,hPB⟩:=hAux B b hR hR1 hcR (le_of_not_ge hshort) le_rfl
    exact ⟨r,hr,Or.inr ⟨hPA,hPB⟩⟩

end GeneralMultibrot.ActualCharacteristicAdjacentTransfer
