/- A finite actual phase family admits finitely many honest real
interval samples; endpoints at 0 and 1 are included only to make
normalization unambiguous. The path from any unmarked phase to its
sample avoids all removed phases. -/
module
public import GeneralMultibrot.ActualPhaseAdjacencyCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAdjacencyCore
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualFiniteAngleSamples
set_option maxHeartbeats 1000000

theorem finite_mark_interval_samples {A:Set ℝ}(hA:A.Finite)(hA01:A⊆Ico (0:ℝ) 1):
    ∃B:Set ℝ,B.Finite∧∀x∈Ico (0:ℝ) 1,x∉A→∃y∈B,uIcc x y⊆Ico 0 1\A:=by
  let C:=insert (0:ℝ) (insert 1 A)
  have hC:C.Finite:=(hA.insert 1).insert 0
  have hC01:C⊆Icc 0 1:=by
    rintro x (rfl|rfl|hx)
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨(hA01 hx).1,(hA01 hx).2.le⟩
  let B:=(fun v:ℝ×ℝ=>(v.1+v.2)/2) '' (C×ˢC)
  refine ⟨B,(hC.prod hC).image _,?_⟩
  intro x hx hNot
  obtain ⟨l,hl,hMax⟩:=((hC.inter_of_left (Iic x)).isCompact).exists_isGreatest
    ⟨0,by simp [C],hx.1⟩
  obtain ⟨r,hr,hMin⟩:=((hC.inter_of_left (Ioi x)).isCompact).exists_isLeast
    ⟨1,by simp [C],hx.2⟩
  let y:ℝ:=(l+r)/2
  have hlx:l≤x:=hl.2
  have hxr:x<r:=hr.2
  have hly:l<y:=by dsimp [y];linarith
  have hyr:y<r:=by dsimp [y];linarith
  refine ⟨y,⟨(l,r),⟨hl.1,hr.1⟩,rfl⟩,?_⟩
  intro z hz
  have hzlo:l≤z:=(le_min hlx hly.le).trans hz.1
  have hzhi:z<r:=hz.2.trans_lt (max_lt hxr hyr)
  refine ⟨⟨(hC01 hl.1).1.trans hzlo,hzhi.trans_le (hC01 hr.1).2⟩,?_⟩
  intro hzA
  have hzC:z∈C:=by simp [C,hzA]
  rcases le_or_gt z x with h|h
  · have hzl:z≤l:=hMax ⟨hzC,h⟩
    have hEq:z=l:=le_antisymm hzl hzlo
    have hxe:x=l:=by
      by_contra he
      have hxl:l<x:=lt_of_le_of_ne hlx (Ne.symm he)
      have hzMin:l<min x y:=lt_min hxl hly
      exact not_lt_of_ge (hEq ▸ hz.1 : min x y≤l) hzMin
    exact hNot (hxe.symm ▸ (hEq ▸ hzA))
  · exact not_lt_of_ge (hMin ⟨hzC,h⟩) hzhi

/-- The true normalized phases of any finite family have a finite
real sample set, with real interpolation avoiding the marked phases. -/
theorem finite_phase_interval_samples {A:Set ℂ}(hA:A.Finite):
    ∃B:Set ℝ,B.Finite∧∀u:ℂ,‖u‖=1→u∉A→∃x:ℝ,phaseAngle x=u∧
      ∃y∈B,∀t∈uIcc x y,phaseAngle t∉A:=by
  let M:=Ico (0:ℝ) 1∩phaseAngle ⁻¹' A
  have hI:InjOn phaseAngle M:=by
    intro x hx y hy he
    exact phase_eq_of_normalized_turn hx.1.1 (by simpa only [zero_add] using hx.1.2)
      hy.1.1 (by simpa only [zero_add] using hy.1.2) he
  have hM:M.Finite:=Set.Finite.of_finite_image (hA.subset (by rintro _ ⟨t,ht,rfl⟩;exact ht.2)) hI
  obtain ⟨B,hB,hSam⟩:=finite_mark_interval_samples hM (show M⊆Ico 0 1 from inter_subset_left)
  refine ⟨B,hB,?_⟩
  intro u hu hNot
  obtain ⟨θ,hθ⟩:=exists_real_angle hu
  obtain ⟨j,hj0,hj1⟩:=normalize_angle_interval 0 θ
  let x:=θ+j
  have hx:x∈Ico (0:ℝ) 1:=⟨hj0,by simpa only [zero_add] using hj1⟩
  have hXu:phaseAngle x=u:=by rw [show phaseAngle x=phaseAngle θ from phaseAngle_add_int θ j,hθ]
  have hxN:x∉M:=fun h=>hNot (hXu ▸ h.2)
  obtain ⟨y,hy,hyI⟩:=hSam x hx hxN
  exact ⟨x,hXu,y,hy,fun t ht h=>((hyI ht).2 ⟨(hyI ht).1,h⟩)⟩

end GeneralMultibrot.ActualFiniteAngleSamples
