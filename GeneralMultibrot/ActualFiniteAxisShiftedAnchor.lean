/- Cyclic contraction of the genuine marked lifted lines when the
base anchor itself need not belong to the full middle. A boundedly
near true middle point suffices; strict contraction is used only
on middle pairs, while the based map fixes the actual anchor. -/
module
public import GeneralMultibrot.ActualCyclicAxisNear
public import GeneralMultibrot.ActualFilledMiddleGeodesicContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_finite_axis_shifted_anchor {q:ℕ}(hq:0<q)(next:Fin q→Fin q){k C B:ℝ}
    (hk:0<k)(hk1:k<1)(hC:0≤C)(hB:0≤B)
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (L:Fin q→Set ℂ)(hL:∀i,(L i).Nonempty)(hLb:∀i,L i⊆ball (0:ℂ) 1)
    {o:ℂ}(ho:‖o‖<1)(hoB:dd 0 o≤B)
    (hCon:∀i,∀z∈L i,dd (G o) (G z)≤k*dd o z)
    (hNear:∀i,∀z∈L (next i),∃w∈L i,dd (G z) w≤C):
    ∀i,∃w∈L i,dd 0 w<(C+2*B)/(1-k)+1:=by
  let A:=fun i:Fin q=>(dd (0:ℂ)) '' L i
  let m:=fun i:Fin q=>sInf (A i)
  have hA:∀i,(A i).Nonempty:=fun i=>(hL i).image _
  have hBdd:∀i,BddBelow (A i):=by
    intro i
    refine ⟨0,?_⟩
    rintro a ⟨z,hz,rfl⟩
    exact dd_nonneg (by simp) (mem_ball_zero_iff.1 (hLb i hz))
  have hM:∀i,∀z∈L i,m i≤dd 0 z:=fun i z hz=>
    csInf_le (hBdd i) (mem_image_of_mem _ hz)
  have hGo:‖G o‖<1:=mem_ball_zero_iff.1 (hGm (mem_ball_zero_iff.2 ho))
  have hGoB:dd 0 (G o)≤B:=by
    have H:=dd_map hG hGm (show ‖(0:ℂ)‖<1 by simp) ho
    rw [hG0] at H
    exact H.trans hoB
  have hIneq:∀i,∀z∈L (next i),m i≤k*dd 0 z+(C+2*B):=by
    intro i z hz
    have hzN:=mem_ball_zero_iff.1 (hLb _ hz)
    have hGz:=mem_ball_zero_iff.1 (hGm (mem_ball_zero_iff.2 hzN))
    obtain ⟨w,hw,hD⟩:=hNear i z hz
    have hW:=mem_ball_zero_iff.1 (hLb i hw)
    have hGoZ:=dd_tri (show ‖(0:ℂ)‖<1 by simp) hGo hGz
    have hOZ:=dd_tri ho (show ‖(0:ℂ)‖<1 by simp) hzN
    rw [dd_comm o 0] at hOZ
    have hGbound:dd 0 (G z)≤k*dd 0 z+2*B:=by
      have H:=hCon _ z hz
      have H2:=mul_le_mul_of_nonneg_left hOZ hk.le
      nlinarith [mul_le_mul_of_nonneg_left hoB hk.le,mul_le_mul_of_nonneg_right hk1.le hB]
    calc
      _≤dd 0 w:=hM i w hw
      _≤dd 0 (G z)+dd (G z) w:=dd_tri (by simp) hGz hW
      _≤_:=by linarith
  have hCyc:∀i,m i≤k*m (next i)+(C+2*B):=by
    intro i
    have hm:(m i-(C+2*B))/k≤m (next i):=
      le_csInf (hA _) (by
        rintro a ⟨z,hz,rfl⟩
        exact (div_le_iff₀ hk).2 (by linarith [hIneq i z hz]))
    have hh: m i-(C+2*B)≤m (next i)*k:=(div_le_iff₀ hk).1 hm
    linarith
  obtain ⟨i,hi,hMax⟩:=Finset.exists_max_image Finset.univ m (by
    exact ⟨⟨0,hq⟩,Finset.mem_univ _⟩)
  have hNext:m (next i)≤m i:=hMax _ (Finset.mem_univ _)
  have hMmax:m i≤(C+2*B)/(1-k):=(le_div_iff₀ (sub_pos.2 hk1)).2
    (by nlinarith [hCyc i,mul_le_mul_of_nonneg_left hNext hk.le])
  have hBound:∀j,m j≤(C+2*B)/(1-k):=fun j=>(hMax j (Finset.mem_univ _)).trans hMmax
  intro i
  have H:m i<(C+2*B)/(1-k)+1:=(hBound i).trans_lt (by linarith)
  obtain ⟨a,ha,h⟩:=exists_lt_of_csInf_lt (hA i) H
  obtain ⟨w,hw,rfl⟩:=ha
  exact ⟨w,hw,h⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
