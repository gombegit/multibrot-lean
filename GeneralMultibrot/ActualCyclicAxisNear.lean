/- Quantitative cyclic axis lemma: use infima of literal hyperbolic
distance to the true marked lifted lines. A common inverse map
contracting the anchored geodesic to each point and meeting the next
line within bounded distance forces every marked line uniformly near
the actual anchor. No arbitrary per-level shortest representative
or finite cutoff is assumed. -/
module
public import GeneralMultibrot.ActualMarkedCycleContraction
public import GeneralMultibrot.ActualGeodesicInverseLipschitz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_cyclic_axis_near {q:ℕ}(hq:2≤q){k C:ℝ}(hk:0<k)(hk1:k<1)(hC:0≤C)
    {G:ℂ→ ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (L:Fin q→ Set ℂ)(hL:∀i,(L i).Nonempty)(hLb:∀i,L i⊆ball (0:ℂ) 1)
    (hCon:∀i,∀z∈L i,∀x∈Icc (0:ℝ) 1,
      ‖deriv G ((x:ℂ)*z)‖*(1-‖(x:ℂ)*z‖^2)≤k*(1-‖G ((x:ℂ)*z)‖^2))
    (hNear:∀i,∀z∈L (childSuccessor hq i),∃w∈L i,dd (G z) w≤C):
    ∀i,∃w∈L i,dd 0 w<C/(1-k)+1:=by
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
  have hIneq:∀i,∀z∈L (childSuccessor hq i),m i≤k*dd 0 z+C:=by
    intro i z hz
    have hzN:=mem_ball_zero_iff.1 (hLb _ hz)
    have hGz:=mem_ball_zero_iff.1 (hGm (mem_ball_zero_iff.2 hzN))
    obtain ⟨w,hw,hD⟩:=hNear i z hz
    have hW:=mem_ball_zero_iff.1 (hLb i hw)
    have hContr:=actual_radial_disk_map_contraction hG hGm hG0 hzN hk.le (hCon _ z hz)
    calc
      _≤dd 0 w:=hM i w hw
      _≤dd 0 (G z)+dd (G z) w:=dd_tri (by simp) hGz hW
      _≤k*dd 0 z+C:=add_le_add hContr hD
  have hCyc:∀i,m i≤k*m (childSuccessor hq i)+C:=by
    intro i
    have hm:(m i-C)/k≤m (childSuccessor hq i):=
      le_csInf (hA _) (by
        rintro a ⟨z,hz,rfl⟩
        exact (div_le_iff₀ hk).2 (by linarith [hIneq i z hz]))
    have hh: m i-C≤m (childSuccessor hq i)*k:=(div_le_iff₀ hk).1 hm
    linarith
  have hBound:=actual_uniform_cyclic_core_bound hq hk.le hk1 hC m hCyc
  intro i
  have H:m i<C/(1-k)+1:=(hBound i).trans_lt (by linarith)
  obtain ⟨a,ha,haL⟩:=exists_lt_of_csInf_lt (hA i) H
  obtain ⟨w,hw,rfl⟩:=ha
  exact ⟨w,hw,haL⟩

end GeneralMultibrot.ActualCircleEnergySeparation
