/- True C¹ local closeness of a jointly continuous holomorphic
collar family on a compact parameter space. Derived by a single
compact neighborhood and Cauchy's actual derivative bound. -/
module
public import GeneralMultibrot.ActualUniformGRDiskExtension
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualAKLSContinuousCollarFamily
set_option maxHeartbeats 2000000

theorem actual_holomorphic_family_c1_compact {I:Type*}
    [MetricSpace I][CompactSpace I]
    {U K:Set ℂ}(hU:IsOpen U)(hK:IsCompact K)(hKU:K⊆U)
    {m:I→ℂ→ℂ}(hm:∀i,DifferentiableOn ℂ (m i) U)
    (hC:ContinuousOn (fun p:I × ℂ=>m p.1 p.2) ((univ:Set I) ×ˢ U)):
    ∀i:I,∀ ε>0,∃V:Set I,IsOpen V∧i∈V∧∀j∈V,∀w∈K,
      ‖m j w-m i w‖ ≤ ε∧‖deriv (m j) w-deriv (m i) w‖ ≤ ε:=by
  obtain ⟨r,hr,hR⟩:=hK.exists_cthickening_subset_open hU hKU
  let T:=cthickening r K
  have hT:IsCompact T:=hK.cthickening
  have hTK:K⊆T:=fun z hz=>closedBall_subset_cthickening hz r (mem_closedBall_self hr.le)
  have hUC:UniformContinuousOn (fun p:I × ℂ=>m p.1 p.2) ((univ:Set I) ×ˢ T):=
    (isCompact_univ.prod hT).uniformContinuousOn_of_continuous (hC.mono (prod_mono subset_rfl hR))
  intro i ε hε
  let e:=min ε (ε*r)
  have he:0 < e:=lt_min hε (mul_pos hε hr)
  obtain ⟨δ,hδ,hClose⟩:=Metric.uniformContinuousOn_iff.1 hUC e he
  refine ⟨ball i δ,isOpen_ball,mem_ball_self hδ,?_⟩
  intro j hj w hw
  have hClose'(z:ℂ)(hz:z∈T):‖m j z-m i z‖ ≤ e:=by
    have h:=hClose (j,z) ⟨mem_univ _,hz⟩ (i,z) ⟨mem_univ _,hz⟩
      (by rw [Prod.dist_eq,dist_self,max_lt_iff];exact ⟨mem_ball.1 hj,hδ⟩)
    exact (by simpa only [dist_eq_norm] using h.le)
  refine ⟨(hClose' w (hTK hw)).trans (min_le_left _ _),?_⟩
  have hBall:closedBall w r⊆T:=closedBall_subset_cthickening hw _
  let F:ℂ→ℂ:=fun z=>m j z-m i z
  have hFd:DifferentiableOn ℂ F U:=(hm j).sub (hm i)
  have hB:=hBall.trans hR
  have hDer:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hFd.diffContOnCl_ball hB)
    (fun z hz=>hClose' z (hBall (sphere_subset_closedBall hz)))
  have heq:deriv F w=deriv (m j) w-deriv (m i) w:=
    (((hm j).differentiableAt (hU.mem_nhds (hKU hw))).hasDerivAt.sub
      ((hm i).differentiableAt (hU.mem_nhds (hKU hw))).hasDerivAt).deriv
  rw [heq] at hDer
  exact hDer.trans ((div_le_iff₀ hr).2 (min_le_right _ _))

end GeneralMultibrot.ActualAKLSContinuousCollarFamily
