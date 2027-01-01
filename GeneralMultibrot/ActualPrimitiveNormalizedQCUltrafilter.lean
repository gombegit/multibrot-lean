/- The checked sequential normalized-QC compactness implies actual
compactness in the product compact-open topology of forward and
inverse maps, hence a joint limit along ANY ultrafilter used by the
finite atlas election. No reindexing to an unrelated ultrafilter. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import Mathlib.Topology.Metrizable.ContinuousMap
@[expose] public section
noncomputable section
open Set Filter Metric Topology Function
open NoWanderingDomains GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveNormalizedQCUltrafilter
set_option maxHeartbeats 2300000

def fc (H:ℂ≃ₜℂ):C(ℂ,ℂ):=⟨H,H.continuous⟩

theorem actual_locally_uniform_joint_any_filter
    {ι:Type*}{l:Filter ι}{F:ι→ℂ→ℂ}{G:ℂ→ℂ}(hG:Continuous G)
    (h:TendstoLocallyUniformly F G l):
    ∀z:ℂ,Tendsto (fun u:ι × ℂ=>F u.1 u.2) (l×ˢ𝓝 z) (𝓝 (G z)):=by
  intro z
  rw[tendstoLocallyUniformly_iff_forall_tendsto] at h
  have h1:Tendsto (fun u:ι × ℂ=>G u.2) (l×ˢ𝓝 z) (𝓝 (G z)):=
    (hG.tendsto z).comp tendsto_snd
  refine Metric.tendsto_nhds.2 fun ε hε=>?_
  filter_upwards[h z (Metric.dist_mem_uniformity (half_pos hε)),
    Metric.tendsto_nhds.1 h1 (ε/2) (half_pos hε)] with u h2 h3
  have h2':dist (G u.2) (F u.1 u.2)<ε/2:=h2
  linarith[dist_triangle_left (F u.1 u.2) (G z) (G u.2)]

theorem actual_normalized_QC_ultrafilter_pair
    {ι:Type*}(l:Ultrafilter ι){D:ι→ℂ≃ₜℂ}{K:ℝ}
    (hD:∀j,IsQCGeometric (D j) K)(h0:∀j,D j 0=0)(h1:∀j,D j 1=1):
    ∃E:ℂ≃ₜℂ,IsQCGeometric E K∧E 0=0∧E 1=1∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>D u.1 u.2) (l×ˢ𝓝 z) (𝓝 (E z)))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(D u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (E.symm z))):=by
  classical
  let S:Set (C(ℂ,ℂ)×C(ℂ,ℂ)):={p|∃H:ℂ≃ₜℂ,IsQCGeometric H K∧H 0=0∧H 1=1∧p=(fc H,fc H.symm)}
  have hSeq:IsSeqCompact S:=by
    intro x hx
    choose H hH hH0 hH1 hxEq using hx
    obtain ⟨φ,E,hφ,hEQ,hJ,hJI⟩:=actual_normalized_QC_subseq_pair hH hH0 hH1
    have hE0:E 0=0:=tendsto_nhds_unique (hJ 0).pt
      (tendsto_const_nhds.congr (fun n=>(hH0 (φ n)).symm))
    have hE1:E 1=1:=tendsto_nhds_unique (hJ 1).pt
      (tendsto_const_nhds.congr (fun n=>(hH1 (φ n)).symm))
    have hF:Tendsto (fun n=>fc (H (φ n))) atTop (𝓝 (fc E)):=
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ((actual_joint_iff_local E.continuous).2 hJ)
    have hI:Tendsto (fun n=>fc (H (φ n)).symm) atTop (𝓝 (fc E.symm)):=
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ((actual_joint_iff_local E.symm.continuous).2 hJI)
    refine ⟨(fc E,fc E.symm),⟨E,hEQ,hE0,hE1,rfl⟩,φ,hφ,?_⟩
    exact (hF.prodMk_nhds hI).congr (fun n=>(hxEq (φ n)).symm)
  have hS:IsCompact S:=hSeq.isCompact
  let U:ι→C(ℂ,ℂ)×C(ℂ,ℂ):=fun j=>(fc (D j),fc (D j).symm)
  have hU:∀j,U j∈S:=fun j=>⟨D j,hD j,h0 j,h1 j,rfl⟩
  obtain ⟨p,hp,hLim⟩:=hS.ultrafilter_le_nhds (l.map U)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall hU)))
  obtain ⟨E,hEQ,hE0,hE1,rfl⟩:=hp
  have hLim':Tendsto U l (𝓝 (fc E,fc E.symm)):=hLim
  have hF:Tendsto (fun j=>fc (D j)) l (𝓝 (fc E)):=hLim'.fst_nhds
  have hI:Tendsto (fun j=>fc (D j).symm) l (𝓝 (fc E.symm)):=hLim'.snd_nhds
  exact ⟨E,hEQ,hE0,hE1,
    actual_locally_uniform_joint_any_filter E.continuous
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hF),
    actual_locally_uniform_joint_any_filter E.symm.continuous
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hI)⟩

end GeneralMultibrot.ActualPrimitiveNormalizedQCUltrafilter
