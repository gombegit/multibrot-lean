/- A sequence of genuine fixed boundary-label returns close on the
literal observation W has exact same-model compact hybrid limit.
Uniform QC bounds and the true nonzero critical-value anchor are
used, not uniform compactness of arbitrary parameter sets. -/
module
public import GeneralMultibrot.ActualPrimitiveActualChartTrappedCoreConfinement
public import GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
public import GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
public import GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
public import GeneralMultibrot.ActualPrimitiveFixedTargetRawHybridEquality
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
public import GeneralMultibrot.ActualPrimitiveSmallQCCompactness
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveActualChartTrappedCoreConfinement
open GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
open GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
open GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
open GeneralMultibrot.ActualPrimitiveFixedTargetRawHybridEquality
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveSmallQCCompactness GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualUniformGRTubingQC (geom_of_analytic)
namespace GeneralMultibrot.ActualPrimitiveFixedChartBoundaryHybridLimit
set_option maxHeartbeats 5000000

theorem actual_fixed_chart_boundary_hybrid_limit
    {ι:Type*}(l:Ultrafilter ι){d:ℕ}(hd:2≤d)
    (X:CopyCorridorRoomChart d hd)(hy:X.a∈frontier (multibrotSet d))
    {F:ι→ℂ→ℂ}{K:ι→Set ℂ}(hK:∀j,IsPreconnected (K j))(hK0:∀j,(0:ℂ)∈K j)
    (hKQ:∀j,K j⊆X.model.Q)(hInv:∀j,MapsTo (F j) (K j) (K j))
    (hClose:∀j z,z∈closure X.model.W→dist (F j z) (X.G z)≤X.model.R)
    (hConv:TendstoUniformlyOn F X.G l (closure X.model.W))
    {J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}{Δ:ℝ}(hΔ:1≤Δ)
    (hJ:∀j,IsQCAnalytic (J j) (β j))(hJK:∀j,(β j).K≤Δ)(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''K j=filledJuliaSet d X.a)
    (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    {ξ:ℝ}(hξ:0<ξ)
    (hConj:∀j z,greenPotential d X.a (J j z)<ξ→
      J j (F j z)=criticalIter d X.a (J j z)):
    ∃G:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic G γ∧IsQCGeometric G Δ∧
      G 0=0∧G (X.G 0)=X.a∧G ''fill X.frame=filledJuliaSet d X.a∧
      (∀ᵐ z:ℂ,z∈fill X.frame→DifferentiableAt ℂ G z)∧
      (∀z∈X.model.W,greenPotential d X.a (G z)<ξ→
        G (X.G z)=criticalIter d X.a (G z))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (G z)))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (G.symm z))):=by
  have hW0:(0:ℂ)∈X.model.W:=X.model.HW (subset_closure X.model.zero)
  have hMark(j:ι):J j (F j 0)=X.a:=by
    have hz:greenPotential d X.a (J j 0)<ξ:=by rw[hJ0 j,greenPotential_zero_of_mem hd X.connectedLabel];exact hξ
    simpa[hJ0 j,criticalIter,zero_pow (by omega:d≠0)] using hConj j 0 hz
  have hNZ(j:ι):F j 0≠0:=fun he=>X.nonzeroLabel (by rw[←hMark j,he,hJ0 j])
  have hGeom(j:ι):IsQCGeometric (J j) Δ:=actual_geom_QC_mono (geom_of_analytic (hJ j)) (hJK j)
  obtain ⟨G,hG,hG0,hGM,hJoint,hInvJ⟩:=actual_moving_anchors_QC_ultrafilter l hGeom hJ0
    (fun j=>F j 0) (fun _=>X.a) hNZ (fun _=>X.nonzeroLabel) hMark X.scale X.nonzeroLabel
    (hConv.tendsto_at (subset_closure hW0)) tendsto_const_nhds
  obtain ⟨γ,hNorm,hGQC⟩:=isQCAnalytic_of_isQCGeometric hΔ hG
  let Kg:=G.symm ''filledJuliaSet d X.a
  let O:=X.model.W∩{z:ℂ|greenPotential d X.a (G z)<ξ}
  have hKg:IsCompact Kg:=(isCompact_filledJuliaSet hd X.a).image G.symm.continuous
  have hGO:IsOpen O:=X.model.Wopen.inter (isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk G.continuous)) continuous_const)
  have hOcore:Kg⊆fill X.frame:=by
    rintro _ ⟨z,hz,rfl⟩
    let x:=G.symm z
    have hLoc:Tendsto (fun j=>(J j).symm z) l (𝓝 x):=
      (hInvJ z).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hMem:∀j,(J j).symm z∈K j:=by
      intro j
      obtain ⟨w,hw,he⟩:= (hMap j).symm ▸ hz
      have he' := he.trans ((J j).apply_symm_apply z).symm
      exact (J j).injective he' ▸ hw
    have hW:∀j,(J j).symm z∈closure X.model.W:=fun j=>subset_closure
      (actual_chart_core_in_observation hd X (hK j) (hK0 j) (hKQ j) (hInv j) (hClose j) (hMem j))
    have hxW:x∈closure X.model.W:=isClosed_closure.mem_of_tendsto hLoc (Eventually.of_forall hW)
    have hV(k:ℕ):∀ᶠ j in l,(F j)^[k] ((J j).symm z)∈closure X.model.W:=
      Eventually.of_forall fun j=>subset_closure (actual_chart_core_in_observation hd X (hK j)
        (hK0 j) (hKQ j) (hInv j) (hClose j) ((hInv j).iterate k (hMem j)))
    have hI(k:ℕ):Tendsto (fun j=>(F j)^[k] ((J j).symm z)) l (𝓝 (X.G^[k] x))∧
        X.G^[k] x∈closure X.model.W:=by
      induction k with
      |zero=>exact ⟨by simpa using hLoc,by simpa using hxW⟩
      |succ k ih=>
        let u(j:ι):ℂ:=(F j)^[k] ((J j).symm z)
        have hX:= (X.model.gcont _ ih.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ih.1,hV k⟩)
        have hNext:Tendsto (fun j=>F j (u j)) l (𝓝 (X.G (X.G^[k] x))):=by
          rw[Metric.tendsto_nhds] at hX ⊢
          intro ε hε
          filter_upwards[Metric.tendstoUniformlyOn_iff.1 hConv (ε/2) (half_pos hε),
            hX (ε/2) (half_pos hε),hV k] with j hj hu hjW
          have he:=hj (u j) hjW
          rw[dist_comm] at he
          have hsum:=add_lt_add he hu
          rw[add_halves] at hsum
          exact (dist_triangle (F j (u j)) (X.G (u j)) _).trans_lt hsum
        have hn:Tendsto (fun j=>(F j)^[k+1] ((J j).symm z)) l (𝓝 (X.G^[k+1] x)):=by
          simpa only[iterate_succ_apply'] using hNext
        exact ⟨hn,isClosed_closure.mem_of_tendsto hn (hV (k+1))⟩
    exact fun k=>X.sub (X.Nsub (X.model.Wmodel (hI k).2))
  have hKgO:Kg⊆O:=by
    intro z hz
    have hGz:greenPotential d X.a (G z)=0:=by
      obtain ⟨w,hw,rfl⟩:=hz
      rw[G.apply_symm_apply,greenPotential_zero_of_mem_filled hd hw]
    refine ⟨?_,hGz.trans_lt hξ⟩
    have hW:fill X.frame⊆X.model.W:=by rw[←X.scaled];exact X.model.core.trans (subset_closure.trans X.model.HW)
    exact hW (hOcore hz)
  have hGC(z:ℂ)(hz:z∈O):G (X.G z)=criticalIter d X.a (G z):=by
    have hZ:Tendsto (fun j=>J j z) l (𝓝 (G z)):=(hJoint z).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hGreen:=((continuous_greenPotential d hd).tendsto (X.a,G z)).comp
      ((tendsto_const_nhds (x:=X.a)).prodMk_nhds hZ)
    have hEv:∀ᶠ j in l,greenPotential d X.a (J j z)<ξ:=hGreen.eventually_mem (Iio_mem_nhds hz.2)
    have hPz:=hConv.tendsto_at (subset_closure hz.1)
    have hL: Tendsto (fun j=>J j (F j z)) l (𝓝 (G (X.G z))):=(hJoint (X.G z)).comp (tendsto_id.prodMk hPz)
    have hR:Tendsto (fun j=>criticalIter d X.a (J j z)) l (𝓝 (criticalIter d X.a (G z))):=by
      simpa[criticalIter] using (hZ.pow d).add (tendsto_const_nhds (x:=X.a))
    exact tendsto_nhds_unique hL (hR.congr' (hEv.mono fun j hj=>(hConj j z hj).symm))
  have hGMap:G ''Kg=filledJuliaSet d X.a:=by dsimp[Kg];rw[image_image];simp
  have hSame:fill X.frame=Kg:=actual_corridor_frame_core_from_limit hd X.frame X.connectedLabel
    hG0 hG0 (hOcore.trans (fill_sub_source X.frame)) hGMap (fun z hz=>hGC z (hKgO hz))
  have hGHol:DifferentiableOn ℂ X.G O:= (actual_jet_frame_holomorphic hd X.frame).mono
    (inter_subset_left.trans (subset_closure.trans (X.model.Wmodel.trans (X.Nsub.trans X.sub))))
  obtain ⟨G',γ',hG',hG'0,hG'M,hOutside,hG'C,hG'AE⟩:=
    actual_boundary_weak_QC_to_hybrid hd hy hKg.isClosed hGO hKgO hGHol hGQC hG0 hGMap hGC
  have hEq:G'=G:=actual_fixed_target_raw_equals_corrected_hybrid (isCompact_filledJuliaSet hd X.a)
    hJ hMap hAE hG' hG'AE hG'M hGMap hOutside hInvJ
  have hGAE:∀ᵐ z:ℂ,z∈fill X.frame→DifferentiableAt ℂ G z:=by rw[hSame,←hEq];exact hG'AE
  exact ⟨G,γ,hGQC,hG,hG0,hGM,hSame.symm ▸ hGMap,hGAE,
    fun z hz hGreen=>hGC z ⟨hz,hGreen⟩,hJoint,hInvJ⟩
end GeneralMultibrot.ActualPrimitiveFixedChartBoundaryHybridLimit
