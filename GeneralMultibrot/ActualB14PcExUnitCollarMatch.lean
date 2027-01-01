/-  Genuine local matching of arbitrary normalized comparison D
on the full closed unit disk, with two separately disk-supported
global QC corrections. Its construction uses two existing
round QC fragments, not a uniform bound or isotopy hypothesis. -/
module
public import GeneralMultibrot.ActualAKLSAnnularQCFragment
public import GeneralMultibrot.ActualB14PcExGeneralInversionQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSAnnularQCFragment
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3800000

theorem actual_PcEx_unit_match (D:ℂ≃ₜℂ)
    {bD:NoWanderingDomains.BeltramiCoeff}(hD:NoWanderingDomains.IsQCAnalytic D bD)
    (hD0:D 0=0){r:ℝ}(hr:1<r):
    ∃S T:ℂ≃ₜℂ,∃β γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic S β∧NoWanderingDomains.IsQCAnalytic T γ∧
      S 0=0∧T 0=0∧
      (∀z:ℂ,r≤‖z‖→S z=z)∧(∀z:ℂ,r≤‖z‖→T z=z)∧
      ∀z:ℂ,‖z‖≤1→T (D (S z))=z:=by
  have hrp:0<r:=zero_lt_one.trans hr
  obtain ⟨η,hη,hSmall⟩:=Metric.continuousAt_iff.1 (D.continuous.continuousAt (x:=0)) r hrp
  let e:ℝ:=min (η/2) (1/2)
  have he:0<e:=lt_min (half_pos hη) (by norm_num)
  have heη:e<η:=(min_le_left _ _).trans_lt (by linarith)
  have he1:e<1:=(min_le_right _ _).trans_lt (by norm_num)
  let M:ℂ→ℂ:=fun z=>(e:ℂ)*z
  obtain ⟨bM,hM,_⟩:=actual_affine_QC_one (a:=(e:ℂ)) (Complex.ofReal_ne_zero.2 he.ne') 0
  have hMq:NoWanderingDomains.IsQCAnalytic M bM:=by simpa[M] using hM
  let K:=closedBall (0:ℂ) 1
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hKn:K.Nonempty:=⟨0,by simp[K]⟩
  have hK0:K⊆ball 0 r:=closedBall_subset_ball hr
  have hMK:M '' K⊆ball 0 r:=by
    rintro z ⟨w,hw,rfl⟩
    have hn:‖w‖≤1:=mem_closedBall_zero_iff.1 hw
    rw[mem_ball_zero_iff,show M w=(e:ℂ)*w from rfl,norm_mul,norm_real,Real.norm_of_nonneg he.le]
    exact ((mul_le_mul_of_nonneg_left hn he.le).trans (by simpa using he1.le)).trans_lt hr
  obtain ⟨s,β,hs,⟨V,hVo,hKV,hSe⟩,t,ht,hSout⟩:=
    actual_disk_QC_fragment_radius hMq hrp hK hKn hK0 hMK
  let S:=hs.1.1.homeomorph s
  have hS:NoWanderingDomains.IsQCAnalytic S β:=hs
  have hS0:S 0=0:=by
    change s 0=0
    rw[hSe (hKV (by simp[K])),show M 0=0 by simp[M]]
  have hSK:∀z∈K,S z=M z:=fun z hz=>hSe (hKV hz)
  have hSO:∀z:ℂ,r≤‖z‖→S z=z:=fun z hz=>hSout z (ht.le.trans hz)
  let J:=S.trans D
  have hJ0:J 0=0:=by change D (S 0)=0;rw[hS0,hD0]
  obtain ⟨bJ,hJ,_⟩:=actual_qc_comp_bound hD hS
  have hJ':NoWanderingDomains.IsQCAnalytic J bJ:=hJ
  have hJhomeo:hJ'.1.1.homeomorph (⇑J)=J:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩:=hJ'.inverse_isQCAnalytic
  rw[hJhomeo] at hI
  let C:=J '' K
  have hC:IsCompact C:=hK.image J.continuous
  have hC0:(0:ℂ)∈C:=⟨0,by simp[K],hJ0⟩
  have hCn:C.Nonempty:=⟨0,hC0⟩
  have hCr:C⊆ball 0 r:=by
    rintro z ⟨w,hw,rfl⟩
    have hwNorm:‖w‖≤1:=mem_closedBall_zero_iff.1 hw
    have hN:dist (M w) (0:ℂ)<η:=by
      rw[dist_zero_right,show M w=(e:ℂ)*w from rfl,norm_mul,norm_real,Real.norm_of_nonneg he.le]
      exact ((mul_le_mul_of_nonneg_left hwNorm he.le).trans (by simp)).trans_lt heη
    change D (S w)∈ball 0 r
    rw[hSK w hw]
    have hh:=hSmall hN
    simpa[hD0] using hh
  have hJC:J.symm '' C⊆ball 0 r:=by
    rintro z ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rw[J.symm_apply_apply];exact hK0 hw
  obtain ⟨u,γ,hu,⟨W,hWo,hCW,hUE⟩,v,hv,hUO⟩:=
    actual_disk_QC_fragment_radius hI hrp hC hCn hCr hJC
  let T:=hu.1.1.homeomorph u
  have hT:NoWanderingDomains.IsQCAnalytic T γ:=hu
  have hT0:T 0=0:=by
    change u 0=0
    rw[hUE (hCW hC0)]
    exact (congrArg J.symm hJ0).symm.trans (J.symm_apply_apply 0)
  refine ⟨S,T,β,γ,hS,hT,hS0,hT0,hSO,fun z hz=>hUO z (hv.le.trans hz),?_⟩
  intro z hz
  change u (J z)=z
  rw[hUE (hCW (mem_image_of_mem J (show z∈K from mem_closedBall_zero_iff.2 hz))),J.symm_apply_apply]

end GeneralMultibrot.ActualB14PieceQc
