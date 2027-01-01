/- A compact connected physical marking network leaves only
finitely many relevant bounded complementary components when the
missing compact region is away from it. Exhaust each true simply
connected component by its actual Riemann disk coordinate, with
analytic collar wholly in the already-defined open region. -/
module
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualSectorSimplyConnected
public import GeneralMultibrot.ActualAKLSAnalyticAnnularContour

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAKLSAnalyticAnnularContour
open TauCeti
namespace GeneralMultibrot.ActualAKLSFinitePhysicalHoles
set_option maxHeartbeats 4500000

structure PhysicalHole (C O:Set ℂ) where
  V : Set ℂ
  z : ℂ
  hz : z∈Oᶜ
  hV : V=connectedComponentIn Cᶜ z
  D : DiskCoordinates V z
  r : ℝ
  rpos : 0<r
  rlt : r<1
  contained : Oᶜ∩V⊆D.φ '' ball (0:ℂ) r
  h : ℝ
  hpos : 0<h
  collar : ∀w∈annularBand h,(r:ℂ)*w∈ball (0:ℂ) 1∧D.φ ((r:ℂ)*w)∈O

theorem actual_one_physical_hole {C O:Set ℂ}
    (hC:IsCompact C)(hConn:IsConnected C)(hO:IsOpen O)(hCO:C⊆O)
    (hMissing:IsCompact Oᶜ)(hHull:Oᶜ⊆filledHull C)
    {z:ℂ}(hz:z∈Oᶜ):∃P:PhysicalHole C O,P.V=connectedComponentIn Cᶜ z:=by
  let V:=connectedComponentIn Cᶜ z
  have hzC:z∈Cᶜ:=fun he=>hz (hCO he)
  have hVx:z∈V:=mem_connectedComponentIn hzC
  have hVo:IsOpen V:=hC.isClosed.isOpen_compl.connectedComponentIn
  have hVb:IsBounded V:=mem_filledHull_iff.1 (hHull hz)
  have hVcon:IsConnected V:=⟨⟨z,hVx⟩,isPreconnected_connectedComponentIn⟩
  have hVf:IsPreconnected Vᶜ:=CutTopology.compl_comp_preconn hC.isClosed hConn z
  have hVu:¬IsBounded Vᶜ:=fun hh=>NormedSpace.unbounded_univ ℝ ℂ
    (by rw [←union_compl_self V];exact hVb.union hh)
  have hVs:IsSimplyConnected V:=TauCeti.isSimplyConnected_of_filledHull_subset hVo hVcon
    (TauCeti.filledHull_eq_self hVf hVu).le
  obtain ⟨D⟩:=actual_disk_coordinates hVo hVs hVb hVx
  let S:=Oᶜ∩V
  have hScl:Oᶜ∩closure V=S:=by
    apply subset_antisymm
    · rintro p ⟨hpO,hpV⟩
      refine ⟨hpO,?_⟩
      by_contra hn
      have hpF:p∈frontier V:=by rw [frontier, hVo.interior_eq];exact ⟨hpV,hn⟩
      have hpC:p∈C:=by
        have hn':p∉Cᶜ:=TauCeti.frontier_connectedComponentIn_subset_compl hC.isClosed.isOpen_compl z hpF
        simpa using hn'
      exact hpO (hCO hpC)
    · exact fun p hp=>⟨hp.1,subset_closure hp.2⟩
  have hS:IsCompact S:=hScl ▸ hMissing.inter_right isClosed_closure
  have hSn:S.Nonempty:=⟨z,hz,hVx⟩
  have hP:IsCompact (D.ψ '' S):=hS.image_of_continuousOn (D.ψd.continuousOn.mono inter_subset_right)
  obtain ⟨p,hp,hMax⟩:=hP.exists_isMaxOn (hSn.image D.ψ) continuous_norm.continuousOn
  have hp1:‖p‖<1:=mem_ball_zero_iff.1 (D.ψb.mapsTo.image_subset (image_mono inter_subset_right hp))
  let r:ℝ:=(‖p‖+1)/2
  have hr:0<r:=by dsimp [r];linarith [norm_nonneg p]
  have hr1:r<1:=by dsimp [r];linarith
  have hLower:‖p‖<r:=by dsimp [r];linarith
  have hSinside:S⊆D.φ '' ball (0:ℂ) r:=by
    intro p' hp'
    have hN:‖D.ψ p'‖≤‖p‖:=hMax (mem_image_of_mem _ hp')
    exact ⟨D.ψ p',mem_ball_zero_iff.2 (hN.trans_lt hLower),D.left _ hp'.2⟩
  have hM:∀w∈ball (0:ℂ) 1,‖p‖<‖w‖→D.φ w∈O:=by
    intro w hw hn
    by_contra he
    have hφ:D.φ w∈V:=D.φb.mapsTo hw
    have hh:=hMax (mem_image_of_mem D.ψ (show D.φ w∈S from ⟨he,hφ⟩))
    rw [D.right _ hw] at hh
    exact (not_le_of_gt hn) hh
  let η:=min ((r-‖p‖)/2) ((1-r)/2)
  have hη:0<η:=lt_min (half_pos (sub_pos.2 hLower)) (half_pos (sub_pos.2 hr1))
  have hηL:‖p‖<r-η:=by dsimp [η];linarith [min_le_left ((r-‖p‖)/2) ((1-r)/2)]
  have hηU:r+η<1:=by dsimp [η];linarith [min_le_right ((r-‖p‖)/2) ((1-r)/2)]
  have hLow:Continuous (fun t:ℝ=>r*Real.exp (2*Real.pi*(-t))):=by fun_prop
  have hHigh:Continuous (fun t:ℝ=>r*Real.exp (2*Real.pi*t)):=by fun_prop
  have h0L:∀ᶠ t in 𝓝 (0:ℝ),r-η<r*Real.exp (2*Real.pi*(-t)):=hLow.continuousAt.eventually
    (Ioi_mem_nhds (by simp;linarith))
  have h0U:∀ᶠ t in 𝓝 (0:ℝ),r*Real.exp (2*Real.pi*t)<r+η:=hHigh.continuousAt.eventually
    (Iio_mem_nhds (by simp;linarith))
  obtain ⟨s,hs,hS'⟩:=Metric.mem_nhds_iff.1 (h0L.and h0U)
  let h:=s/2
  have hh:0<h:=half_pos hs
  have hhS:h∈ball (0:ℝ) s:=by rw [mem_ball_zero_iff,Real.norm_of_nonneg hh.le];dsimp [h];linarith
  have hSpec:=hS' hhS
  change r-η<r*Real.exp (2*Real.pi*(-h))∧r*Real.exp (2*Real.pi*h)<r+η at hSpec
  refine ⟨⟨V,z,hz,rfl,D,r,hr,hr1,hSinside,h,hh,?_⟩,rfl⟩
  intro w hw
  have hUpper:‖(r:ℂ)*w‖<1:=by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact ((mul_lt_mul_of_pos_left hw.2 hr).trans hSpec.2).trans hηU
  have hLt:‖p‖<‖(r:ℂ)*w‖:=by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact (hηL.trans hSpec.1).trans (mul_lt_mul_of_pos_left hw.1 hr)
  exact ⟨mem_ball_zero_iff.2 hUpper,hM _ (mem_ball_zero_iff.2 hUpper) hLt⟩

theorem actual_finite_missing_components {C O:Set ℂ}(hC:IsClosed C)(hCO:C⊆O)(hMissing:IsCompact Oᶜ):
    ∃𝒱:Finset (Set ℂ),(∀V∈𝒱,∃z∈Oᶜ,V=connectedComponentIn Cᶜ z)∧
      Oᶜ⊆⋃ V∈𝒱,V∧
      ∀V∈𝒱,∀W∈𝒱,V≠W→Disjoint V W:=by
  classical
  let U(z:{p:ℂ // p∈Oᶜ}):Set ℂ:=connectedComponentIn Cᶜ z
  have hU(z:{p:ℂ // p∈Oᶜ}):IsOpen (U z):=hC.isOpen_compl.connectedComponentIn
  have hCover:Oᶜ⊆⋃ z:{p:ℂ // p∈Oᶜ},U z:=by
    intro z hz
    exact mem_iUnion.2 ⟨⟨z,hz⟩,mem_connectedComponentIn (fun he=>hz (hCO he))⟩
  obtain ⟨S,hS⟩:=hMissing.elim_finite_subcover U hU hCover
  let T:=S.image U
  refine ⟨T,?_,?_,?_⟩
  · intro V hV
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.1 hV
    exact ⟨z,z.2,rfl⟩
  · intro p hp
    obtain ⟨z,hz⟩:=mem_iUnion.1 (hS hp)
    obtain ⟨hzS,hpU⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨U z,mem_iUnion.2 ⟨Finset.mem_image.2 ⟨z,hzS,rfl⟩,hpU⟩⟩
  · intro V hV W hW hne
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.1 hV
    obtain ⟨w,_,rfl⟩:=Finset.mem_image.1 hW
    apply disjoint_left.2
    intro p hp hp'
    exact hne ((connectedComponentIn_eq hp).trans (connectedComponentIn_eq hp').symm)

end GeneralMultibrot.ActualAKLSFinitePhysicalHoles
