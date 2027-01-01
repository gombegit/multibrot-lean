/-
Private general-degree Multibrot. Analytic physical boundary patch
of a bounded simply connected disk: the normalized chart has genuine
local reflected ideal limits whenever the physical axis is outside
the disk and the right half is inside. This does not assume global
Jordan boundary or local connectedness.
-/
module
public import GeneralMultibrot.ActualDiskRectangleSide

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDiskRectangleSide GeneralMultibrot.ActualStarDiskIdealArcs
open GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualAnalyticBoundaryGerm
set_option maxHeartbeats 1800000

/-- True analytic boundary patch, narrowed only in ordinate to
make compact axis intervals available. Its complete lower-side
unit-circle limit is the true Riemann ideal coordinate. -/
theorem actual_analytic_boundary_patch_germ {D:Set ℂ} {P ψ:ℂ→ℂ} {x:ℂ}
    (hD:IsOpen D) (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    {h a b c d:ℝ} (hh:0<h) (hac:a<c) (hcd:c<d) (hdb:d<b)
    (hPd:DifferentiableOn ℂ P (Ioo (-h) h ×ℂ Ioo a b))
    (hPm:MapsTo P (cutSector h a b) D)
    (hP0:∀z∈cutSector h a b,P z≠x)
    (hAxis:∀s∈Ioo a b,P ((s:ℂ)*I)∉D) {s:ℝ} (hs:s∈Ioo c d) :
    Nonempty (SideGerm (ψ∘P) h c d s) := by
  let U:=Ioo (-h) h ×ℂ Ioo a b
  let V:=cutSector h c d
  let Q:=cutSector h a b
  let g:=ψ∘P
  have hU:IsOpen U:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hVsub:V⊆Q:=fun z hz=>⟨hz.1,⟨hac.trans hz.2.1,hz.2.2.trans hdb⟩⟩
  have hVU:V⊆U:=fun z hz=>mem_reProdIm.2 ⟨⟨(neg_lt_zero.2 hh).trans hz.1.1,hz.1.2⟩,(hVsub hz).2⟩
  have hgd:DifferentiableOn ℂ g V:=hψ.differentiableOn.comp (hPd.mono hVU) (hPm.comp hVsub)
  have hIn(z:ℂ)(hz:z∈V):‖g z‖<1:=mem_ball_zero_iff.1 (hψ.mapsTo (hPm (hVsub hz)))
  have hNonzero(z:ℂ)(hz:z∈V):g z≠0:=fun he=>hP0 z (hVsub hz)
    (hψ.bijOn.injOn (hPm (hVsub hz)) hψ.base_mem (he.trans hψ.map_base.symm))
  let S:= (fun t:ℝ=>(t:ℂ)*I) '' Icc c d
  have hSc:IsCompact S:=isCompact_Icc.image (by fun_prop)
  have hSU:S⊆U:=by
    rintro z ⟨t,ht,rfl⟩
    exact mem_reProdIm.2 ⟨by simp [hh],by simpa using And.intro (hac.trans_le ht.1) (ht.2.trans_lt hdb)⟩
  have hSout:∀z∈S,P z∉D:=by
    rintro z ⟨t,ht,rfl⟩
    exact hAxis t ⟨hac.trans_le ht.1,ht.2.trans_lt hdb⟩
  obtain ⟨hInv,hId⟩:=CanonicalQuadCore.inv_holo hD hψ.differentiableOn hψ.bijOn.injOn
  let inv:=invFunOn ψ D
  have hψim:ψ '' D=ball (0:ℂ) 1:=hψ.bijOn.image_eq
  have hLow:∀ε>0,∃δ>0,∀z∈V,z.re<δ→Real.exp (-ε)<‖g z‖:=by
    intro ε hε
    let v:=Real.exp (-ε)
    have hv:v<1:=Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)
    let C:=inv '' closedBall (0:ℂ) v
    have hCsub:closedBall (0:ℂ) v⊆ψ '' D:=by rw [hψim];exact closedBall_subset_ball hv
    have hC:IsCompact C:=(isCompact_closedBall _ _).image_of_continuousOn (hId.continuousOn.mono hCsub)
    have hCD:C⊆D:=by rintro z ⟨w,hw,he⟩;exact he ▸ (hInv w (hCsub hw)).1
    let T:=U∩P ⁻¹' Cᶜ
    have hT:IsOpen T:=hPd.continuousOn.isOpen_inter_preimage hU hC.isClosed.isOpen_compl
    have hST:S⊆T:=fun z hz=>⟨hSU hz,fun he=>hSout z hz (hCD he)⟩
    obtain ⟨δ,hδ,hδT⟩:=hSc.exists_thickening_subset_open hT hST
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have hzT:z∈T:=hδT (Metric.mem_thickening_iff.2
      ⟨(z.im:ℂ)*I,⟨z.im,⟨hz.2.1.le,hz.2.2.le⟩,rfl⟩,by
        rw [dist_eq_norm,show z-(z.im:ℂ)*I=(z.re:ℂ) by apply Complex.ext <;> simp,
          norm_real,Real.norm_of_nonneg hz.1.1.le]
        exact hzδ⟩)
    by_contra! he
    exact hzT.2 ⟨g z,mem_closedBall_zero_iff.2 he,hψ.bijOn.injOn.leftInvOn_invFunOn (hPm (hVsub hz))⟩
  exact actual_disk_rectangle_side_germ hh hcd hgd hIn hNonzero hLow hs

end GeneralMultibrot.ActualAnalyticBoundaryGerm
