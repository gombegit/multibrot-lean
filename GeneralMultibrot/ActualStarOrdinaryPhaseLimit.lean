/-
Private general-degree Multibrot. Genuine lower annular sector
phase limit in the full exterior of its actual compact flower.
A periodic or locally connected physical boundary is not assumed.
Also transfer any full within-sector composed limit through the
reflected ordinary germ of the common true star disk.
-/
module
public import GeneralMultibrot.ActualDiskInclusionAlternation
public import GeneralMultibrot.CanonicalActualLocalOrdinaryInverse
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.ActualStarDiskIdealLimits GeneralMultibrot.ActualStarDiskIdealArcs
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualStarOrdinaryPhaseLimit
set_option maxHeartbeats 2000000

/-- The actual physical annular sector has a full limit of its
ordinary exterior phase at each interior real lower coordinate. -/
theorem actual_sector_exterior_phase_limit {K Ω:Set ℂ}{φ θ R:ℂ→ℂ}{h a b:ℝ}
    (E:ExteriorPair K φ θ) (A:AnnularStripCover h (Ω\K) R) (hab:a<b)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    {s:ℝ}(hs:s∈Ioo a b) :
    ∃u:ℂ,‖u‖=1∧Tendsto (θ∘R) (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 u) := by
  let V:=cutSector h a b
  let g:=θ∘R
  have hRK:MapsTo R V Kᶜ:=fun z hz=>(A.maps hz.1).2
  have hGnorm:∀z∈V,1<‖g z‖:=fun z hz=>E.theta_maps (hRK hz)
  have hGd:DifferentiableOn ℂ g V:=E.theta_diff.comp (A.holo.mono fun _ hz=>hz.1) hRK
  have hG0:0∉g '' V:=by
    rintro ⟨z,hz,he⟩
    have h:=hGnorm z hz
    rw [he,norm_zero] at h
    norm_num at h
  obtain ⟨l,hld,hl⟩:=TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((cutSector_convex h a b).isSimplyConnected (cutSector_nonempty A.pos hab)) (cutSector_open h a b) hGd hG0
  have hNorm(z:ℂ)(hz:z∈V):‖g z‖=Real.exp (l z).re:=by rw [←hl hz,Function.comp_apply,norm_exp]
  have hPos:∀z∈V,0<(l z).re:=fun z hz=>Real.one_lt_exp_iff.1 (hNorm z hz ▸ hGnorm z hz)
  have hLowL:∀ε>0,∃δ>0,∀z∈V,z.re<δ→(l z).re<ε:=by
    intro ε hε
    let O: Set ℂ:={z|z∉K→‖θ z‖<Real.exp ε}
    have hO:O∈𝓝ˢ K:=mem_nhdsSet_iff_forall.2 fun x hx=>E.near hx (Real.one_lt_exp_iff.2 hε)
    obtain ⟨δ,hδ,hδN⟩:=hLow O hO
    refine ⟨δ,hδ,fun z hz he=>?_⟩
    have hN:‖g z‖<Real.exp ε:=(hδN z hz.1 he) (hRK hz)
    rwa [hNorm z hz,Real.exp_lt_exp] at hN
  let c:ℝ:=(a+s)/2
  let d:ℝ:=(s+b)/2
  have hac:a<c:=by dsimp [c];linarith [hs.1]
  have hcd:c<d:=by dsimp [c,d];linarith [hs.1,hs.2]
  have hdb:d<b:=by dsimp [d];linarith [hs.2]
  have hcs:c<s:=by dsimp [c];linarith [hs.1]
  have hsd:s<d:=by dsimp [d];linarith [hs.2]
  obtain ⟨r,hr,hrh,L,hLd,hLE,hLz,hLn⟩:=actual_local_rect_log_reflection A.pos hac hcd hdb hld hPos hLowL
  let U:=Ioo (-r) r ×ℂ Ioo c d
  let q:=((s:ℂ)*I)
  have hU:IsOpen U:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hq:q∈U:=mem_reProdIm.2 ⟨by simp [q,hr],by simpa [q] using And.intro hcs hsd⟩
  let F:=fun z:ℂ=>exp (L z)
  have hFd:DifferentiableOn ℂ F U:=Complex.differentiable_exp.comp_differentiableOn hLd
  have hEq:EqOn F g (U∩V):=by
    intro z hz
    have hzS:z∈cutSector r c d:=⟨⟨hz.2.1.1,(mem_reProdIm.1 hz.1).1.2⟩,(mem_reProdIm.1 hz.1).2⟩
    change exp (L z)=g z
    rw [hLE hzS]
    exact hl hz.2
  refine ⟨F q,?_,?_⟩
  · simp [F,q,norm_exp,hLz s ⟨hcs,hsd⟩]
  · exact ((hFd.differentiableAt (hU.mem_nhds hq)).continuousAt.continuousWithinAt (s:=V)).congr' (by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hq),self_mem_nhdsWithin] with z hz hzV
      exact hEq ⟨hz,hzV⟩)

/-- Reflection openness of the actual side germ transfers a full
within-sector composed limit to the entire within-disk filter at
the actual ideal point. No global boundary extension or assumed
inverse at the boundary is used. -/
theorem sideGerm_pull_limit_to_disk {f G:ℂ→ℂ}{h a b s:ℝ}
    (R:SideGerm f h a b s){u:ℂ}
    (hLim:Tendsto (G∘f) (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 u)) :
    Tendsto G (𝓝[ball (0:ℂ) 1] (R.F ((s:ℂ)*I))) (𝓝 u) := by
  let q:=((s:ℂ)*I)
  intro O hO
  have hV:(G∘f) ⁻¹' O∈𝓝[cutSector h a b] q:=hLim hO
  obtain ⟨W,hW,hWV⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.1 hW
  let U:=ball q ε∩R.U
  have hU:IsOpen U:=isOpen_ball.inter R.openU
  have hqU:q∈U:=⟨mem_ball_self hε,R.atSide⟩
  have hImg:R.F '' U∈𝓝 (R.F q):=R.image_nhds hU hqU inter_subset_right
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_,hImg,?_⟩
  rintro z ⟨⟨w,hw,he⟩,hz⟩
  have hpos:0<w.re:=by
    by_contra! h
    have hB:=mem_ball_zero_iff.1 hz
    rcases h.eq_or_lt with hh|hh
    · exact (not_le_of_gt hB) (he ▸ (R.circle w hw.2 hh).ge)
    · exact (not_le_of_gt hB) (he ▸ (R.outer w hw.2 hh).le)
  have hwV:w∈cutSector h a b:=R.positive w hw.2 hpos
  have hzw:f w=z:=(R.same ⟨hw.2,hwV⟩).symm.trans he
  have hGoal:G (f w)∈O:=hWV ⟨hB hw.1,hwV⟩
  exact hzw ▸ hGoal

end GeneralMultibrot.ActualStarOrdinaryPhaseLimit
