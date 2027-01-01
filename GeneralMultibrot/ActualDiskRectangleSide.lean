/-
Private general-degree Multibrot. Generic genuine analytic local
boundary marking for any disk-valued holomorphic rectangle map
whose norm approaches one uniformly at its left side. Used also
for the true outer equipotential endpoints of old star arms.
-/
module
public import GeneralMultibrot.ActualStarDiskIdealArcs

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.ActualStarDiskIdealLimits
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDiskRectangleSide
set_option maxHeartbeats 1800000

/-- Local boundary germ derived from actual holomorphy, disk image,
nonzero value and uniform modulus-one approach. -/
theorem actual_disk_rectangle_side_germ {g:ℂ→ℂ} {h a b:ℝ}
    (hh:0<h) (hab:a<b)
    (hg:DifferentiableOn ℂ g (cutSector h a b))
    (hIn:∀z∈cutSector h a b,‖g z‖<1) (hNonzero:∀z∈cutSector h a b,g z≠0)
    (hLow:∀ε>0,∃δ>0,∀z∈cutSector h a b,z.re<δ→Real.exp (-ε)<‖g z‖)
    {s:ℝ} (hs:s∈Ioo a b) :
    Nonempty (SideGerm g h a b s) := by
  let V:=cutSector h a b
  have hg0:0∉g '' V:=by rintro ⟨z,hz,h⟩;exact hNonzero _ hz h
  obtain ⟨l,hld,hl⟩:=TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((cutSector_convex h a b).isSimplyConnected (cutSector_nonempty hh hab)) (cutSector_open h a b) hg hg0
  let f:=fun z=>-l z
  have hfd:DifferentiableOn ℂ f V:=hld.neg
  have hRe(z:ℂ)(hz:z∈V):‖g z‖=Real.exp (-(f z).re):=by rw [←hl hz,Function.comp_apply,norm_exp];simp [f]
  have hPos(z:ℂ)(hz:z∈V):0<(f z).re:=by
    have he:=hIn z hz
    rw [hRe z hz,Real.exp_lt_one_iff] at he
    linarith
  have hLowf:∀ε>0,∃δ>0,∀z∈V,z.re<δ→(f z).re<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hN⟩:=hLow ε hε
    refine ⟨δ,hδ,fun z hz he=>?_⟩
    have h:=hN z hz he
    rw [hRe z hz] at h
    exact neg_lt_neg_iff.1 (Real.exp_lt_exp.1 h)
  let c:ℝ:=(a+s)/2
  let d:ℝ:=(s+b)/2
  have hac:a<c:=by dsimp [c];linarith [hs.1]
  have hcd:c<d:=by dsimp [c,d];linarith [hs.1,hs.2]
  have hdb:d<b:=by dsimp [d];linarith [hs.2]
  have hcs:c<s:=by dsimp [c];linarith [hs.1]
  have hsd:s<d:=by dsimp [d];linarith [hs.2]
  obtain ⟨r,hr,hrh,E,hEd,hES,hEZ,hEN⟩:=actual_local_rect_log_reflection hh hac hcd hdb hfd hPos hLowf
  let U:=Ioo (-r) r ×ℂ Ioo c d
  let F:=fun z:ℂ=>exp (-E z)
  have hU:IsOpen U:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hsU:((s:ℂ)*I)∈U:=mem_reProdIm.2 ⟨by simp [hr],by simpa using And.intro hcs hsd⟩
  have hEq:EqOn F g (U∩V):=by
    intro z hz
    have hzS:z∈cutSector r c d:=⟨⟨hz.2.1.1,(mem_reProdIm.1 hz.1).1.2⟩,(mem_reProdIm.1 hz.1).2⟩
    change exp (-E z)=g z
    rw [hES hzS]
    simpa [f,Function.comp_def] using hl hz.2
  have hFd:DifferentiableOn ℂ F U:=Complex.differentiable_exp.comp_differentiableOn hEd.neg
  have hUpos(z:ℂ)(hz:z∈U)(hp:0<z.re):z∈V:=by
    obtain ⟨hx,hy⟩:=mem_reProdIm.1 hz
    exact ⟨⟨hp,hx.2.trans hrh⟩,⟨hac.trans hy.1,hy.2.trans hdb⟩⟩
  refine ⟨{
    U := U
    openU := hU
    atSide := hsU
    F := F
    holo := hFd
    same := hEq
    inner := ?_
    outer := ?_
    circle := ?_
    positive := hUpos
    ordinate := ?_
    limit := ?_ }⟩
  · intro z hz hp
    rw [hEq ⟨hz,hUpos z hz hp⟩]
    exact hIn _ (hUpos z hz hp)
  · intro z hz hneg
    have he:(E z).re<0:=hEN z (mem_reProdIm.2 ⟨⟨(mem_reProdIm.1 hz).1.1,hneg⟩,(mem_reProdIm.1 hz).2⟩)
    rw [show ‖F z‖=Real.exp (-(E z).re) by simp [F,norm_exp],Real.one_lt_exp_iff]
    linarith
  · intro z hz hzero
    have he:z=(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hzero]
    have hEZ':(E z).re=0:=by rw [he];exact hEZ _ (mem_reProdIm.1 hz).2
    simp [F,norm_exp,hEZ']
  · intro z hz
    exact ⟨hac.trans (mem_reProdIm.1 hz).2.1,(mem_reProdIm.1 hz).2.2.trans hdb⟩
  · have hT:Tendsto F (𝓝[V] ((s:ℂ)*I)) (𝓝 (F ((s:ℂ)*I))):=
      (hFd.differentiableAt (hU.mem_nhds hsU)).continuousAt.continuousWithinAt
    exact hT.congr' (by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hsU),self_mem_nhdsWithin] with z hz hzV
      exact hEq ⟨hz,hzV⟩)

end GeneralMultibrot.ActualDiskRectangleSide
