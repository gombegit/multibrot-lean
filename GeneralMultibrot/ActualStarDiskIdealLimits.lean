/-
Private general-degree Multibrot. On each physical flower-side
sector of a real star disk, its true annular lower coordinate
extends to the genuine ideal unit circle of the common normalized
Riemann disk. Local reflection is derived, not assumed.
-/
module
public import GeneralMultibrot.ActualRectangleEndExtension
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Removability.Basic
public import GeneralMultibrot.TauCeti.Analysis.Complex.BranchLogRoot
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import GeneralMultibrot.CanonicalQuadCore
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRectangleEndExtension
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift
open scoped ComplexConjugate
noncomputable section
namespace GeneralMultibrot.ActualStarDiskIdealLimits
set_option maxHeartbeats 2100000

/-- Nonperiodic local positive-real logarithm reflection across a
compact inner segment of the actual left edge. -/
theorem actual_local_rect_log_reflection {f:ℂ→ℂ} {h a b c d:ℝ}
    (hh:0<h) (hac:a<c) (hcd:c<d) (hdb:d<b)
    (hf:DifferentiableOn ℂ f (cutSector h a b)) (hPos:∀z∈cutSector h a b,0<(f z).re)
    (hlow:∀ε>0,∃δ>0,∀z∈cutSector h a b,z.re<δ→(f z).re<ε) :
    ∃r>0,r<h∧∃E:ℂ→ℂ,
      DifferentiableOn ℂ E (Ioo (-r) r ×ℂ Ioo c d)∧
      EqOn E f (cutSector r c d)∧
      (∀s∈Ioo c d,(E ((s:ℂ)*I)).re=0)∧
      (∀z∈Ioo (-r) 0 ×ℂ Ioo c d,(E z).re<0) := by
  classical
  obtain ⟨r,hr,hrh,F,hFc,hFeq,hFzero,hFL⟩:=actual_positive_rectangle_side_extension hh hac hcd hdb hf hPos hlow
  let U:=Ioo (-r) r ×ℂ Ioo c d
  let P:Set ℂ:={z|0≤z.re}
  let T:=fun z:ℂ=>-conj (F (-conj z))
  let E:=P.piecewise F T
  have hU:IsOpen U:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hP:IsClosed P:=isClosed_le continuous_const continuous_re
  have hTc:Continuous T:=by unfold T;fun_prop
  have hAxis:{z|z.re=0}⊇frontier P:=by
    intro z hz
    have hge:0≤z.re:=hP.frontier_subset hz
    have hle:z.re≤0:=by
      by_contra! he
      have hOpen:IsOpen {w:ℂ|0<w.re}:=isOpen_lt continuous_const continuous_re
      have hi:z∈interior P:=(interior_maximal (fun w hw=>by change 0≤w.re;exact (show (0:ℝ)<w.re from hw).le) hOpen) he
      exact hz.2 hi
    exact le_antisymm hle hge
  have hEc:ContinuousOn E U:=by
    apply ContinuousOn.piecewise _ hFc.continuousOn hTc.continuousOn
    intro z hz
    have hz0:z.re=0:=hAxis hz.2
    have hZ:z=(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hz0]
    have hF0:(F z).re=0:=by rw [hZ];exact hFzero _ (mem_reProdIm.1 hz.1).2
    have he:-conj z=z:=by apply Complex.ext <;> simp [hz0]
    change F z=-conj (F (-conj z))
    rw [he]
    apply Complex.ext <;> simp [hF0]
  have hES:EqOn E f (cutSector r c d):=by
    intro z hz
    rw [show E z=F z from Set.piecewise_eq_of_mem _ _ _ hz.1.1.le]
    exact hFeq hz
  have hEN:∀z∈Ioo (-r) 0 ×ℂ Ioo c d,E z=-conj (f (-conj z)):=by
    intro z hz
    obtain ⟨hx,hy⟩:=mem_reProdIm.1 hz
    have hw:-conj z∈cutSector r c d:=by
      exact ⟨by simp [verticalStrip];constructor <;> linarith [hx.1,hx.2],by simpa using hy⟩
    rw [show E z=T z from Set.piecewise_eq_of_notMem _ _ _ hx.2.not_ge]
    simp [T,hFeq hw]
  have hSub:cutSector r c d⊆cutSector h a b:=fun z hz=>⟨⟨hz.1.1,hz.1.2.trans hrh⟩,⟨hac.trans hz.2.1,hz.2.2.trans hdb⟩⟩
  have hEd:DifferentiableOn ℂ E U:=by
    apply TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_re_eq (c:=0) hU hEc
    intro z hz
    obtain ⟨hx,hy⟩:=mem_reProdIm.1 hz.1
    have hzr:z.re≠0:=hz.2
    rcases lt_or_gt_of_ne hzr with hneg|hpos
    · have hw:-conj z∈cutSector r c d:=⟨by simp [verticalStrip];constructor <;> linarith [hx.1,hneg],by simpa using hy⟩
      have hd₁:=hf.differentiableAt ((cutSector_open _ _ _).mem_nhds (hSub hw))
      have hd₂:DifferentiableAt ℂ (fun w:ℂ=>f (-w)) (conj z):=hd₁.comp _ differentiableAt_id.neg
      have hd₃:DifferentiableAt ℂ (fun w:ℂ=>-conj (f (-conj w))) z:=by simpa [Function.comp_def] using hd₂.conj_conj.neg
      have he:E=ᶠ[𝓝 z](fun w:ℂ=>-conj (f (-conj w))):=by
        filter_upwards [(isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (mem_reProdIm.2 ⟨⟨hx.1,hneg⟩,hy⟩)] with w hw
        exact hEN w hw
      exact (hd₃.congr_of_eventuallyEq he).differentiableWithinAt
    · have hzR:z∈cutSector r c d:=⟨⟨hpos,hx.2⟩,hy⟩
      have he:E=ᶠ[𝓝 z]f:=by
        filter_upwards [(cutSector_open _ _ _).mem_nhds hzR] with w hw using hES hw
      exact ((hf.differentiableAt ((cutSector_open _ _ _).mem_nhds (hSub hzR))).congr_of_eventuallyEq he).differentiableWithinAt
  refine ⟨r,hr,hrh,E,hEd,hES,?_,?_⟩
  · intro s hs
    rw [show E ((s:ℂ)*I)=F ((s:ℂ)*I) from Set.piecewise_eq_of_mem _ _ _ (by simp [P])]
    exact hFzero s hs
  · intro z hz
    rw [hEN z hz,neg_re,conj_re]
    have hx: -conj z∈cutSector r c d:=by
      obtain ⟨hx,hy⟩:=mem_reProdIm.1 hz
      exact ⟨by simp [verticalStrip];constructor <;> linarith [hx.1,hx.2],by simpa using hy⟩
    exact neg_lt_zero.2 (hPos _ (hSub hx))

/-- Every actual annular lower side admits genuine local reflection
in the common normalized disk coordinate. The norm of the coordinate
tends uniformly to one because the compact inner flower lies outside
the physical disk and inverse images of compact subdisks stay inside. -/
theorem actual_sector_local_ideal_reflection {D Ω K:Set ℂ} {R ψ:ℂ→ℂ} {h a b:ℝ}
    (hD:IsOpen D) {x:ℂ} (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (A:AnnularStripCover h (Ω\K) R) (hab:a<b)
    (hK:IsCompact K) (hKD:Disjoint K D)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    (hS:R '' cutSector h a b⊆D) (hxNot:x∉R '' cutSector h a b)
    {s:ℝ} (hs:s∈Ioo a b) :
    ∃ U:Set ℂ,IsOpen U∧((s:ℂ)*I)∈U∧∃ F:ℂ→ℂ,
      DifferentiableOn ℂ F U∧EqOn F (ψ∘R) (U∩cutSector h a b)∧
      ‖F ((s:ℂ)*I)‖=1∧
      (∀z∈U,z.re≤0→1≤‖F z‖)∧
      (∀z∈U,z.re<0→1<‖F z‖)∧
      (∀z∈U,z.re=0→‖F z‖=1)∧
      (∀z∈U,0<z.re→z∈cutSector h a b)∧
      Tendsto (ψ∘R) (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 (F ((s:ℂ)*I))) := by
  let V:=cutSector h a b
  let g:=ψ∘R
  have hgm:∀z∈V,g z∈ball (0:ℂ) 1:=fun z hz=>hψ.mapsTo (hS ⟨z,hz,rfl⟩)
  have hgd:DifferentiableOn ℂ g V:=hψ.differentiableOn.comp (A.holo.mono fun _ hz=>hz.1) (fun z hz=>hS ⟨z,hz,rfl⟩)
  have hg0:0∉g '' V:=by
    rintro ⟨z,hz,he⟩
    have hxEq:R z=x:=hψ.bijOn.injOn (hS ⟨z,hz,rfl⟩) hψ.base_mem (he.trans hψ.map_base.symm)
    exact hxNot ⟨z,hz,hxEq⟩
  obtain ⟨l,hld,hl⟩:=TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((cutSector_convex h a b).isSimplyConnected (cutSector_nonempty A.pos hab)) (cutSector_open h a b) hgd hg0
  let f:=fun z=>-l z
  have hfd:DifferentiableOn ℂ f V:=hld.neg
  have hRe(z:ℂ)(hz:z∈V):‖g z‖=Real.exp (-(f z).re):=by
    rw [←hl hz,Function.comp_apply,norm_exp]
    simp [f]
  have hPos(z:ℂ)(hz:z∈V):0<(f z).re:=by
    have he:=mem_ball_zero_iff.1 (hgm z hz)
    rw [hRe z hz,Real.exp_lt_one_iff] at he
    linarith
  obtain ⟨hInv,hId⟩:=CanonicalQuadCore.inv_holo hD hψ.differentiableOn hψ.bijOn.injOn
  let inv:=invFunOn ψ D
  have hImage:ψ '' D=ball (0:ℂ) 1:=hψ.bijOn.image_eq
  have hLowf:∀ε>0,∃δ>0,∀z∈V,z.re<δ→(f z).re<ε:=by
    intro ε hε
    let v:=Real.exp (-ε)
    have hv:v<1:=Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)
    let C:=inv '' closedBall (0:ℂ) v
    have hCV:closedBall (0:ℂ) v⊆ψ '' D:=by rw [hImage];exact closedBall_subset_ball hv
    have hC:IsCompact C:=(isCompact_closedBall _ _).image_of_continuousOn (hId.continuousOn.mono hCV)
    have hCD:C⊆D:=by
      rintro z ⟨w,hw,he⟩
      exact he ▸ (hInv w (hCV hw)).1
    have hKno:K⊆Cᶜ:=fun z hz he=>disjoint_left.1 hKD hz (hCD he)
    obtain ⟨δ,hδ,hN⟩:=hLow Cᶜ (hC.isClosed.isOpen_compl.mem_nhdsSet.mpr hKno)
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have hzC:R z∉C:=hN z hz.1 hzδ
    have hgN:v<‖g z‖:=by
      by_contra! hno
      apply hzC
      exact ⟨g z,mem_closedBall_zero_iff.2 hno,hψ.bijOn.injOn.leftInvOn_invFunOn (hS ⟨z,hz,rfl⟩)⟩
    rw [hRe z hz] at hgN
    exact neg_lt_neg_iff.1 (Real.exp_lt_exp.1 hgN)
  let c:ℝ:=(a+s)/2
  let d:ℝ:=(s+b)/2
  have hac:a<c:=by dsimp [c];linarith [hs.1]
  have hcd:c<d:=by dsimp [c,d];linarith [hs.1,hs.2]
  have hdb:d<b:=by dsimp [d];linarith [hs.2]
  have hcs:c<s:=by dsimp [c];linarith [hs.1]
  have hsd:s<d:=by dsimp [d];linarith [hs.2]
  obtain ⟨r,hr,hrh,E,hEd,hES,hEZ,hEN⟩:=actual_local_rect_log_reflection A.pos hac hcd hdb hfd hPos hLowf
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
  have hNorm:‖F ((s:ℂ)*I)‖=1:=by rw [show ‖F ((s:ℂ)*I)‖=Real.exp (-(E ((s:ℂ)*I)).re) by simp [F,norm_exp],hEZ s ⟨hcs,hsd⟩];simp
  refine ⟨U,hU,hsU,F,hFd,hEq,hNorm,?_,?_,?_,?_,?_⟩
  · intro z hz hle
    have he:(E z).re≤0:=by
      rcases hle.eq_or_lt with he|he
      · have hZ:z=(z.im:ℂ)*I:=by apply Complex.ext <;> simp [he]
        rw [hZ,hEZ z.im (mem_reProdIm.1 hz).2]
      · exact (hEN z (mem_reProdIm.2 ⟨⟨(mem_reProdIm.1 hz).1.1,he⟩,(mem_reProdIm.1 hz).2⟩)).le
    rw [show ‖F z‖=Real.exp (-(E z).re) by simp [F,norm_exp],Real.one_le_exp_iff]
    linarith
  · intro z hz hneg
    have hEN':(E z).re<0:=hEN z (mem_reProdIm.2 ⟨⟨(mem_reProdIm.1 hz).1.1,hneg⟩,(mem_reProdIm.1 hz).2⟩)
    rw [show ‖F z‖=Real.exp (-(E z).re) by simp [F,norm_exp],Real.one_lt_exp_iff]
    linarith
  · intro z hz hzero
    have he:z=(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hzero]
    have hEZ':(E z).re=0:=by rw [he];exact hEZ _ (mem_reProdIm.1 hz).2
    simp [F,norm_exp,hEZ']
  · intro z hz hpos
    obtain ⟨hx,hy⟩:=mem_reProdIm.1 hz
    exact ⟨⟨hpos,hx.2.trans hrh⟩,⟨hac.trans hy.1,hy.2.trans hdb⟩⟩
  · have hT:Tendsto F (𝓝[V] ((s:ℂ)*I)) (𝓝 (F ((s:ℂ)*I))):=
      (hFd.differentiableAt (hU.mem_nhds hsU)).continuousAt.continuousWithinAt
    exact hT.congr' (by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hsU),self_mem_nhdsWithin] with z hz hzV
      exact hEq ⟨hz,hzV⟩)

end GeneralMultibrot.ActualStarDiskIdealLimits
