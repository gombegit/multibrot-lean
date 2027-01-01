/- Curvature -1 disk radius contraction integrated along a genuine
radial geodesic. Last-zero argument handles the possible
nondifferentiability of the Euclidean norm at zero. -/
module
public import GeneralMultibrot.ActualCoreInverseSameComponent
public import GeneralMultibrot.UnboundedDiskMetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 1500000

def radialLog (r:ℝ):ℝ:=Real.log (1+r)-Real.log (1-r)

theorem radialLog_nonneg {r:ℝ}(hr:0≤r)(hr1:r<1):0≤radialLog r:=by
  unfold radialLog
  have h1:=Real.log_nonneg (show 1≤1+r by linarith)
  have h2:=Real.log_nonpos (show 0≤1-r by linarith) (show 1-r≤1 by linarith)
  linarith

theorem hasDerivAt_radialLog {r:ℝ}(hr:0≤r)(hr1:r<1):
    HasDerivAt radialLog (2/(1-r^2)) r:=by
  have h₁:=((hasDerivAt_const r (1:ℝ)).add (hasDerivAt_id r)).log (show 1+r≠0 by linarith)
  have h₂:=((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).log (show 1-r≠0 by linarith)
  convert h₁.sub h₂ using 1
  · rfl
  · change 2/(1-r^2)=(0+1)/(1+r)-(0-1)/(1-r)
    have hD:1-r^2≠0:=by nlinarith
    field_simp [hD,show 1+r≠0 by linarith,show 1-r≠0 by linarith] <;> ring

theorem norm_deriv_of_norm_curve_le {g:ℝ→ℂ}{x:ℝ}(hg:DifferentiableAt ℝ g x)(hne:g x≠0):
    |deriv (fun t=>‖g t‖) x|≤‖deriv g x‖:=by
  have hn:DifferentiableAt ℝ (fun z:ℂ=>‖z‖) (g x):=differentiableAt_id.norm ℝ hne
  have H: fderiv ℝ (fun t=>‖g t‖) x=(fderiv ℝ (fun z:ℂ=>‖z‖) (g x)).comp (fderiv ℝ g x):=
    (hn.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [←Real.norm_eq_abs,norm_deriv_eq_norm_fderiv,H,norm_deriv_eq_norm_fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [norm_fderiv_norm hn,one_mul])

theorem actual_radial_log_contraction {g:ℝ→ℂ}{r k:ℝ}(hr:0≤r)(hr1:r<1)(hk:0≤k)
    (hGc:ContinuousOn g (Icc 0 r))(hG0:g 0=0)
    (hGnorm:∀x∈Icc 0 r,‖g x‖<1)
    (hGd:∀x∈Ioo 0 r,DifferentiableAt ℝ g x)
    (hCon:∀x∈Ioo 0 r,‖deriv g x‖*(1-x^2)≤k*(1-‖g x‖^2)):
    radialLog ‖g r‖≤k*radialLog r:=by
  by_cases hgr:g r=0
  · rw [hgr,norm_zero,show radialLog 0=0 by simp [radialLog]]
    exact mul_nonneg hk (radialLog_nonneg hr hr1)
  let Z:Set (Icc (0:ℝ) r):={x|g x=0}
  haveI:CompactSpace (Icc (0:ℝ) r):=isCompact_iff_compactSpace.mp isCompact_Icc
  have hGsub:Continuous (fun x:Icc (0:ℝ) r=>g x):=
    continuousOn_iff_continuous_domRestrict.mp hGc
  have hZ:IsClosed Z:=isClosed_eq hGsub continuous_const
  let E:Set ℝ:=Subtype.val '' Z
  have hEc:IsCompact E:=hZ.isCompact.image continuous_subtype_val
  have hE0:(0:ℝ)∈E:=⟨⟨0,⟨le_rfl,hr⟩⟩,hG0,rfl⟩
  let s:=sSup E
  have hsE:s∈E:=hEc.sSup_mem ⟨0,hE0⟩
  obtain ⟨s',hs',he⟩:=hsE
  have hsI:s∈Icc (0:ℝ) r:=he ▸ s'.property
  have hsG:g s=0:=he ▸ hs'
  have hsr:s<r:=lt_of_le_of_ne hsI.2 (fun h=>hgr (h ▸ hsG))
  have hSub:Icc s r⊆Icc (0:ℝ) r:=Icc_subset_Icc_left hsI.1
  have hNZ:∀x∈Ioo s r,g x≠0:=by
    intro x hx H
    have hX:x∈E:=⟨⟨x,hSub ⟨hx.1.le,hx.2.le⟩⟩,H,rfl⟩
    exact (not_le.2 hx.1) (le_csSup hEc.bddAbove hX)
  let u:ℝ→ℝ:=fun t=>radialLog ‖g t‖-k*radialLog t
  have hRc:ContinuousOn radialLog (Ico (0:ℝ) 1):=by
    unfold radialLog
    exact ((continuous_const.add continuous_id).continuousOn.log (fun x hx=>by change 1+x≠0;linarith [hx.1])).sub
      ((continuous_const.sub continuous_id).continuousOn.log (fun x hx=>by change 1-x≠0;linarith [hx.2]))
  have hgN:MapsTo (fun t=>‖g t‖) (Icc s r) (Ico 0 1):=
    fun x hx=>⟨norm_nonneg _,hGnorm x (hSub hx)⟩
  have hxN:MapsTo (fun t:ℝ=>t) (Icc s r) (Ico 0 1):=
    fun x hx=>⟨hsI.1.trans hx.1,hx.2.trans_lt hr1⟩
  have hu:ContinuousOn u (Icc s r):=(hRc.comp ((hGc.mono hSub).norm) hgN).sub
    (continuousOn_const.mul (hRc.comp continuousOn_id hxN))
  have hD(x:ℝ)(hx:x∈Ioo s r):
      HasDerivAt u ((2/(1-‖g x‖^2))*deriv (fun t=>‖g t‖) x-k*(2/(1-x^2))) x:=by
    have hx0:0<x:=hsI.1.trans_lt hx.1
    have hx1:x<1:=hx.2.trans hr1
    have hgd:=hGd x ⟨hx0,hx.2⟩
    have hgn:=hGnorm x (hSub ⟨hx.1.le,hx.2.le⟩)
    have hdg:=hgd.norm ℝ (hNZ x hx)
    exact ((hasDerivAt_radialLog (norm_nonneg _) hgn).comp x hdg.hasDerivAt).sub
      ((hasDerivAt_radialLog hx0.le hx1).const_mul k)
  have hNonpos(x:ℝ)(hx:x∈Ioo s r):deriv u x≤0:=by
    have hx0:0<x:=hsI.1.trans_lt hx.1
    have hx1:x<1:=hx.2.trans hr1
    have hgn:=hGnorm x (hSub ⟨hx.1.le,hx.2.le⟩)
    have hGD:=hGd x ⟨hx0,hx.2⟩
    have hA:=norm_deriv_of_norm_curve_le hGD (hNZ x hx)
    have hB:=le_trans (le_abs_self _) hA
    have hD₁:0<1-x^2:=by nlinarith
    have hD₂:0<1-‖g x‖^2:=by nlinarith [norm_nonneg (g x)]
    have H:‖deriv g x‖/(1-‖g x‖^2)≤k/(1-x^2):=
      (div_le_div_iff₀ hD₂ hD₁).2 (hCon x ⟨hx0,hx.2⟩)
    rw [(hD x hx).deriv]
    have H':deriv (fun t=>‖g t‖) x/(1-‖g x‖^2)≤k/(1-x^2):=
      (div_le_div_of_nonneg_right hB hD₂.le).trans H
    linarith [show (2/(1-‖g x‖^2))*deriv (fun t=>‖g t‖) x=2*(deriv (fun t=>‖g t‖) x/(1-‖g x‖^2)) by ring,
      show k*(2/(1-x^2))=2*(k/(1-x^2)) by ring]
  have hMono:AntitoneOn u (Icc s r):=antitoneOn_of_deriv_nonpos (convex_Icc _ _) hu
    (by rw [interior_Icc];intro x hx;exact (hD x hx).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc];exact hNonpos)
  have hh:=hMono ⟨le_rfl,hsI.2⟩ ⟨hsI.2,le_rfl⟩ hsI.2
  have hsN:=radialLog_nonneg hsI.1 (hsI.2.trans_lt hr1)
  dsimp[u] at hh
  rw [hsG,norm_zero,show radialLog 0=0 by simp [radialLog]] at hh
  have hS:=mul_nonneg hk hsN
  linarith

end GeneralMultibrot.ActualCircleEnergySeparation
