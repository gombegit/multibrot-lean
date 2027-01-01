/- Genuine local unit-circle extension of a holomorphic outer
collar map, from only the true exterior sign and uniform low
norm approach. The inverse complex exponential is used only in
a genuine small one-turn chart. No boundary extension of the
original QC map is assumed. -/
module
public import GeneralMultibrot.ActualStarDiskIdealLimits
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ActualStarDiskIdealLimits GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnboundedPLYLin
noncomputable section
namespace GeneralMultibrot.ActualALRoundCollarReflection
set_option maxHeartbeats 1800000

theorem actual_holomorphic_round_collar_lower_limit {h:ℝ}(hh:0<h){g:ℂ→ℂ}
    (gd:DifferentiableOn ℂ g (roundAnnulus h))
    (gOut:∀w∈roundAnnulus h,1<‖g w‖)
    (gLow:∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→‖g (annularExp z)‖<Real.exp ε)
    {q:ℂ}(hq:‖q‖=1):
    ∃v:ℂ,‖v‖=1∧Tendsto g (𝓝[roundAnnulus h] q) (𝓝 v):=by
  obtain ⟨s,hs⟩:=exists_real_angle hq
  let w:ℂ:=(s:ℂ)*I
  have hExpw:annularExp w=q:=by
    rw[←hs];unfold annularExp w phaseAngle;congr 1;push_cast;ring
  have hExp:Differentiable ℂ annularExp:=by unfold annularExp;fun_prop
  have hFlo:∀z∈verticalStrip h,‖g (annularExp z)‖>1:=fun z hz=>gOut _ (annularExp_maps hz)
  obtain ⟨L,hLd,hLe⟩:=exists_log (strip_open h) (strip_convex h) ⟨(h/2:ℝ),by simp[verticalStrip,half_pos hh,half_lt_self hh]⟩
    (gd.comp hExp.differentiableOn (fun _ hz=>annularExp_maps hz))
    (fun z hz=>norm_ne_zero_iff.mp ((zero_lt_one.trans (hFlo z hz)).ne'))
  have hPos(z:ℂ)(hz:z∈verticalStrip h):0<(L z).re:=by
    apply Real.one_lt_exp_iff.1
    rw[←Complex.norm_exp,hLe _ hz]
    exact hFlo z hz
  have hLow:∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(L z).re<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hD⟩:=gLow ε hε
    refine ⟨δ,hδ,fun z hz hzδ=>Real.exp_lt_exp.mp ?_⟩
    rw[←Complex.norm_exp,hLe _ hz]
    exact hD z hz hzδ
  obtain ⟨r,hr,hrh,F,hFd,hEq,hF0,hFn⟩:=actual_local_rect_log_reflection hh
    (show s-1<s-1/3 by linarith) (show s-1/3<s+1/3 by linarith) (show s+1/3<s+1 by linarith)
    (hLd.mono (fun z hz=>hz.1)) (fun z hz=>hPos z hz.1)
    (fun ε hε=>by obtain ⟨δ,hδ,hD⟩:=hLow ε hε;exact ⟨δ,hδ,fun z hz=>hD z hz.1⟩)
  let B:=Ioo (-r) r ×ℂ Ioo (s-1/3) (s+1/3)
  have hBo:IsOpen B:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hwB:w∈B:=by rw[mem_reProdIm];simp[w,hr]
  have hEi:InjOn annularExp B:=by
    intro z hz z' hz' he
    obtain ⟨n,hn⟩:=annularExp_eq_imp_deck he
    have hN:z'.im=z.im+(n:ℝ):=by rw[hn];simp
    obtain ⟨hzi,hzi'⟩:z.im∈Ioo (s-1/3) (s+1/3):=hz.2
    obtain ⟨hzj,hzj'⟩:z'.im∈Ioo (s-1/3) (s+1/3):=hz'.2
    have ha:(-1:ℝ)<(n:ℝ):=by linarith
    have hb:(n:ℝ)<1:=by linarith
    have ha':-1<n:=by exact_mod_cast ha
    have hb':n<1:=by exact_mod_cast hb
    have hn0:n=0:=by omega
    simpa[hn0] using hn.symm
  let C:=DifferentiableOn.toOpenPartialHomeomorph hExp.differentiableOn hBo hEi
  have heC(z:ℂ):C z=annularExp z:=DifferentiableOn.toOpenPartialHomeomorph_apply hExp.differentiableOn hBo hEi z
  have hwC:w∈C.source:=by simpa[C] using hwB
  have hqC:q∈C.target:=by rw[←hExpw,←heC];exact C.map_source hwC
  have hInv:C.symm q=w:=by rw[←hExpw,←heC];exact C.left_inv hwC
  have hInvT:Tendsto C.symm (𝓝[roundAnnulus h] q) (𝓝 w):=by
    rw[←hInv];exact (C.continuousOn_symm.continuousAt (C.open_target.mem_nhds hqC)).tendsto.mono_left nhdsWithin_le_nhds
  let v:=Complex.exp (F w)
  have hv:‖v‖=1:=by
    rw[show v=exp (F w) from rfl,norm_exp,show (F w).re=0 from hF0 s ⟨by linarith,by linarith⟩,Real.exp_zero]
  refine ⟨v,hv,?_⟩
  have hLimit:Tendsto (fun z=>exp (F (C.symm z))) (𝓝[roundAnnulus h] q) (𝓝 v):=
    (continuous_exp.tendsto (F w)).comp ((hFd.continuousOn.continuousAt (hBo.mem_nhds hwB)).tendsto.comp hInvT)
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (C.open_target.mem_nhds hqC)] with z hz hzC
  let t:=C.symm z
  have htB:t∈B:=by simpa[C,t] using C.map_target hzC
  have htExp:annularExp t=z:=by rw[←heC];exact C.right_inv hzC
  have htRe:0<t.re:=by
    have hh':1<‖annularExp t‖:=htExp.symm ▸ hz.1
    rw[annularExp,norm_exp,show ((2*(Real.pi:ℂ))*t).re=2*Real.pi*t.re by simp,Real.one_lt_exp_iff] at hh'
    by_contra! hn
    linarith[mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤2*Real.pi) hn]
  have ht: t∈cutSector r (s-1/3) (s+1/3):=⟨⟨htRe,htB.1.2⟩,htB.2⟩
  change exp (F t)=g z
  rw[hEq ht,hLe _ ⟨htRe,ht.1.2.trans hrh⟩]
  change g (annularExp t)=g z
  rw[htExp]

end GeneralMultibrot.ActualALRoundCollarReflection
