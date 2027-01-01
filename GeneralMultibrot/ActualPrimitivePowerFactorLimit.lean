/- Reconstructed analytic limiting d-th-power factor on the actual
power image of the original convergence domain. No rotation invariance
of the original chosen analytic chart is presumed. -/
module
public import GeneralMultibrot.FatouComponentCover
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Hurwitz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualPrimitivePowerFactorLimit
set_option maxHeartbeats 3000000

theorem actual_limit_power_factor {d:ℕ}(hd:2≤d){N:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)
    {G V:ℕ→ℂ→ℂ}{g:ℂ→ℂ}
    (hV:∀j,Differentiable ℂ (V j))
    (hEq:∀j,∀z∈N,V j (z^d)=G j z)
    (hVi:∀j,∀x∈N,∀y∈N,V j (x^d)=V j (y^d)→x^d=y^d)
    (hConv:TendstoLocallyUniformlyOn G g atTop N)
    (hNon:∃x∈N,∃y∈N,g x≠g y):
    let W:=(fun z:ℂ=>z^d) '' N
    IsOpen W∧IsPreconnected W∧
    ∃v, DifferentiableOn ℂ v W∧InjOn v W∧
      TendstoLocallyUniformlyOn V v atTop W∧∀z∈N,v (z^d)=g z:=by
  let P:ℂ→ℂ:=fun z=>z^d
  let W:=P '' N
  have hPo:IsOpenMap P:=by
    have hp:criticalIter d 0=P:=funext fun z=>by simp[P,criticalIter]
    rw[←hp];exact criticalIter_isOpenMap hd 0
  have hPc:Continuous P:=by unfold P;fun_prop
  have hW:IsOpen W:=hPo _ hN
  have hWc:IsPreconnected W:=hNc.image _ hPc.continuousOn
  have hCons:∀x∈N,∀y∈N,P x=P y→g x=g y:=by
    intro x hx y hy he
    apply tendsto_nhds_unique (hConv.tendsto_at hx)
    apply (hConv.tendsto_at hy).congr
    intro j
    rw[←hEq j x hx,←hEq j y hy]
    exact congrArg (V j) he.symm
  let v:ℂ→ℂ:=fun w=>g (invFunOn P N w)
  have hvg:∀z∈N,v (P z)=g z:=by
    intro z hz
    have hm:P z∈P '' N:=mem_image_of_mem _ hz
    have hi:=invFunOn_mem hm
    have he:=invFunOn_eq hm
    exact hCons _ hi z hz he
  have hVl:TendstoLocallyUniformlyOn V v atTop W:=by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    intro ε hε w hw
    obtain ⟨x,hx,rfl⟩:=hw
    obtain ⟨O,hO,hC⟩:=(Metric.tendstoLocallyUniformlyOn_iff.1 hConv ε hε x hx)
    have hOnh:O∈𝓝 x:=by simpa[hN.nhdsWithin_eq hx] using hO
    obtain ⟨U,hU,hUo,hxU⟩:=_root_.mem_nhds_iff.1 (inter_mem hOnh (hN.mem_nhds hx))
    let A:=P '' U
    have hAo:IsOpen A:=hPo _ hUo
    have hwA:P x∈A:=mem_image_of_mem _ hxU
    refine ⟨A,nhdsWithin_le_nhds (hAo.mem_nhds hwA),hC.mono (fun j hj y hy=>?_ )⟩
    obtain ⟨z,hz,rfl⟩:=hy
    rw[hvg _ (hU hz).2,hEq _ _ (hU hz).2]
    exact hj z (hU hz).1
  have hVi':∀j,InjOn (V j) W:=by
    intro j x hx y hy he
    obtain ⟨a,ha,rfl⟩:=hx
    obtain ⟨b,hb,rfl⟩:=hy
    exact hVi j a ha b hb he
  obtain hvi|⟨y,hy⟩:=TauCeti.hurwitz_injOn hW hWc (Eventually.of_forall fun j=>(hV j).differentiableOn)
    hVl (Eventually.of_forall hVi').frequently
  · exact ⟨hW,hWc,v,hVl.differentiableOn (Eventually.of_forall fun j=>(hV j).differentiableOn) hW,hvi,hVl,hvg⟩
  · exfalso
    obtain ⟨a,ha,b,hb,hn⟩:=hNon
    rw[←hvg a ha,←hvg b hb,hy _ (mem_image_of_mem P ha),hy _ (mem_image_of_mem P hb)] at hn
    exact hn rfl
end GeneralMultibrot.ActualPrimitivePowerFactorLimit
