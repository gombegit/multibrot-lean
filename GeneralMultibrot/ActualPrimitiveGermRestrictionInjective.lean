/- Exact injectivity of restriction on the true analytic Banach
slices, not on arbitrary bounded continuous functions or disconnected
domains. The normalization jet remains part of Tan; equality on
the open inner set extends to the entire closed outer domain. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import Mathlib.Analysis.Analytic.Uniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveGermRestrictionInjective
set_option maxHeartbeats 1200000

theorem actual_tan_germ_restriction_injective
    {d:ℕ}{U V:Set ℂ}(hU:IsOpen U)(hUc:IsPreconnected U)
    (hV:IsOpen V)(hVne:V.Nonempty)(hVU:V⊆U)
    (τ:Tan d U→L[ℂ]Tan d V)
    (hτ:∀q:Tan d U,∀z:closure V,(τ q).1 z=q.1 ⟨z,closure_mono hVU z.2⟩):
    Injective τ:=by
  intro q r he
  obtain ⟨F,hF,hq,_⟩:=q.2
  obtain ⟨G,hG,hr,_⟩:=r.2
  have hVeq:EqOn F G V:=by
    intro z hz
    let w:closure V:=⟨z,subset_closure hz⟩
    have e:=congrArg (fun t:Tan d V=>t.1 w) he
    rw[hτ q w,hτ r w,hq,hr] at e
    exact e
  obtain ⟨z₀,hz₀⟩:=hVne
  have hEvt:F=ᶠ[𝓝 z₀]G:=Filter.mem_of_superset (hV.mem_nhds hz₀) (fun z hz=>hVeq hz)
  have hEq:EqOn F G U:=
    (hF.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hG.differentiableOn.analyticOnNhd hU) hUc (hVU hz₀) hEvt
  apply Subtype.ext
  ext z
  rw[hq z,hr z]
  obtain ⟨u,hu,hLim⟩:=mem_closure_iff_seq_limit.1 z.2
  have hWithin:Tendsto u atTop (𝓝[closure U] (z:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨hLim,Eventually.of_forall (fun n=>subset_closure (hu n))⟩
  have hFLim:=((hF.continuousOn _ z.2).tendsto.comp hWithin)
  have hGLim:=((hG.continuousOn _ z.2).tendsto.comp hWithin)
  exact tendsto_nhds_unique hFLim (hGLim.congr (fun n=>(hEq (hu n)).symm))

end GeneralMultibrot.ActualPrimitiveGermRestrictionInjective
