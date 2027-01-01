/- Noncut phase uniqueness only needs a simple INITIAL
reference piece. A continued physical path may later wander;
rescale the true initial segment and use the verified genuine
two-access cusp census. -/
module
public import GeneralMultibrot.ActualDLNoncutReferenceAccess
public import GeneralMultibrot.ActualDLH4InitialMark

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000

/-- The actual ordinary phase of a local simple initial access
is uniquely determined by its true noncut landing point. -/
theorem actual_noncut_locally_simple_access_direction {K:Set ℂ}{φ θ:ℂ → ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){p:ℂ}(hp:p∈K)(hNC:IsPreconnected (K\{p}))
    {γ η:ℝ → ℂ}(γc:Continuous γ)(ηc:Continuous η)(γ0:γ 0=p)(η0:η 0=p)
    {r s:ℝ}(hr:0<r)(hs:0<s)
    (γout:∀t∈Ioc (0:ℝ) r,γ t∈Kᶜ)(ηout:∀t∈Ioc (0:ℝ) s,η t∈Kᶜ)
    (γi:InjOn γ (Icc 0 r))(ηi:InjOn η (Icc 0 s))
    {x y:ℂ}(hx:‖x‖=1)(hy:‖y‖=1)
    (γL:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 x))(ηL:Tendsto (θ∘η) (𝓝[>] (0:ℝ)) (𝓝 y)):
    x=y:=by
  let f:ℝ → ℝ:=fun t=>r*t
  let g:ℝ → ℝ:=fun t=>s*t
  have fm:MapsTo f (Ioc (0:ℝ) 1) (Ioc 0 r):=fun t ht=>⟨mul_pos hr ht.1,by simpa [f] using mul_le_of_le_one_right hr.le ht.2⟩
  have gm:MapsTo g (Ioc (0:ℝ) 1) (Ioc 0 s):=fun t ht=>⟨mul_pos hs ht.1,by simpa [g] using mul_le_of_le_one_right hs.le ht.2⟩
  have fm':MapsTo f (Icc (0:ℝ) 1) (Icc 0 r):=fun t ht=>⟨mul_nonneg hr.le ht.1,mul_le_of_le_one_right hr.le ht.2⟩
  have gm':MapsTo g (Icc (0:ℝ) 1) (Icc 0 s):=fun t ht=>⟨mul_nonneg hs.le ht.1,mul_le_of_le_one_right hs.le ht.2⟩
  have fi:Injective f:=fun a b he=>mul_left_cancel₀ hr.ne' he
  have gi:Injective g:=fun a b he=>mul_left_cancel₀ hs.ne' he
  have f0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=actual_positive_scale_lower_nhds hr
  have g0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=actual_positive_scale_lower_nhds hs
  exact actual_noncut_simple_access_direction E hK hp hNC (γc.comp (continuous_const.mul continuous_id))
    (ηc.comp (continuous_const.mul continuous_id)) (by simpa [f] using γ0) (by simpa [g] using η0)
    (fun t ht=>γout _ (fm ht)) (fun t ht=>ηout _ (gm ht))
    (γi.comp fi.injOn fm') (ηi.comp gi.injOn gm') hx hy (γL.comp f0) (ηL.comp g0)

end GeneralMultibrot.ActualDLRealAttachment
