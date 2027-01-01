/- Arbitrary actual simple landed arcs at one true noncut contact
of a full compact obstacle have the same ordinary mark. This
allows normalized hybrid reference paths to use exact original
physical marks without a global hybrid prime-end assertion. -/
module
public import GeneralMultibrot.CanonicalArbitraryCuspAccessCount
public import GeneralMultibrot.CanonicalLandedArcMark

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Noncut ordinary direction uniqueness for genuine simple
completed accesses, not assumed radial rays. -/
theorem actual_noncut_simple_access_direction {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K){p:ℂ}(hp:p∈K)(hNC:IsPreconnected (K\{p}))
    {γ η:ℝ→ℂ}(γc:Continuous γ)(ηc:Continuous η)(γ0:γ 0=p)(η0:η 0=p)
    (γout:∀t∈Ioc (0:ℝ) 1,γ t∈Kᶜ)(ηout:∀t∈Ioc (0:ℝ) 1,η t∈Kᶜ)
    (γi:InjOn γ (Icc 0 1))(ηi:InjOn η (Icc 0 1))
    {x y:ℂ}(hx:‖x‖=1)(hy:‖y‖=1)
    (γL:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 x))(ηL:Tendsto (θ∘η) (𝓝[>] (0:ℝ)) (𝓝 y)):
    x=y:=by
  by_contra hne
  let β:Fin 2→ℝ→ℂ:=fun i=>if i.val=0 then γ else η
  let v:Fin 2→ℂ:=fun i=>if i.val=0 then x else y
  have hβc:∀i,Continuous (β i):=by intro i;fin_cases i <;> simp [β,γc,ηc]
  have hβ0:∀i,β i 0=p:=by intro i;fin_cases i <;> simp [β,γ0,η0]
  have hβo:∀i t,t∈Ioc (0:ℝ) 1→β i t∈Kᶜ:=by
    intro i t ht
    fin_cases i
    · simpa [β] using γout t ht
    · simpa [β] using ηout t ht
  have hβi:∀i,InjOn (β i) (Icc 0 1):=by intro i;fin_cases i <;> simp [β] <;> assumption
  have hv:Injective v:=by intro i j he;fin_cases i <;> fin_cases j <;> simp_all [v]
  have hvN:∀i,‖v i‖=1:=by intro i;fin_cases i <;> simp [v,hx,hy]
  have hLim:∀i,Tendsto (θ∘β i) (𝓝[>] (0:ℝ)) (𝓝 (v i)):=by intro i;fin_cases i <;> simp [β,v] <;> assumption
  have hCount:=actual_arbitrary_cusp_access_count E hK hp (m:=2) (q:=1) (by omega)
    β hβc hβ0 hβo hβi v hv hvN hLim (fun _=>K\{p}) (fun _=>hNC) (by ext z;simp)
  omega

end GeneralMultibrot.ActualDLRealAttachment
