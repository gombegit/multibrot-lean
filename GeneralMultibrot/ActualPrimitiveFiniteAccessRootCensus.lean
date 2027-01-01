/- If the d actual finite physical return-ray lifts share one
target access, their model external phases really exhaust its d-th
roots, without identifying a choice by an arbitrary permutation. 
Cyclic order selection is a separate geometric step. -/
module
public import GeneralMultibrot.ActualInvariantPreperiodicAccess
public import GeneralMultibrot.PowerCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PowerCovering GeneralMultibrot.ActualInvariantPreperiodicAccess
namespace GeneralMultibrot.ActualPrimitiveFiniteAccessRootCensus
set_option maxHeartbeats 2400000

theorem actual_finite_access_root_census {d:ℕ}(hd:0<d)
    {ι:Type*}[Finite ι](hCard:Nat.card ι=d)
    {F:ι→ℝ→ℂ}{G:ℝ→ℂ}{v:ℂ}{r:ℝ}(hr:0<r)(hv:‖v‖=1)
    (hF:∀i,ContinuousOn (F i) (Ioo 0 r))
    (hPow:∀i,∀ᶠ t in 𝓝[>] (0:ℝ),F i t^d=G t)
    (hDistinct:∀i j,i≠j→∀ᶠ t in 𝓝[>] (0:ℝ),F i t≠F j t)
    (hLim:Tendsto G (𝓝[>] (0:ℝ)) (𝓝 v)):
    ∃ e:ι≃{z:ℂ//z^d=v},
      (∀i,Tendsto (F i) (𝓝[>] (0:ℝ)) (𝓝 (e i:ℂ)))∧
      (∀i,∀ᶠ t in 𝓝[>] (0:ℝ), F i t=(e i:ℂ)*Complex.exp (Complex.log (G t/v)/(d:ℂ))):=by
  have hP(i:ι):Tendsto (fun t=>F i t^d) (𝓝[>] (0:ℝ)) (𝓝 v):=
    hLim.congr' ((hPow i).mono (fun t ht => ht.symm))
  choose b hB hBpow hBL hBrep using fun i=>local_power_root_limit_and_representation hd hr (hF i) hv (hP i)
  have hRep(i:ι):∀ᶠ t in 𝓝[>] (0:ℝ),F i t=b i*Complex.exp (Complex.log (G t/v)/(d:ℂ)):=by
    filter_upwards[hPow i,hBrep i] with t ht hrep
    simpa only[ht] using hrep
  let e(i:ι):{z:ℂ//z^d=v}:=⟨b i,hBpow i⟩
  have hEi:Injective e:=by
    intro i j he
    by_contra hn
    have he':b i=b j:=congrArg Subtype.val he
    obtain ⟨t,hti,htj,hne⟩:=((hRep i).and ((hRep j).and (hDistinct i j hn))).exists
    exact hne (by rw[hti,htj,he'])
  have hv0:v≠0:=norm_ne_zero_iff.1 (by rw[hv];exact one_ne_zero)
  letI:Finite {z:ℂ//z^d=v}:=(powerFiber_finite d hd v hv0).to_subtype
  have hCard':Nat.card ι=Nat.card {z:ℂ//z^d=v}:=hCard.trans (powerFiber_natCard d hd v hv0).symm
  let e':ι≃{z:ℂ//z^d=v}:=Equiv.ofBijective e ((Nat.bijective_iff_injective_and_card e).2 ⟨hEi,hCard'⟩)
  exact ⟨e',hBL,hRep⟩

end GeneralMultibrot.ActualPrimitiveFiniteAccessRootCensus
