/- Genuine cut-free low connector that is literally vertical
at its new accessible starting mark, then horizontal. Radial
landing is available without an unjustified tangential limit
of a Julia-boundary chart.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalProperAvoidanceSplice
public import GeneralMultibrot.CanonicalActualPeriodicCutSlideGain

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000

/-- Actual vertical first, then horizontal in the full certified
low rectangle, with literal initial ray parameter. -/
theorem actual_AL_low_proper_radial_tail {h a b τ x:ℝ}{X:Type*}[TopologicalSpace X]
    {p:S h→X}{D:Set X}{z:S h}(hx:x∈Icc a b)(hz:(z:ℂ)∈lowRect a b τ)
    (hLow:∀w:S h,(w:ℂ)∈lowRect a b τ→p w∈D):
    ∃γ:Path (x:ℂ) (z:ℂ), (∀t:I,0<t→∃ht:γ t∈S h,p ⟨γ t,ht⟩∈D)∧
      ∀t:I,(t:ℝ)≤1/2→γ t=(x:ℂ)+((2*(t:ℝ)*(z:ℂ).im:ℝ):ℂ)*Complex.I:=by
  let w:ℂ:=(x:ℂ)+((z:ℂ).im:ℂ)*Complex.I
  let v:C(I,ℂ):=⟨fun t=>(x:ℂ)+(((t:ℝ)*(z:ℂ).im:ℝ):ℂ)*Complex.I,by fun_prop⟩
  let α:Path (x:ℂ) w:=⟨v,by simp[v],by simp[v,w]⟩
  let g:C(I,ℂ):=⟨fun t=>(1-(t:ℝ))•w+(t:ℝ)•(z:ℂ),by fun_prop⟩
  let β:Path w (z:ℂ):=⟨g,by simp[g],by simp[g]⟩
  let γ:=α.trans β
  have hα(t:I)(ht:0<t):∃ht':α t∈S h,p ⟨α t,ht'⟩∈D:=by
    have hi:(α t).im=(t:ℝ)*(z:ℂ).im:=by simp[α,v]
    have hr:(α t).re=x:=by simp[α,v]
    have hS:α t∈S h:=by
      change 0<(α t).im∧(α t).im<h
      rw[hi]
      exact ⟨mul_pos ht z.2.1,(mul_le_of_le_one_left z.2.1.le t.2.2).trans_lt z.2.2⟩
    refine ⟨hS,hLow _ ?_⟩
    change (α t).re∈Icc a b∧0<(α t).im∧(α t).im<τ
    rw[hr,hi]
    exact ⟨hx,mul_pos ht z.2.1,(mul_le_of_le_one_left z.2.1.le t.2.2).trans_lt hz.2.2⟩
  have hβ(t:I):∃ht':β t∈S h,p ⟨β t,ht'⟩∈D:=by
    have hi:(β t).im=(z:ℂ).im:=by simp[β,g,w,Complex.real_smul];ring
    have hr:(β t).re=(1-(t:ℝ))*x+(t:ℝ)*(z:ℂ).re:=by simp[β,g,w,Complex.real_smul]
    have hS:β t∈S h:=by change 0<(β t).im∧(β t).im<h;rw[hi];exact z.2
    refine ⟨hS,hLow _ ?_⟩
    change (β t).re∈Icc a b∧0<(β t).im∧(β t).im<τ
    rw[hi,hr]
    exact ⟨(convex_Icc a b) hx hz.1 (one_sub_nonneg t) (nonneg t) (sub_add_cancel _ _),z.2.1,hz.2.2⟩
  refine ⟨γ,?_,?_⟩
  · intro t ht
    change ∃ht':(α.trans β) t∈S h,p ⟨(α.trans β) t,ht'⟩∈D
    rw [Path.trans_apply]
    split_ifs
    · exact hα _ (by change 0<2*(t:ℝ);linarith [show 0<(t:ℝ) from ht])
    · exact hβ _
  · intro t ht
    change (α.trans β) t=_
    rw [Path.trans_apply,dif_pos ht]
    simp [α,v]

end GeneralMultibrot.ActualALMeasuredSelection
