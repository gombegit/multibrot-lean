/- One-way zero inclusion of two local analytic functions on the
actual COMMON Banach source yields analytic divisibility on that
entire source germ. A nonzero derivative of the second scalar makes
the quotient an analytic unit. This is stronger than comparing
orders along one prescribed curve. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticChordFactor
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
open GeneralMultibrot.ActualPrimitiveBanachAnalyticChordFactor
namespace GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

theorem actual_banach_analytic_one_way_division_direction
    {p:E}{F G:E→ℂ}(hF:AnalyticAt ℂ F p)(hG:AnalyticAt ℂ G p)
    (hF0:F p=0)(hClass:∀ᶠ x in 𝓝 p,F x=0→G x=0)
    {v:E}(hv:fderiv ℂ F p v≠0):
    ∃U:E→ℂ,AnalyticAt ℂ U p∧U p=fderiv ℂ G p v/(fderiv ℂ F p v)∧
      ∀ᶠ x in 𝓝 p,G x=U x*F x:=by
  let L:E × ℂ→L[ℂ]E:=ContinuousLinearMap.fst ℂ E ℂ+(ContinuousLinearMap.snd ℂ E ℂ).smulRight v
  have hL(x:E × ℂ):L x=x.1+x.2•v:=by simp[L]
  have hLp:L (p,0)=p:=by simp[hL]
  let P : E × ℂ → ℂ := F ∘ L
  have hP:AnalyticAt ℂ P (p,0):=hF.comp_of_eq (L.analyticAt _) hLp
  have hP0:P (p,0)=0:=by simp[P,hLp,hF0]
  have hDP:fderiv ℂ P (p,0) (0,1)≠0:=by
    have hDer:HasFDerivAt F (fderiv ℂ F p) (L (p,0)):=hLp.symm ▸ hF.differentiableAt.hasFDerivAt
    unfold P
    rw[(hDer.comp _ L.hasFDerivAt).fderiv]
    simpa[hL] using hv
  obtain ⟨σ,hσ,hσ0,hσEq⟩:=impl hP hP0 hDP
  let Z:E→E:=fun x=>x+σ x•v
  have hZT:Tendsto Z (𝓝 p) (𝓝 p):=by
    simpa[Z,hσ0] using (tendsto_id.add (hσ.continuousAt.tendsto.smul tendsto_const_nhds) :
      Tendsto (fun x:E=>x+σ x•v) (𝓝 p) (𝓝 (p+σ p•v)))
  have hFZ:∀ᶠ x in 𝓝 p,F (Z x)=0:=by
    have ht:Tendsto (fun x:E=>(x,σ x)) (𝓝 p) (𝓝 (p,(0:ℂ))):=
      tendsto_id.prodMk_nhds (by simpa[hσ0] using hσ.continuousAt.tendsto)
    filter_upwards[ht.eventually hσEq] with x hx
    have h:=hx.2 rfl
    simpa[P,hL,Z] using h
  have hGZ:∀ᶠ x in 𝓝 p,G (Z x)=0:=by
    filter_upwards[hZT.eventually hClass,hFZ] with x hx hxF
    exact hx hxF
  obtain ⟨A,hA,hAp,hFchord⟩:=actual_banach_analytic_chord_factor hF hσ hσ0 v
  obtain ⟨B,hB,hBp,hGchord⟩:=actual_banach_analytic_chord_factor hG hσ hσ0 v
  have hAn:A p≠0:=hAp.symm ▸ hv
  let U:E→ℂ:=fun x=>B x/A x
  refine ⟨U,hB.div hA hAn,by simp[U,hAp,hBp],?_⟩
  filter_upwards[hFZ,hGZ,hFchord,hGchord,hA.continuousAt.eventually_ne hAn] with x hxF hxG hFch hGch hAx
  have hF':F x= -σ x*A x:=by
    change F (Z x)-F x=σ x*A x at hFch
    rw[hxF,zero_sub] at hFch
    linear_combination -hFch
  have hG':G x= -σ x*B x:=by
    change G (Z x)-G x=σ x*B x at hGch
    rw[hxG,zero_sub] at hGch
    linear_combination -hGch
  rw[hF',hG']
  dsimp[U]
  field_simp [hAx]

theorem actual_banach_analytic_one_way_unit
    {p:E}{F G:E→ℂ}(hF:AnalyticAt ℂ F p)(hG:AnalyticAt ℂ G p)
    (hF0:F p=0)(hDF:fderiv ℂ F p≠0)(hDG:fderiv ℂ G p≠0)
    (hClass:∀ᶠ x in 𝓝 p,F x=0→G x=0):
    ∃U:E→ℂ,AnalyticAt ℂ U p∧U p≠0∧∀ᶠ x in 𝓝 p,G x=U x*F x:=by
  obtain ⟨v,hvF,hvG⟩:∃v:E,fderiv ℂ F p v≠0∧fderiv ℂ G p v≠0:=by
    have hEx {L:E→L[ℂ]ℂ}(h:L≠0):∃x,L x≠0:=by
      by_contra! he;apply h;ext x;exact he x
    obtain ⟨v₁,h₁⟩:=hEx hDF
    obtain ⟨v₂,h₂⟩:=hEx hDG
    by_cases ht:fderiv ℂ G p v₁=0
    · by_cases ht':fderiv ℂ F p v₂=0
      · refine ⟨v₁+v₂,?_,?_⟩
        · rw[map_add,ht',add_zero];exact h₁
        · rw[map_add,ht,zero_add];exact h₂
      · exact ⟨v₂,ht',h₂⟩
    · exact ⟨v₁,h₁,ht⟩
  obtain ⟨U,hU,hUp,hEq⟩:=actual_banach_analytic_one_way_division_direction hF hG hF0 hClass hvF
  exact ⟨U,hU,hUp.symm ▸ div_ne_zero hvG hvF,hEq⟩
end GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
