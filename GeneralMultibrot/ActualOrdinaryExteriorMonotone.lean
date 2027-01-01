/- Actual ordinary exterior potential is monotone under inclusion of
full compact continua. Schwarz at infinity is used on the genuine
two inverse conformal maps. -/
module
public import GeneralMultibrot.ActualReturnRoundNeighborhood
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_ordinary_exterior_norm_mono {A B:Set ℂ}{φA θA φB θB:ℂ→ℂ}
    (hA:IsCompact A)(hAB:A⊆B)(EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    {z:ℂ}(hz:z∉B):
    ‖θB z‖≤‖θA z‖:=by
  let f:ℂ→ℂ:=fun w=>θA (φB w)
  let g:ℂ→ℂ:=fun ζ=>(f ζ⁻¹)⁻¹
  let V:=ball (0:ℂ) 1\{0}
  have hFo:MapsTo f exterior exterior:=fun w hw=>EA.theta_maps (fun h=>EB.phi_maps hw (hAB h))
  have hF:DifferentiableOn ℂ f exterior:=EA.theta_diff.comp EB.phi_diff
    (fun w hw h=>EB.phi_maps hw (hAB h))
  have hGfar:Tendsto f (cobounded ℂ) (cobounded ℂ):=EA.theta_far.comp EB.phi_far
  have hInv:MapsTo (fun ζ:ℂ=>ζ⁻¹) V exterior:=by
    intro ζ hζ
    change 1<‖ζ⁻¹‖
    rw [norm_inv,one_lt_inv₀ (norm_pos_iff.2 hζ.2)]
    exact mem_ball_zero_iff.1 hζ.1
  have hgd:DifferentiableOn ℂ g V:=
    (hF.comp (show DifferentiableOn ℂ (fun ζ:ℂ=>ζ⁻¹) V from differentiableOn_id.inv fun ζ hz=>hz.2) hInv).inv
      (fun ζ hz=>norm_pos_iff.1 (one_pos.trans (hFo (hInv hz))))
  have hgb:∀ζ∈V,‖g ζ‖≤1:=by
    intro ζ hζ
    change ‖(f ζ⁻¹)⁻¹‖≤1
    rw [norm_inv]
    exact (inv_lt_one_of_one_lt₀ (hFo (hInv hζ))).le
  have hBdd:BddAbove (norm ∘ g '' V):=by
    refine ⟨1,?_⟩
    rintro _ ⟨ζ,hζ,rfl⟩
    exact hgb ζ hζ
  let G:=Function.update g 0 (limUnder (𝓝[≠] (0:ℂ)) g)
  have hGd:DifferentiableOn ℂ G (ball (0:ℂ) 1):=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ one_pos) hgd hBdd
  have hlim:Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 0):=
    tendsto_inv₀_cobounded.comp (hGfar.comp tendsto_inv₀_nhdsNE_zero)
  have hG0:G 0=0:=by simp [G,hlim.limUnder_eq]
  have hGm:MapsTo G (ball (0:ℂ) 1) (closedBall (0:ℂ) 1):=by
    intro ζ hζ
    rw [mem_closedBall_zero_iff]
    by_cases h:ζ=0
    · rw [h,hG0,norm_zero];norm_num
    · rw [show G ζ=g ζ from Function.update_of_ne h _ _]
      exact hgb ζ ⟨hζ,h⟩
  have hn:1<‖θB z‖:=EB.theta_maps hz
  let ζ:ℂ:=(θB z)⁻¹
  have hζN:‖ζ‖<1:=by change ‖(θB z)⁻¹‖<1;rw [norm_inv];exact inv_lt_one_of_one_lt₀ hn
  have hζ0:ζ≠0:=inv_ne_zero (norm_pos_iff.1 (one_pos.trans hn))
  have hS:=Complex.norm_le_norm_of_mapsTo_ball hGd hGm hG0 hζN
  have he:g ζ=(θA z)⁻¹:=by simp [g,f,ζ,EB.right z hz]
  rw [show G ζ=g ζ from Function.update_of_ne hζ0 _ _,he,norm_inv] at hS
  change ‖θA z‖⁻¹≤‖(θB z)⁻¹‖ at hS
  rw [norm_inv] at hS
  exact (inv_le_inv₀ (one_pos.trans (EA.theta_maps (fun H=>hz (hAB H)))) (one_pos.trans hn)).1 hS

theorem actual_round_inside_mono {A B:Set ℂ}{φA θA φB θB:ℂ→ℂ}
    (hA:IsCompact A)(hAB:A⊆B)(EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    {R:ℝ}:roundInside A θA R⊆roundInside B θB R:=by
  intro z hz
  by_cases h:z∈B
  · exact Or.inl h
  · rcases hz with hz|⟨hz,hR⟩
    · exact False.elim (h (hAB hz))
    · exact Or.inr ⟨h,(actual_ordinary_exterior_norm_mono hA hAB EA EB h).trans_lt hR⟩

end GeneralMultibrot.ActualCircleEnergySeparation
