/- Private general-degree Multibrot AL6.3. Complete fixed-end
replacement of an essential gap between two actual nonperiodic
contacts. Each contact is either on a genuine isolated inverse
island or on a genuine attached inverse fan. The physical input
is its actual avoiding neighborhood and marked fan sector. Both
low rectangles and the original coarse endpoint homotopy are
derived. The chosen actual inverse class is supplied by
CanonicalActualIntrinsicInverseAvoidance. -/
module
public import GeneralMultibrot.CanonicalActualALEssentialPhysicalCollars

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2200000

/-- The only two genuine AL inverse-fan contact neighborhoods.
The designated physical contact belongs to the avoiding domain;
its fine island is either wholly enclosed or has the exact
ordinary fan block in the specified true sector. -/
def ActualEssentialContactNeighborhood {d:ℕ}(hd:2≤d)(c:ℂ)
    (K M D:Set ℂ){φ θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)(z:ℂ):Prop:=
  z∈K∧z∈D∧(K⊆D∨∃p:ℂ,∃U:Set ℂ,∃I₀:PhysicalFanInterval hd c K M U (φ:=φ) R p,
    z∈U∧z≠p∧∃ ε H:ℝ,0<ε∧0<H∧
      ∀w∈exterior,‖w‖<Real.exp ε → φ w∈U → greenPotential d c (φ w)<H → φ w∈D)

/-- The two true marked endpoint collars from physical inverse
islands and their attached fans, with complete original coarse
fixed-end avoidance even if the old gap itself crossed the
forbidden vertical many times. -/
theorem actual_AL_essential_internal_fixed_end {d:ℕ}(hd:2≤d){c:ℂ}
    {Y Z K K' M M' D:Set ℂ}(hZ:IsOpen Z)(hYZ:Y⊆Z)(hD:IsOpen D)
    (hKF:K⊆filledJuliaSet d c)(hK'F:K'⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)(hYK':Y⊆K'ᶜ)
    {φ θ ψ ξ P P' Q T U:ℂ→ℂ}{h j k e:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair K' ψ ξ)(A:AF Y (𝓝ˢ K) P h)(A':AF Y (𝓝ˢ K') P' j)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd ξ P' j)(B:AF Z N Q k)
    (L:Lift P P' h j T U)
    {J K₀ J' K₀':Set ℝ}(α:ProperIdealPath h 0 e J K₀)(β:ProperIdealPath h 0 e J' K₀')
    {a b:S k}(γ:Path a b)(hOriginal:∀v∈Ioo (0:I) 1,P (α.path v)=Q (γ v))
    (hβ:∀v∈Ioo (0:I) 1,P (β.path v)∈D)
    (hContact:ActualEssentialContactNeighborhood hd c K M D (φ:=φ) R (Q a))
    (hContact':ActualEssentialContactNeighborhood hd c K' M' D (φ:=ψ) R' (Q b))
    {l u l' u' x y:ℝ}
    (hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo l u))
    (hFree':Disjoint (actualRealRayMarks hd c M' R') (Ioo l' u'))
    (hα0:(α.path 0).re∈Ioo l u)(hβ0:(β.path 0).re∈Ioo l u)
    (hx:x∈Ioo l' u')(hy:y∈Ioo l' u')
    (hα1:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (x:ℂ)))
    (hβ1:Tendsto (T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (y:ℂ))):
    ∃δ:Path ((B.maps.restrict:S k→Z) a) ((B.maps.restrict:S k→Z) b),
      (∀v,(δ v:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  have hQc:Continuous (Q∘(fun z:S k=>(z:ℂ))):=
    continuousOn_iff_continuous_domRestrict.mp B.diff.continuousOn
  let γP:Path (Q a) (Q b):=γ.map hQc
  have hPhys:∀v∈Ioo (0:I) 1,P (α.path v)=γP v:=hOriginal
  have hC₀:∃l₀ u₀ τ₀:ℝ,0<τ₀∧(α.path 0).re∈Ioo l₀ u₀∧(β.path 0).re∈Ioo l₀ u₀∧
      ∀z∈S h,z∈lowRect l₀ u₀ τ₀ → P z∈D:=by
    rcases hContact.2.2 with hKD|⟨p,U,I₀,hU,hNe,ε,H,hε,hH,hSector⟩
    · exact actual_AL_isolated_side_collar A hD hKD _ _
    · exact actual_AL_essential_initial_fan_collar hd E hKF hYK A R I₀ hε hH hSector α γP hPhys hU hNe hFree hα0 hβ0
  have hC₁:∃l₁ u₁ τ₁:ℝ,0<τ₁∧x∈Ioo l₁ u₁∧y∈Ioo l₁ u₁∧
      ∀z∈S j,z∈lowRect l₁ u₁ τ₁ → P' z∈D:=by
    rcases hContact'.2.2 with hKD|⟨p,V,I₀,hV,hNe,ε,H,hε,hH,hSector⟩
    · exact actual_AL_isolated_side_collar A' hD hKD _ _
    · exact actual_AL_essential_terminal_fan_collar hd E' hK'F hYK' A' R' I₀ hε hH hSector α γP hPhys hV hNe L.c L.m hFree' hx hy hα1
  obtain ⟨l₀,u₀,τ₀,hτ₀,hA₀,hB₀,hC₀⟩:=hC₀
  obtain ⟨l₁,u₁,τ₁,hτ₁,hA₁,hB₁,hC₁⟩:=hC₁
  exact actual_internal_gap_from_marked_limits hZ hYZ A A' B L α β γ hOriginal hD
    hContact.2.1 hContact'.2.1 hβ hτ₀ hτ₁ hA₀ hB₀ hA₁ hB₁ hα1 hβ1 hC₀ hC₁

end GeneralMultibrot.CanonicalFullContinuum
