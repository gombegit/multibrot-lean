/- One actual raw native root arm is clamped at its own ordinary
rim. All high prefixes are left literal, and each exact native
root reference class is preserved. The clamped arm is chosen
before the recursive Side construction and all finite registries. -/
module
public import GeneralMultibrot.ActualB13PhysicalOuterClampClass
public import GeneralMultibrot.ActualB13SharedRootNativeReference
public import GeneralMultibrot.ActualB13NativeOuterReferenceOutsideBush
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 3000000

theorem actual_native_root_chart_clamp_reference
    {K P:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (χ:ℂ≃ₜℂ){R:ℝ}(hR:1<R)
    (hχ:∀z∉K,R≤‖θ z‖→χ z=θ z/(R:ℂ))
    (hSafe:∀z∉K,‖θ z‖≤R→z∉P)
    {p w:ℂ}{Ω:ℝ→ℂ}(W:FullPath (Kᶜ∩Pᶜ) p w Ω)
    (hp:R≤‖θ p‖)(hw:‖θ w‖=R)(hwχ:w=χ.symm 1)
    {ι:Type*}(start:ι→ℂ)(high r Init:ι→ℝ→ℂ)(x:ι→ℂ)
    (hHigh:∀i,FullPath Pᶜ (start i) p (high i))
    (hTail:∀i,FullPath Pᶜ w (x i) (r i))
    (hInit:∀i,Lnd Pᶜ (join (join (high i) Ω) (r i)) (Init i)):
    ∃L:ℝ→ℂ,FullPath ({z|1≤‖χ z‖}∩Pᶜ) p (χ.symm 1) L∧
      (∀i,Lnd Pᶜ (join (join (high i) L) (r i)) (Init i))∧
      L=actualOrdinaryClamp φ θ R∘Ω:=by
  let L:=actualOrdinaryClamp φ θ R∘Ω
  obtain ⟨A,hC⟩:=actual_ordinary_clamp_path E hR hSafe W hp hw.ge
  have hMaps:{z|R≤‖θ z‖}∩Kᶜ∩Pᶜ⊆{z|1≤‖χ z‖}∩Pᶜ:=by
    intro z hz
    refine ⟨?_,hz.2⟩
    rw[mem_setOf,hχ z hz.1.2 hz.1.1,norm_div,norm_real,Real.norm_of_nonneg (zero_lt_one.trans hR).le]
    exact (le_div_iff₀ (zero_lt_one.trans hR)).2 (by simpa using hz.1.1)
  have hL:FullPath ({z|1≤‖χ z‖}∩Pᶜ) p w L:=A.mono hMaps
  have H:Lnd Pᶜ L Ω:=(hC.mono inter_subset_right).symm
  refine ⟨L,hwχ ▸ hL,?_,rfl⟩
  intro i
  have F:= (hHigh i).refl_class.cat H ((hHigh i).2.2.2.trans hL.2.2.1.symm)
  have hEnds:join (high i) L 1=(r i) 0:=by
    rw[join_one,hL.2.2.2,(hTail i).2.2.1]
  exact (F.cat (hTail i).refl_class hEnds).trans (hInit i)

end GeneralMultibrot.ActualNormalizedFilledEnd
