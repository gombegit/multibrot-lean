/- A single exact target old real reference u0 suffices for the
whole two-depth decision. The native old/new ordinary maps and
their integer deck offsets may DIFFER between the two depths.
The signed short condition applies to every retained short leaf
or the long 18-turn window bound applies to every retained long
leaf. No metric records are replaced, and no cross-depth equality
of native ordinary marks is asserted. -/
module
public import GeneralMultibrot.ActualDLH4TwoDepthFootBand
@[expose] public section
open Set Function
open GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry

theorem actual_H4_common_reference_two_depth_band {ι κ:Type*}
    {E₀ S₀ ν₀ E₁ S₁ ν₁:ℝ→ℝ}
    (hE₀:StrictMono E₀)(hE₀s:Surjective E₀)(hE₀p:∀x,E₀ (x+1)=E₀ x+1)
    (hS₀:StrictMono S₀)(hS₀s:Surjective S₀)(hS₀p:∀x,S₀ (x+1)=S₀ x+1)
    (hE₁:StrictMono E₁)(hE₁p:∀x,E₁ (x+1)=E₁ x+1)
    (hS₁:StrictMono S₁)(hS₁p:∀x,S₁ (x+1)=S₁ x+1)
    {l r u₀ x₀ η₀ x₁ η₁:ℝ}(hlr:l<r)(hW:r-l≤1){j₀ j₁:ℤ}
    (hRefOld₀:S₀ x₀=E₀ u₀)(hRefRet₀:E₀ u₀=S₀ (ν₀ η₀)+j₀)
    (hRefOld₁:S₁ x₁=E₁ u₀)(hRefRet₁:E₁ u₀=S₁ (ν₁ η₁)+j₁)
    (u v X H:ι→ℝ)(U V X' H':κ→ℝ)
    (hShort:∀i:ι,u i∈Ioo l r∧v i∈Ioo l r∧S₀ (X i)=E₀ (u i)∧E₀ (v i)=S₀ (ν₀ (H i))+j₀)
    (hLong:∀i:κ,U i∈Ioo l r∧V i∈Ioo l r∧S₁ (X' i)=E₁ (U i)∧E₁ (V i)=S₁ (ν₁ (H' i))+j₁):
    (∀i:κ,|X' i-x₁|≤(18:ℝ)∧|ν₁ (H' i)-ν₁ η₁|≤(18:ℝ))∨
      (∀i:ι,17<X i-x₀∧ν₀ (H i)-ν₀ η₀≤X i-x₀+1)∨
      (∀i:ι,X i-x₀< -17∧X i-x₀-1≤ν₀ (H i)-ν₀ η₀):=by
  rcases actual_short_depth_band_or_spiral hE₀ hE₀s hE₀p hS₀ hS₀s hS₀p hlr hW hRefOld₀ hRefRet₀ with hb|hp|hn
  · left
    intro i
    obtain ⟨hu,hv,hx,hy⟩:=hLong i
    exact actual_long_depth_bounded_foot_band hE₁ hE₁p hS₁ hS₁p hRefOld₁ hRefRet₁ hb
      (X' i) (H' i) (U i) (V i) hu hv hx hy
  · right;left
    intro i
    obtain ⟨hu,hv,hx,hy⟩:=hShort i
    exact hp (X i) (H i) (u i) (v i) hu hv hx hy
  · right;right
    intro i
    obtain ⟨hu,hv,hx,hy⟩:=hShort i
    exact hn (X i) (H i) (u i) (v i) hu hv hx hy

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
