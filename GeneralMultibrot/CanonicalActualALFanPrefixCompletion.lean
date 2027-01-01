/-
Private general-degree Multibrot AL6.3. Complete a true chosen
avoiding periodic-side prefix from its genuine tip-ray
intersection all the way to the original first nonperiodic
contact. Both actual terminal fine marks lie in the same
translated physical fan block; the uniform low rectangle is
derived from that actual open fan geometry, and the joined
coarse component is pinned by the actual original positive
lift, not selected independently. The identical argument
applies to either genuine orientation of the tip hop.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixContact
public import GeneralMultibrot.CanonicalActualFanLowRectangle

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2000000

theorem actual_AL_tip_prefix_to_original_contact {d:ℕ}(hd:2≤d){c p:ℂ}
    {K M U Y Z D:Set ℂ}{φ θ P Q T:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)
    (F:AF Y (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)
    (B:AF Z N Q k)(I₀:PhysicalFanInterval hd c K M U (φ:=φ) R p)
    {ε H:ℝ}(hε:0<ε)(hH:0<H)
    (hSector:∀w∈exterior,‖w‖<Real.exp ε→φ w∈U→ greenPotential d c (φ w)<H→φ w∈D)
    (hD:IsOpen D)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 0 J L)(β:ProperIdealPath h 0 0 J' L')
    (coarse:C(I,ℂ))(Td:DifferentiableOn ℂ T (S h))(Tm:MapsTo T (S h) (S k))
    (Te:∀z∈S h,Q (T z)=P z)(hEq:∀t∈Ioo (0:I) 1,Q (coarse t)=P (α.path t))
    {v:I}(hv:v∈Ioo (0:I) 1)(hPin:T (α.path v)=coarse v)
    (hβ:∀t∈Ioo (0:I) 1,P (β.path t)∈D)(hC:coarse 1∈S k)(hCD:Q (coarse 1)∈D)
    {n:ℤ}
    (hαI:(α.path 1).re∈Ioo (I₀.lo+n) (I₀.hi+n))
    (hβI:(β.path 1).re∈Ioo (I₀.lo+n) (I₀.hi+n))
    {t:I}(ht:t∈Ioo (0:I) 1){y:ℝ}(η:Path (y:ℂ) (T (β.path t)))
    (hη:∀s:I,0<s→η s∈S k∧Q (η s)∈D):
    ∃η':Path (y:ℂ) (coarse 1),∀s:I,0<s→η' s∈S k∧Q (η' s)∈D:=by
  let l:ℝ:=(I₀.lo+n+min (α.path 1).re (β.path 1).re)/2
  let u:ℝ:=(I₀.hi+n+max (α.path 1).re (β.path 1).re)/2
  have hl:I₀.lo+(n:ℝ)<l:=by dsimp[l];linarith [lt_min hαI.1 hβI.1]
  have hu:u<I₀.hi+(n:ℝ):=by dsimp[u];linarith [max_lt hαI.2 hβI.2]
  have ha:(α.path 1).re∈Ioo l u:=by
    dsimp[l,u]
    exact ⟨by linarith [min_le_left (α.path 1).re (β.path 1).re,hαI.1],
      by linarith [le_max_left (α.path 1).re (β.path 1).re,hαI.2]⟩
  have hb:(β.path 1).re∈Ioo l u:=by
    dsimp[l,u]
    exact ⟨by linarith [min_le_right (α.path 1).re (β.path 1).re,hβI.1],
      by linarith [le_max_right (α.path 1).re (β.path 1).re,hβI.2]⟩
  obtain ⟨τ,hτ,hLow⟩:=actual_fan_interval_avoiding_rectangle hd E hKF hYK F R I₀ hε hH hSector hl hu
  obtain ⟨μ,hμ⟩:=actual_AL_join_prefix_hit_to_contact B α β coarse Td Tm Te hEq hv hPin
    hD hβ hC hCD ht hτ ha hb hLow
  let μ':Path (T (β.path t)) (coarse 1):=μ.map continuous_subtype_val
  refine ⟨η.trans μ',?_⟩
  intro s hs
  rw [Path.trans_apply]
  split_ifs with h
  · exact hη _ (by change 0<2*(s:ℝ);linarith [show 0<(s:ℝ) from hs])
  · exact ⟨(μ _).2,hμ _⟩

end GeneralMultibrot.CanonicalFullContinuum
