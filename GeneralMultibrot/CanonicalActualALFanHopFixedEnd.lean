/-
Private general-degree Multibrot AL6.3. Internal contact gaps of a
genuine attached d-way inverse fan: derive actual avoiding coarse
fixed-end homotopy directly, from the original fine same/adjacent
real marked class. The fine endpoint fans and exact real deck
block are simultaneously identified. No hGap avoidance hypothesis
for this physical case survives.
-/
module
public import GeneralMultibrot.CanonicalActualFanGapPhysicalReplacement

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualFanGapPhysicalReplacement
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.CanonicalActualALFanHopFixedEnd
set_option maxHeartbeats 1700000

theorem actual_nonperiodic_fan_hop_fixed_end {ι:Type*}{d:ℕ}(hd:2≤d){c:ℂ}
    {K M Y Z D:Set ℂ}{φ θ P Q:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)
    (hZ:IsOpen Z)(hYZ:Y⊆Z)(hYK:Y⊆Kᶜ)
    (A:AF Y (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)(B:AF Z N Q k)
    (p:ι→ℂ)(hp:Injective p)(U:ι→Set ℂ)(hU:Pairwise fun i j=>Disjoint (U i) (U j))
    (F:∀i,PhysicalFanInterval hd c K M (U i) (φ:=φ) R (p i))
    {H:ℝ}(hH:0<H)(hD:IsOpen D)
    (hAvoid:∀i,∃ε>0,∀w∈exterior,‖w‖<Real.exp ε→φ w∈U i→
      greenPotential d c (φ w)<H→φ w∈D)
    {i j:ι}{s t:S k}(γ:Path s t)(hs:Q s∈U i)(ht:Q t∈U j)
    (hsNe:Q s≠p i)(htNe:Q t≠p j)(hsD:Q s∈D)(htD:Q t∈D)
    {J L:Set ℝ}(β:ProperIdealPath h 0 0 J L)
    (hγ:∀v∈Ioo (0:I) 1,P (β.path v)=Q (γ v))
    {a b a' b':ℝ}(hx:(β.path 0).re∈Ioo a b)(hy:(β.path 1).re∈Ioo a' b')
    (hA:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hB:Disjoint (actualRealRayMarks hd c M R) (Ioo a' b'))
    (hHop:(a=a'∧b=b')∨b=a'∨b'=a):
    i=j∧∃δ:Path ((B.maps.restrict:S k→Z) s) ((B.maps.restrict:S k→Z) t),
      (∀v,(δ v:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  have hQc:Continuous (Q ∘ fun w:S k=>(w:ℂ)):=
    continuousOn_iff_continuous_domRestrict.mp B.diff.continuousOn
  let γP : Path (Q s) (Q t):=γ.map hQc
  have hPhys:∀v∈Ioo (0:I) 1,P (β.path v)=γP v:=hγ
  obtain ⟨hij,l,u,τ,hτ,hx',hy',hLow,β',h0,h1,hβ⟩:=
    actual_completed_fan_trivial_hop_replacement hd E hK hKF hYK A R p hp U hU F hH hAvoid
      γP hs ht hsNe htNe β hPhys hx hy hA hB hHop
  refine ⟨hij,?_⟩
  exact actual_lower_lower_internal_gap_rectangle hZ hYZ A B β β' h0 h1 γ hγ hD hsD htD
    hβ hτ hx' hy' hLow

end GeneralMultibrot.CanonicalActualALFanHopFixedEnd
