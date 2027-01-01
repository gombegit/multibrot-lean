/- Every actual crossing of the outer source annulus meets the
full physical preimage of each intermediate equilibrium level in
the target collar. Properness forces the genuine outer boundary
map; the normalized cut-height glued by one is continuous. -/
module
public import GeneralMultibrot.ActualProperIterateCriticalCountCore
public import GeneralMultibrot.ActualAnalyticRingLevel

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real Classical
namespace GeneralMultibrot.ActualDrachPhysicalSeparator
open GeneralMultibrot.ActualProperIterateCriticalCountCore
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
set_option maxHeartbeats 1800000

/-- Exact physical frontier image containment from actual properness. -/
theorem actual_proper_frontier_maps {F:ℂ→ℂ}(hF:Continuous F)
    {A B:Set ℂ}(hA:TauCeti.IsJordanDomain A)(hB:TauCeti.IsJordanDomain B)
    (hM:F '' A=B)(hP:∀K:Set ℂ,IsCompact K→K⊆B→IsCompact (A∩F⁻¹' K)):
    MapsTo F (frontier A) (frontier B):=by
  obtain ⟨a,ha⟩:=hA.nonempty
  have hEq:=actual_proper_open_component hF hA.isOpen hA.isConnected.isPreconnected hB.isOpen hM hP ha
  have hCl:closure A⊆A∪(F⁻¹'B)ᶜ:=by
    rw [hEq]
    simpa only [compl_compl] using GeneralMultibrot.CutTopology.closure_comp (hB.isOpen.preimage hF).isClosed_compl a
  have hMap:MapsTo F A B:=fun z hz=>hM ▸ mem_image_of_mem F hz
  have hClMap:=(hMap.mono_right subset_closure).closure_left hF isClosed_closure
  intro z hz
  rw [hA.isOpen.frontier_eq] at hz
  rw [hB.isOpen.frontier_eq]
  exact ⟨hClMap hz.1,(hCl hz.1).resolve_left hz.2⟩

/-- A continuous height that agrees with the actual target-collar
potential inside the physical source collar, and equals one outside. -/
def extendedCutHeight {A' B' B:Set ℂ}{C:RingCoordinates B' (closure B)}
    (M:MarkedRingHeight C)(F:ℂ→ℂ)(z:ℂ):ℝ:=
  A'.piecewise (M.u∘F) (fun _=>1) z

theorem extendedCutHeight_continuous {A' B' B:Set ℂ}
    {C:RingCoordinates B' (closure B)}(M:MarkedRingHeight C)
    {F:ℂ→ℂ}(hF:Continuous F)(hA:TauCeti.IsJordanDomain A')(hB:TauCeti.IsJordanDomain B')
    (hMap:F '' A'=B')(hProp:∀K:Set ℂ,IsCompact K→K⊆B'→IsCompact (A'∩F⁻¹'K)):
    Continuous (extendedCutHeight (A':=A') M F):=by
  have hFr:=actual_proper_frontier_maps hF hA hB hMap hProp
  unfold extendedCutHeight
  exact Continuous.piecewise
    (fun z hz=>M.high (F z) (show F z∉B' from (hB.isOpen.frontier_eq ▸ hFr hz).2))
    (M.cont.comp hF) continuous_const

/-- Genuine physical separator. Every continuous source crossing
from its inner compact boundary to its outer physical frontier
must meet the preimage of the complete positive target collar level. -/
theorem actual_crossing_meets_level {U A' A B' B:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hA':TauCeti.IsJordanDomain A')
    (hB':TauCeti.IsJordanDomain B')
    (hAA':closure A⊆A')(hA'U:closure A'⊆U)
    {C:RingCoordinates B' (closure B)}(M:MarkedRingHeight C)
    {F:ℂ→ℂ}(hF:Continuous F)(hMap':F '' A'=B')
    (hProp':∀K:Set ℂ,IsCompact K→K⊆B'→IsCompact (A'∩F⁻¹'K))
    (hMap:F '' A=B)
    {g:ℝ→ℂ}(hg:ContinuousOn g (Ioo 0 1))
    (hg0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ (closure A)))
    (hg1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝ˢ (frontier U)))
    {s:ℝ}(hs:0<s)(hs1:s<1):
    ∃t∈Ioo (0:ℝ) 1,g t∈A'∧M.u (F (g t))=s:=by
  let W:=extendedCutHeight (A':=A') M F
  have hW:Continuous W:=extendedCutHeight_continuous M hF hA' hB' hMap' hProp'
  have hZ:∀z∈closure A,W z=0:=by
    intro z hz
    have hFA:MapsTo F A B:=fun z hz=>hMap ▸ mem_image_of_mem _ hz
    have hFcl:MapsTo F (closure A) (closure B):=
      (hFA.mono_right subset_closure).closure_left hF isClosed_closure
    change A'.piecewise (M.u∘F) (fun _=>1) z=0
    rw [piecewise_eq_of_mem _ _ _ (hAA' hz)]
    exact M.low _ (hFcl hz)
  have hO:∀z∈frontier U,W z=1:=by
    intro z hz
    have hn:z∉A':=fun h=>(hU.isOpen.frontier_eq ▸ hz).2
      (hA'U (subset_closure h))
    change A'.piecewise (M.u∘F) (fun _=>1) z=1
    rw [piecewise_eq_of_notMem _ _ _ hn]
  have hG0: Tendsto (W∘g) (𝓝[>] (0:ℝ)) (𝓝 0):=
    (hW.tendsto_nhdsSet_nhds hZ).comp hg0
  have hG1: Tendsto (W∘g) (𝓝[<] (1:ℝ)) (𝓝 1):=
    (hW.tendsto_nhdsSet_nhds hO).comp hg1
  have hN0:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT one_pos
  have hN1:∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  obtain ⟨t0,ht0,h0⟩:=(hN0.and (hG0.eventually_lt_const hs)).exists
  obtain ⟨t1,ht1,h1⟩:=(hN1.and (hG1.eventually_const_lt hs1)).exists
  have hCont:ContinuousOn (W∘g) (Ioo (0:ℝ) 1):=hW.comp_continuousOn hg
  obtain ⟨t,ht,he⟩:=isPreconnected_Ioo.intermediate_value ht0 ht1 hCont ⟨h0.le,h1.le⟩
  have htA:g t∈A':=by
    by_contra hn
    have hW1:W (g t)=1:=by simp [W,extendedCutHeight,hn]
    rw [show W (g t)=s from he] at hW1
    exact hs1.ne hW1
  exact ⟨t,ht,htA,by simpa [W,extendedCutHeight,htA] using he⟩

end GeneralMultibrot.ActualDrachPhysicalSeparator
