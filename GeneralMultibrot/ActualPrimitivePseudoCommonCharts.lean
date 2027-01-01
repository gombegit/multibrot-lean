/- The actual canonical common Sys for the true corrected primitive
cycle on any fixed bounded full simply connected physical host.
No measured-family or rank assertion is used here. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIterateExterior
public import GeneralMultibrot.ActualPrimitiveCommonHoleCharts
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoIterateExterior
open GeneralMultibrot.ActualPrimitiveCommonHoleCharts
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualPrimitivePseudoCommonCharts
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_pseudo_common_charts {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p)
    {c:ℂ}{φ:ℂ≃ₜℂ}{A O:Set ℂ}
    (T:CycleData d p c φ A)(hφ0:φ 0=0)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOs:IsSimplyConnected O)
    (hOf:IsPreconnected Oᶜ)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O):
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let Y:=physicalDomain O K
    let X:=F⁻¹'Y
    ∃L:PhysicalHoles O K,
    ∃ (P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys Y (physicalF O K) P h)
      (R φ' θ:Fin p→ℂ→ℂ)(k:Fin p→ℝ),
      IsPreconnected Y∧EndExhaustion (U:=O) (K:=K) P h∧
      Turn (P none) (h none) 1∧(∀i,Turn (P (some i)) (h (some i)) (-1))∧
      (∀i,ExteriorPair (K i) (φ' i) (θ i))∧
      (∀i,UniversalEnd X (𝓝ˢ (K i)) (θ i) (R i) (k i))∧
      (∀i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
      IsPreconnected (⋃i,K i)ᶜ:=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let Y:=physicalDomain O K
  let X:=F⁻¹'Y
  let L:PhysicalHoles O K:=⟨hp,hOo,T.compact,hKO,fun i j h=>T.disjoint h⟩
  let Lall:PhysicalHoles (univ:Set ℂ) K:=⟨hp,isOpen_univ,T.compact,fun _=>subset_univ _,fun i j h=>T.disjoint h⟩
  have hAll:IsPreconnected (⋃i,K i)ᶜ:=by
    have he:(⋃i,K i)ᶜ=physicalDomain univ K:=by ext z;simp[physicalDomain]
    rw[he]
    exact physical_domain_preconnected Lall (convex_univ.isSimplyConnected univ_nonempty) T.connected T.full T.nontriv
  obtain ⟨ho,hb,hc,hXY,_,hNear⟩:=actual_pseudo_iterate_exterior hd T hφ0 hOo hOb
    hOs.isPathConnected.isConnected hOf hKO hPre hAll 1
  have ho':IsOpen X:=by simpa only[iterate_one] using ho
  have hb':IsBounded X:=by simpa only[iterate_one] using hb
  have hc':IsPreconnected X:=by simpa only[iterate_one] using hc
  have hXY':X⊆Y:=by simpa only[iterate_one] using hXY
  have hNear':∀i,∃ V,IsOpen V∧K i⊆V∧V\K i⊆X:=by simpa only[iterate_one] using hNear
  obtain ⟨P,h,H,R,φ',θ,k,hYc,Ex,To,Ti,E,A',B'⟩:=
    actual_common_hole_system L hOb hOs T.connected T.full T.nontriv ho' hb' hc' hXY' hNear'
  exact ⟨L,P,h,H,R,φ',θ,k,hYc,Ex,To,Ti,E,A',B',hAll⟩
end GeneralMultibrot.ActualPrimitivePseudoCommonCharts
