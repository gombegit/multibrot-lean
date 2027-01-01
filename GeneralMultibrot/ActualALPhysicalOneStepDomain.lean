/- The actual time-one regular domain is exactly the full
polynomial preimage of the original coarse physical flower
complement. Its cap is the Green sublevel H/d, its selected
holes are the actual complete inverse components, and the
restricted physical polynomial is a genuine unramified
cover. The old periodic obstacle union is forward invariant. -/
module
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualALOneStepPhysicalHoles
public import GeneralMultibrot.CanonicalPhysicalEnds

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.UnboundedEquipotentialRiemann
noncomputable section
namespace GeneralMultibrot.ActualALPhysicalOneStepDomain
set_option maxHeartbeats 1900000

theorem actual_AL_one_step_domain {d p m:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H)
    (B:Fin p→Set ℂ)(A:Fin m→Set ℂ)
    (hp:2≤p)(hm:2≤m)
    (hB:∀i,IsCompact (B i))(hA:∀j,IsCompact (A j))
    (hBF:∀i,B i⊆filledJuliaSet d c)(hAF:∀j,A j⊆filledJuliaSet d c)
    (hBd:Pairwise (Disjoint on B))(hAd:Pairwise (Disjoint on A))
    (hC:c∈⋃i,B i)
    (hMap:MapsTo (criticalIter d c) (⋃i,B i) (⋃i,B i))
    (hAll:(criticalIter d c)⁻¹'(⋃i,B i)=⋃j,A j):
    let V:={z:ℂ|greenPotential d c z<H}
    let U:={z:ℂ|greenPotential d c z<H/(d:ℝ)}
    let Y:=physicalDomain V B
    let Z:=physicalDomain U A
    PhysicalHoles V B∧PhysicalHoles U A∧IsSimplyConnected V∧IsSimplyConnected U∧
    IsBounded V∧IsBounded U∧Z⊆Y∧c∉Y∧Z=(criticalIter d c)⁻¹'Y∧
    ∃F:MapsTo (criticalIter d c) Z Y,IsCoveringMap F.restrict∧∀z∈Z,deriv (criticalIter d c) z≠0:=by
  intro V U Y Z
  have hdR:0<(d:ℝ):=by positivity
  have hHd:0<H/(d:ℝ):=div_pos hH hdR
  obtain ⟨hVo,hVs,hVb⟩:=actual_green_sublevel_properties hd hc hH
  obtain ⟨hUo,hUs,hUb⟩:=actual_green_sublevel_properties hd hc hHd
  have hBV(i:Fin p):B i⊆V:=fun z hz=>by change greenPotential d c z<H;rw[greenPotential_zero_of_mem_filled hd (hBF i hz)];exact hH
  have hAU(i:Fin m):A i⊆U:=fun z hz=>by change greenPotential d c z<H/(d:ℝ);rw[greenPotential_zero_of_mem_filled hd (hAF i hz)];exact hHd
  have hLB:PhysicalHoles V B:=⟨hp,hVo,hB,hBV,hBd⟩
  have hLA:PhysicalHoles U A:=⟨hm,hUo,hA,hAU,hAd⟩
  have hU:(criticalIter d c)⁻¹'V=U:=by
    ext z
    change greenPotential d c (criticalIter d c z)<H↔greenPotential d c z<H/(d:ℝ)
    rw[greenPotential_step d hd,lt_div_iff₀ hdR,mul_comm]
  have hZ:Z=(criticalIter d c)⁻¹'Y:=by
    change U\⋃j,A j=(criticalIter d c)⁻¹'(V\⋃i,B i)
    rw[preimage_sdiff,hU,hAll]
  have hZY:Z⊆Y:=by
    intro z hz
    refine ⟨?_,?_⟩
    · have hu:greenPotential d c z<H/(d:ℝ):=hz.1
      exact hu.trans_le (div_le_self hH.le (by exact_mod_cast (show 1≤d by omega)))
    · intro hzB
      exact hz.2 (hAll ▸ hMap hzB)
  have hcY:c∉Y:=fun hz=>hz.2 hC
  let F:MapsTo (criticalIter d c) Z Y:=fun z hz=>show z∈(criticalIter d c)⁻¹'Y from hZ ▸ hz
  refine ⟨hLB,hLA,hVs,hUs,hVb,hUb,hZY,hcY,hZ,F,?_,?_⟩
  · have hCov:=((criticalIter_isCoveringMapOn d (by omega) c).mono (show Y⊆({c}:Set ℂ)ᶜ from fun z hz he=>hcY ((mem_singleton_iff.mp he) ▸ hz))).isCoveringMap_restrictPreimage
    exact hCov.comp_homeomorph (Homeomorph.setCongr hZ)
  · intro z hz
    have hz0:z≠0:=by
      intro he
      have hF:=F hz
      rw[he,criticalIter_zero (by omega:d>0) c] at hF
      exact hcY hF
    have hDiff:deriv (criticalIter d c) z=(d:ℂ)*z^(d-1):=by
      unfold criticalIter
      rw[deriv_add_const,(hasDerivAt_pow d z).deriv]
    rw[hDiff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz0)

end GeneralMultibrot.ActualALPhysicalOneStepDomain
