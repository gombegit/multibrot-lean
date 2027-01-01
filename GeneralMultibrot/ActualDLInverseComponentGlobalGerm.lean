/- Actual marked preimage petal in an arbitrary ambient original
ring. Proper local polynomial covering gives the real global
low return and exact local complement saturation of the selected
inverse tree. For the finite registry, its local degree is the
literal selected regular compact fibre (bounded elsewhere by the
reduced model count), never the unrelated absolute global degree. -/
module
public import GeneralMultibrot.ActualDLExactRelativeRingCover
public import GeneralMultibrot.ActualDLSameHoleAmbientTransport
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.ActualDLThinInversePetalFamily
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualSelectedDiskCapture
namespace GeneralMultibrot.ActualDLInverseComponentGlobalGerm
set_option maxHeartbeats 1800000

/-- A literal selected full inverse component's return low germ in
arbitrary already chosen original source and target rings, without
assuming a global covering of the whole ambient annulus. The same
source collar certifies the physical map-to property for the whole
inverse tree or its chosen subtree. -/
theorem actual_inverse_component_global_germ {d t:ℕ}(hd:2≤d){c:ℂ}
    {K Q U V W E:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    (hK:IsCompact K)(hKP:IsConnected K)(hKF:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hQ:IsCompact Q)(hQP:IsConnected Q)(hQF:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hKU:K⊆U)(hQV:Q⊆V)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈Q)(hComp:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q) x)
    (A:RingCoordinates U K)(B:RingCoordinates V Q)
    {w:ℂ}(hw:w∈Q)(hwReg:w∉criticalValueSet d c t)
    (hWE:W⊆((criticalIter d c)^[t])⁻¹'E):
    let F:=(criticalIter d c)^[t]
    let e:ℕ:={z:ℂ|z∈K∧F z=w}.ncard
    0<e∧∃X:Set ℂ,IsOpen X∧K⊆X∧
      (∀z∈W\K,z∈X\K→F z∈E\Q)∧
      ∃μ:ℝ→ℝ,Continuous μ∧StrictMono μ∧Surjective μ∧(∀x,μ (x+1)=μ x+(e:ℝ))∧
      ∃L:ℂ→ℂ,∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (μ x:ℂ))∧
        (∀ᶠ z in 𝓝[S A.h] (x:ℂ),B.P (L z)=F (A.P z)):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let e:ℕ:={z:ℂ|z∈K∧F z=w}.ncard
  have hOnto:F ''K=Q:=by rw[hComp];exact actual_iterate_full_component_surj hd c hQ hQP hQF hQn t x hx
  obtain ⟨z,hz,he⟩:=hOnto.symm ▸ hw
  have hFin:{z:ℂ|z∈K∧F z=w}.Finite:=(actual_iterate_fiber_finite hd c w t).subset (fun _ hz=>hz.2)
  have hePos:0<e:=(Set.ncard_pos hFin).mpr ⟨z,hz,he⟩
  obtain ⟨I₀⟩:=actual_inverse_collar_exists hd c hQ hQP.isPreconnected hQF hQn hx hU hV (hComp ▸ hKU) hQV
  let I:InverseCollar d t c K Q U V:=hComp.symm ▸ I₀
  obtain ⟨A₀⟩:=actual_ring_coordinates_exists I.openU I.simplyU I.boundedU hK hKP.isPreconnected hKF hKn I.containsK
  obtain ⟨B₀⟩:=actual_ring_coordinates_exists I.openV I.simplyV I.boundedV hQ hQP.isPreconnected hQF hQn I.containsL
  obtain ⟨Ret⟩:=actual_inverse_collar_wave_return hd I hK hQ A₀ B₀ hePos hw hwReg rfl
  obtain ⟨Es⟩:=actual_same_hole_ambient_transport A₀ A I.subU
  obtain ⟨Et⟩:=actual_same_hole_ambient_transport B₀ B I.subV
  obtain ⟨μ,hμc,hμm,hμs,hμp,_,L,hL⟩:=actual_global_ordinary_return I.openU I.containsK A₀ A B₀ B Es Et
    Ret.Fm Ret.Fe hePos Ret.νc Ret.νm Ret.νp Ret.νL
  exact ⟨hePos,I.U,I.openU,I.containsK,actual_inverse_collar_tree_complement I hWE,μ,hμc,hμm,hμs,hμp,L,hL⟩

end GeneralMultibrot.ActualDLInverseComponentGlobalGerm
