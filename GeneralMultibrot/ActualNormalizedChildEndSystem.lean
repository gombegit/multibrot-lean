/- Actual canonical annular end system for the normalized filled
parent with its true original child compacts. A common conformal
physical half-collar chart M sends the literal chosen ordinary
collars into the normalized disk; exact ring-height transfer then
gives a uniform lower height at every child, rather than assuming
a normalized width bound or equating different exterior coordinates. -/
module
public import GeneralMultibrot.ActualNormalizedFilledChildTopology
public import GeneralMultibrot.ActualFilledChildPeripheralHeight
public import GeneralMultibrot.CanonicalActualSharedInnerEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalActualSharedInnerEnds GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_normalized_child_end_system {q:ℕ}(hq:2≤q){YK K V:Set ℂ}(A:FilledEnd YK K)
    {p:ℂ}(D:DiskCoordinates A.D p)
    (T:Fin q→Set ℂ)(hTK:∀i,T i⊆K)(hTc:∀i,IsCompact (T i))
    (hTconn:∀i,IsPreconnected (T i))(hTf:∀i,IsPreconnected (T i)ᶜ)
    (hTn:∀i,(T i).Nontrivial)
    {φ θ:Fin q→ℂ→ℂ}(E:∀i,ExteriorPair (T i) (φ i) (θ i))
    {M:ℂ→ℂ}(hVb:IsBounded V)(hMd:DifferentiableOn ℂ M V)
    (hMi:InjOn M V)(hMb:MapsTo M V (ball 0 1))
    (hM:∀i,M '' T i=D.ψ '' (A.H '' T i))
    {R:ℝ}(hR:1<R)(hIn:∀i,roundInside (T i) (θ i) R⊆V)
    (hDis:Pairwise (Disjoint on fun i=>roundInside (T i) (θ i) R)):
    let Z:=fun i=>D.ψ '' (A.H '' T i)
    let U:=ball (0:ℂ) 1
    let S₀:=physicalDomain U Z
    ∃ (φ' θ':Fin q→ℂ→ℂ)(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
      (∀i,ExteriorPair (Z i) (φ' i) (θ' i))∧
      Sys S₀ (physicalF U Z) P h∧IsPreconnected S₀∧
      (∀i,UniversalEnd S₀ (𝓝ˢ (Z i)) (θ' i) (P (some i)) (h (some i)))∧
      (∀i,Real.log R/(2*π)≤h (some i))∧
      ∀t>0,∃ O∈outerF U,O∩S₀⊆P none '' S (min t (h none)):=by
  intro Z U S₀
  have hZprop(i:Fin q):IsCompact (Z i)∧IsPreconnected (Z i)∧IsPreconnected (Z i)ᶜ∧
    (Z i).Nontrivial∧Z i⊆U:=actual_normalized_filled_child_topology A D (hTK i) (hTc i) (hTconn i) (hTf i) (hTn i)
  have hZeq:∀i,M '' T i=Z i:=hM
  have hTV(i:Fin q):T i⊆V:=subset_union_left.trans (hIn i)
  have hZd:∀i j,i≠j→Disjoint (Z i) (Z j):=by
    intro i j hij
    rw[←hZeq i,←hZeq j]
    apply disjoint_left.2
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
    have he:=hMi (hTV j hy) (hTV i hx) hEq
    exact disjoint_left.1 (hDis hij) (Or.inl hx) (Or.inl (he ▸ hy))
  let Holes:PhysicalHoles U Z:=⟨hq,isOpen_ball,fun i=>(hZprop i).1,fun i=>(hZprop i).2.2.2.2,hZd⟩
  have hEx(i:Fin q):∃φ' θ',ExteriorPair (Z i) φ' θ':=
    exterior_pair_exists (hZprop i).1 (hZprop i).2.1 (hZprop i).2.2.1 (hZprop i).2.2.2.1
  choose φ' θ' E' using hEx
  obtain ⟨P,h,H,hConn,hExhaust,_,_,hAE⟩:=actual_physical_marked_inner_system Holes isBounded_ball
    ((convex_ball (0:ℂ) 1).isSimplyConnected ⟨0,mem_ball_self one_pos⟩) (fun i=>(hZprop i).2.1)
    (fun i=>(hZprop i).2.2.1) (fun i=>(hZprop i).2.2.2.1) E'
  refine ⟨φ',θ',P,h,E',H,hConn,hAE,?_,?_⟩
  · intro i
    have hFree:M '' (roundInside (T i) (θ i) R\T i)⊆S₀:=by
      rintro z ⟨x,hx,rfl⟩
      refine ⟨hMb (hIn i hx.1),?_⟩
      rintro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      rw[←hZeq j] at hj
      obtain ⟨y,hy,hEq⟩:=hj
      have he:=hMi (hTV j hy) (hIn i hx.1) hEq
      have hy':x∈T j:=he ▸ hy
      by_cases hji:j=i
      · subst j;exact hx.2 hy'
      · exact disjoint_left.1 (hDis (Ne.symm hji)) hx.1 (Or.inl hy')
    have hE':ExteriorPair (M '' T i) (φ' i) (θ' i):=(hZeq i).symm ▸ E' i
    have hA':UniversalEnd S₀ (𝓝ˢ (M '' T i)) (θ' i) (P (some i)) (h (some i)):=(hZeq i).symm ▸ hAE i
    exact actual_filled_child_peripheral_height (hTc i) (hTconn i) (hTn i).nonempty (E i)
      hVb hMd hMi hR (hIn i) (isBounded_ball.subset hMb.image_subset) hFree hE' hA'
  · intro t ht
    let s:=min t (h none)
    have hs:0<s:=lt_min ht (H.pos none)
    obtain ⟨C,hCU,hCc,hC⟩:=hExhaust.outer s hs
    exact ⟨Cᶜ,⟨C,hCU,hCc,subset_rfl⟩,fun z hz=>hC ⟨hz.2,hz.1⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
