/- Uniform quantitative normalization of one actual filled
parent and all its physical children. The original ordinary
child collars sit in one genuine half-funnel, hence their
normalization is conformal on the whole prescribed physical
reservoir. The fixed divider's ordinary-coordinate gap is
transported quantitatively, not identified with an unrelated
normalized exterior coordinate. -/
module
public import GeneralMultibrot.ActualFilledRelativeDiameter
public import GeneralMultibrot.ActualNormalizedChildEndSystem
public import GeneralMultibrot.ActualNormalizedAnchorOrdinaryGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_filled_pair_normalized_sizes {q:ℕ}(hq:2≤q)
    {B₀ H y L δ₀ R:ℝ}(hB₀:0<B₀)(hy:0<y)(hL0:0≤L)(hδ₀:0<δ₀)(hR:1<R)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃ δ r m ρ:ℝ,0<δ∧0<r∧r<1∧0<m∧1<ρ∧∀{Y K:Set ℂ}(A:FilledEnd Y K)
      {ι:Type}{F:ι→Filter ℂ}{P₀:ι→ℂ→ℂ}{h₀:ι→ℝ}
      (S₀:Sys Y F P₀ h₀)(i:ι)(hP:P₀ i=A.P)(hh:h₀ i=A.h)
      (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
      (hYK:Y⊆Kᶜ)(hyh:y<A.h/2)(hW:A.h⁻¹≤B₀)(hH:A.h≤H)
      {b:ℂ}(hb:b∈K)(D:DiskCoordinates A.D (A.H b))
      (T:Fin q→Set ℂ)(hTK:∀j,T j⊆K)(hTc:∀j,IsCompact (T j))
      (hTconn:∀j,IsPreconnected (T j))(hTf:∀j,IsPreconnected (T j)ᶜ)(hTn:∀j,(T j).Nontrivial)
      (hDia:∀j,δ₀*Metric.diam K≤Metric.diam (T j))
      {φ θ:Fin q→ℂ→ℂ}(E:∀j,ExteriorPair (T j) (φ j) (θ j))
      (hIn:∀j,roundInside (T j) (θ j) R⊆K∪A.P '' S y)
      (hDis:Pairwise (Disjoint on fun j=>roundInside (T j) (θ j) R))
      {a:ℂ}(ha:a∈K)(haOff:∀j,a∉roundInside (T j) (θ j) R),
      let Z:=fun j=>D.ψ '' (A.H '' T j)
      let U:=ball (0:ℂ) 1
      let X:=physicalDomain U Z
      let α:=D.ψ (A.H a)
      ∃ (φ' θ':Fin q→ℂ→ℂ)(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
        (∀j,ExteriorPair (Z j) (φ' j) (θ' j))∧
        Sys X (physicalF U Z) P h∧IsPreconnected X∧
        (∀j,UniversalEnd X (𝓝ˢ (Z j)) (θ' j) (P (some j)) (h (some j)))∧
        (∀j,m≤h (some j))∧
        (∀t>0,∃ O∈outerF U,O∩X⊆P none '' S (min t (h none)))∧
        (∀j,Z j⊆closedBall (0:ℂ) r∧δ≤Metric.diam (Z j))∧
        ‖α‖≤r∧(∀j,ρ≤‖θ' j α‖):=by
  let r:=1/(1+Real.exp (-(2*π*(16*L^2*B₀)+1)))
  let m:=Real.log R/(2*π)
  let ρ:=1+Real.exp (-(2*π*(16*L^2/m)+1))
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r<1:=by
    dsimp[r];apply (div_lt_iff₀ (by positivity)).2
    simp only[one_mul];linarith [Real.exp_pos (-(2*π*(16*L^2*B₀)+1))]
  have hm:0<m:=div_pos (Real.log_pos hR) (by positivity)
  have hρ:1<ρ:=by dsimp[ρ];linarith [Real.exp_pos (-(2*π*(16*L^2/m)+1))]
  obtain ⟨δ,hδ,hδB⟩:=actual_filled_relative_diameter (H:=H) hB₀ hy hL0 hδ₀ hL
  refine ⟨δ,r,m,ρ,hδ,hr,hr1,hm,hρ,?_⟩
  intro Y K A ι F P₀ h₀ S₀ i hP hh hK hKc hKf hKn hYK hyh hW hH b hb D T hTK hTc hTconn hTf hTn
    hDia φ θ E hIn hDis a ha haOff Z U X α
  have hbC:A.H b∈A.C:=A.HC ▸ mem_image_of_mem _ hb
  obtain ⟨C,hCh,hCc,hCconn,hCn,hCD,hC0⟩:=actual_normalized_filled_end A hKc hKn hbC D
  have hCap:=actual_normalized_filled_cap_size hCc hCconn hCn hCD hC0 C hB₀
    (hCh.symm ▸ hW) (hCh.symm ▸ hH) hL0 hL
  have hZr:∀j,Z j⊆closedBall (0:ℂ) r:=fun j=>
    ((image_mono ((image_mono (hTK j)).trans A.HC.le))).trans hCap.2
  have hδT:∀j,δ≤Metric.diam (Z j):=fun j=>hδB A S₀ i hP hh hK hKc hKf hKn hYK hyh hW hH hb D
    (hTc j) (hTK j) (hDia j)
  have hαcap:α∈D.ψ '' A.C:=mem_image_of_mem _ (A.HC ▸ mem_image_of_mem _ ha)
  have hαr:‖α‖≤r:=mem_closedBall_zero_iff.1 (hCap.2 hαcap)
  let V:=K∪A.P '' S y
  obtain ⟨hDo,hVJ,hDD,hQb,M₀,hM₀d,hM₀b,hLinv,hRinv,hAgree⟩:=
    actual_filled_half_projection A S₀ i hP hh hK hKc hKn.nonempty hYK hy hyh
  let M:=D.ψ∘M₀
  have hMd:DifferentiableOn ℂ M V:=D.ψd.comp hM₀d (hM₀b.mapsTo.mono_right hDD)
  have hMi:InjOn M V:=D.ψb.injOn.comp hM₀b.injOn (hM₀b.mapsTo.mono_right hDD)
  have hMb:MapsTo M V U:=D.ψb.mapsTo.comp (hM₀b.mapsTo.mono_right hDD)
  have hM:∀j,M '' T j=Z j:=by
    intro j
    change (D.ψ ∘ M₀) '' T j=D.ψ '' (A.H '' T j)
    rw[image_image]
    exact image_congr (fun z hz=>congrArg D.ψ (hAgree (hTK j hz)))
  have hMα:M a=α:=congrArg D.ψ (hAgree ha)
  obtain ⟨φ',θ',P,h,E',A',hConn,AE',hMmin,hOnto⟩:=
    actual_normalized_child_end_system hq A D T hTK hTc hTconn hTf hTn E hVJ.isBounded hMd hMi hMb hM hR hIn hDis
  refine ⟨φ',θ',P,h,E',A',hConn,AE',hMmin,hOnto,fun j=>⟨hZr j,hδT j⟩,hαr,?_⟩
  intro j
  have hE':ExteriorPair (M '' T j) (φ' j) (θ' j):=(hM j).symm ▸ E' j
  have Hgap:=actual_normalized_anchor_ordinary_gap (hTc j) (hTconn j) (hTn j) (E j)
    hVJ.isBounded hMd hMi (isBounded_ball.subset hMb.image_subset) hR hL0 hL (hIn j) hE'
    (show a∈V from Or.inl ha) (haOff j)
  rw[hMα] at Hgap
  exact Hgap

end GeneralMultibrot.ActualNormalizedFilledEnd
