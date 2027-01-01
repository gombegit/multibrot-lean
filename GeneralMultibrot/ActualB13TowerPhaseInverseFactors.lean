/- The same retained B8 full axes supply the actual two cross
phase inverse maps. Factorization uses their actual base marks
at the same physical dividing cycle. Unverified. -/
module
public import GeneralMultibrot.ActualB13B8RetainedPhaseProvider
public import GeneralMultibrot.ActualPhaseACrossBasedInverse
public import GeneralMultibrot.ActualB13AbsolutePhaseInverseFactorFull
public import GeneralMultibrot.ActualBushInversePhysicalIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_tower_retained_cross_inverse {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n t:ℕ)(i j:Fin (T.p n))
    (hRot:((finRotate (T.p n):Fin (T.p n)→Fin (T.p n))^[t]) i=j):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧G 0=0∧
      ∀z∈𝔻,(criticalIter d c)^[t] ((V.W n i).Φ (G z))=(V.W n j).Φ z:=by
  let A:=(V.full n i).data
  let A':=(V.full n j).data
  have H:=actual_phase_A_cross_phase_based_inverse hd (T.qBound n).1 (T.qBound (n+1)).1 hc (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2))
    (T.cell n) (T.cell (n+1)) (T.nest n) (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1))
    t i
  rw[hRot] at H
  let U (k:Fin (T.p n)):GeneralMultibrot.CanonicalHyperbolic.Univ (V.W n k).Ω (V.W n k).p:=
    ⟨(V.W n k).cover.diff,(V.W n k).cover.maps,(V.W n k).cover.deriv_ne,(V.W n k).cover.lift⟩
  exact H A.B A'.B A.D₂ A'.D₂ (U i) (U j) A.hp0 A'.hp0

open scoped Fin.NatCast in
theorem actual_tower_retained_phase_inverse_factors {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n)):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let I:=(V.full n i₀).data.Dyn.G
    let W₀:=V.W n i₀
    let Wᵢ:=V.W n i
    let f:=criticalIter d c
    ∃K J:ℂ→ℂ,
      DifferentiableOn ℂ K 𝔻∧MapsTo K 𝔻 𝔻∧K 0=0∧
      DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
      (∀z∈𝔻,f^[i.val] (W₀.Φ (K z))=Wᵢ.Φ z)∧
      (∀z∈𝔻,K (J z)=(I^[T.q n]) z)∧
      (∀z∈𝔻,Wᵢ.Φ (J z)=f^[i.val] (W₀.Φ ((I^[T.q n]) z)))∧
      ∀z∈𝔻,f^[T.p (n+1)-i.val] (Wᵢ.Φ (J z))=W₀.Φ z:=by
  intro i₀ I W₀ Wᵢ f
  let p:=T.p n
  have hp:0<p:=T.p_pos n
  letI : NeZero p := ⟨hp.ne'⟩
  have hIter:∀t:ℕ,∀j:Fin p,((finRotate p:Fin p→Fin p)^[t]) j=j+(t:Fin p):=by
    intro t
    induction t with
    | zero=>intro j;simp
    | succ t ih=>intro j;rw[iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  have hRot₀:((finRotate p:Fin p→Fin p)^[i.val]) i₀=i:=by
    rw[hIter]
    change (0:Fin p)+(i.val:Fin p)=i
    exact (zero_add _).trans (Fin.cast_val_eq_self i)
  have hRotᵢ:((finRotate p:Fin p→Fin p)^[p-i.val]) i=i₀:=by
    rw[hIter]
    apply Fin.ext
    rw[Fin.val_add,Fin.val_natCast]
    rw [Nat.add_mod_mod, show i.val+(p-i.val)=p by exact Nat.add_sub_of_le i.isLt.le,
      Nat.mod_self]
  obtain ⟨K,hKd,hKm,hK0,hK⟩:=actual_tower_retained_cross_inverse V n i.val i₀ i hRot₀
  obtain ⟨G,hGd,hGm,hG0,hG⟩:=actual_tower_retained_cross_inverse V n (p-i.val) i i₀ hRotᵢ
  let A:=(V.full n i₀).data
  have hBack:=actual_bush_inverse_physical_identity (show 0<d by omega)
    A.A A.B A.R A.J A.D₁ A.D₂ A.hPow A.Dyn
  let hp:GeneralMultibrot.CanonicalHyperbolic.Univ W₀.Ω W₀.p:=
    ⟨W₀.cover.diff,W₀.cover.maps,W₀.cover.deriv_ne,W₀.cover.lift⟩
  obtain ⟨hRd,hReg⟩:=actual_filled_projection_regular A.B A.D₂ hp sdiff_subset
  have hAll:=actual_absolute_phase_inverse_factor_full i.isLt.le (show 0<T.q n by have:2≤T.q n:=(T.qBound n).1;omega)
    (by simpa only[iterate_one] using (iterate_holo d c 1)) hRd hReg A.Dyn.Gdiff A.Dyn.Gmaps A.Dyn.Gzero hGd hGm hG0 hKd hKm hK0 hBack hG hK
  exact ⟨K,G∘(I^[T.q n-1]),hKd,hKm,hK0,hAll.1,hAll.2.1,hAll.2.2.1,hK,hAll.2.2.2.1,
    hAll.2.2.2.2.1,hAll.2.2.2.2.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
