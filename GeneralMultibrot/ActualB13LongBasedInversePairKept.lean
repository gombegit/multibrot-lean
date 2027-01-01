/- SOURCE ONLY. Arbitrary positive count on the SAME retained parent return;
actual child inverse uses the literal child phase, not its parent residue. -/
/- The same retained B8 full axes supply the actual two cross
phase inverse maps. Factorization uses their actual base marks
at the same physical dividing cycle. Unverified. -/
module
public import GeneralMultibrot.ActualB13TowerPhaseInverseFactors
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
open scoped Fin.NatCast
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_tower_retained_phase_inverse_factors_at_count_kept {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))
    (r:ℕ)(hr:0<r):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let I:=(V.full n i₀).data.Dyn.G
    let W₀:=V.W n i₀
    let Wᵢ:=V.W n i
    let f:=criticalIter d c
    ∃K J Sshort:ℂ→ℂ,
      DifferentiableOn ℂ K 𝔻∧MapsTo K 𝔻 𝔻∧K 0=0∧
      DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
      DifferentiableOn ℂ Sshort 𝔻∧MapsTo Sshort 𝔻 𝔻∧Sshort 0=0∧
      J=Sshort∘(I^[r-1])∧
      (∀z∈𝔻,f^[T.p n-i.val] (Wᵢ.Φ (Sshort z))=W₀.Φ z)∧
      (∀z∈𝔻,f^[i.val] (W₀.Φ (K z))=Wᵢ.Φ z)∧
      (∀z∈𝔻,K (J z)=(I^[r]) z)∧
      (∀z∈𝔻,Wᵢ.Φ (J z)=f^[i.val] (W₀.Φ ((I^[r]) z)))∧
      ∀z∈𝔻,f^[T.p n*r-i.val] (Wᵢ.Φ (J z))=W₀.Φ z:=by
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
  have hAll:=actual_absolute_phase_inverse_factor_full i.isLt.le hr
    (by simpa only[iterate_one] using (iterate_holo d c 1)) hRd hReg A.Dyn.Gdiff A.Dyn.Gmaps A.Dyn.Gzero hGd hGm hG0 hKd hKm hK0 hBack hG hK
  exact ⟨K,G∘(I^[r-1]),G,hKd,hKm,hK0,hAll.1,hAll.2.1,hAll.2.2.1,hGd,hGm,hG0,rfl,hG,hK,hAll.2.2.2.1,
    hAll.2.2.2.2.1,hAll.2.2.2.2.2⟩


/-- For k = jp+i, the retained parent inverse must run q-j full
parent backward steps (including the closing q when k=0), followed
by the i-forward factor. The child inverse is taken for the very
same physical exponent. This is before any integer calibration. -/
theorem actual_B13_retained_long_based_inverse_pair_kept {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let k:=T.child n i j
    let k₀:Fin (T.p (n+1)):=⟨0,T.p_pos (n+1)⟩
    let I:=(V.full n i₀).data.Dyn.G
    let f:=criticalIter d c
    let t:=T.p (n+1)-k.val
    ∃J J' Sshort:ℂ→ℂ,
      DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
      DifferentiableOn ℂ J' 𝔻∧MapsTo J' 𝔻 𝔻∧J' 0=0∧
      DifferentiableOn ℂ Sshort 𝔻∧MapsTo Sshort 𝔻 𝔻∧Sshort 0=0∧
      J=Sshort∘(I^[T.q n-j.val-1])∧
      (∀z∈𝔻,f^[T.p n-i.val] ((V.W n i).Φ (Sshort z))=(V.W n i₀).Φ z)∧
      (∀z∈𝔻,(V.W n i).Φ (J z)=f^[i.val] ((V.W n i₀).Φ ((I^[T.q n-j.val]) z)))∧
      (∀z∈𝔻,f^[t] ((V.W n i).Φ (J z))=(V.W n i₀).Φ z)∧
      ∀z∈𝔻,f^[t] ((V.W (n+1) k).Φ (J' z))=(V.W (n+1) k₀).Φ z:=by
  intro i₀ k k₀ I f t
  let r:=T.q n-j.val
  have hr:0<r:=by dsimp[r];omega
  obtain ⟨K,J,Sshort,_,_,_,hJd,hJm,hJ0,hSd,hSm,hS0,hJS,hS,_,_,hForward,hReturn⟩:=
    actual_tower_retained_phase_inverse_factors_at_count_kept V n i r hr
  have hper:T.p (n+1)=T.p n*T.q n:=rfl
  have hk:k.val=j.val*T.p n+i.val:=rfl
  have hSum:T.p n*T.q n=T.p n*r+j.val*T.p n:=by
    calc
      T.p n*T.q n=T.q n*T.p n:=Nat.mul_comm _ _
      _=(r+j.val)*T.p n:=by rw[show r+j.val=T.q n by dsimp[r];omega]
      _=T.p n*r+j.val*T.p n:=by rw[Nat.add_mul,Nat.mul_comm r]
  have hTime:t=T.p n*r-i.val:=by dsimp[t];rw[hk,hper,hSum];omega
  let P:=T.p (n+1)
  have hp:0<P:=T.p_pos _
  letI : NeZero P := ⟨hp.ne'⟩
  have hIter:∀s:ℕ,∀u:Fin P,((finRotate P:Fin P→Fin P)^[s]) u=u+(s:Fin P):=by
    intro s
    induction s with
    |zero=>intro u;simp
    |succ s ih=>intro u;rw[iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  have hRot:((finRotate P:Fin P→Fin P)^[t]) k=k₀:=by
    rw[hIter]
    apply Fin.ext
    rw[Fin.val_add,Fin.val_natCast]
    rw [Nat.add_mod_mod, show k.val+t=P from Nat.add_sub_of_le k.isLt.le, Nat.mod_self]
  obtain ⟨J',hJ'd,hJ'm,hJ'0,hJ'⟩:=actual_tower_retained_cross_inverse V (n+1) t k k₀ hRot
  refine ⟨J,J',Sshort,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hSd,hSm,hS0,hJS,hS,?_,?_,hJ'⟩
  · exact hForward
  · rw[hTime]
    exact hReturn

end GeneralMultibrot.ActualNormalizedFilledEnd
