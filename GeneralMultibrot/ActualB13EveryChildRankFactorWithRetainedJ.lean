/- The retained J may be selected by the exact rectangle/sheet
construction. No subsequent re-selection of J is needed. Actual
inverse to the entire residue, and equality by the based analytic
inverse theorem, at every absolute child. Source only. -/
module
public import GeneralMultibrot.ActualB13TowerPhaseInverseFactors
public import GeneralMultibrot.ActualB13EveryChildJointRingFactorControl
@[expose] public section
noncomputable section
open scoped Fin.NatCast
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
set_option maxHeartbeats 3300000

theorem actual_every_child_rank_factor_with_retained_J {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {J:ℂ→ℂ}(hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hJ:∀z∈𝔻,(criticalIter d c)^[T.p (n+1)-(T.child n i j).val]
      ((V.W n i).Φ (J z))=(V.W n (zeroPhase T n)).Φ z):
    let I:=(V.full n (zeroPhase T n)).data.Dyn.G
    let k:=(T.child n i j).val
    let W₀:=V.W n (zeroPhase T n)
    let Wᵢ:=V.W n i
    let f:=criticalIter d c
    ∃K:ℂ→ℂ,DifferentiableOn ℂ K 𝔻∧MapsTo K 𝔻 𝔻∧K 0=0∧
      (∀z∈𝔻,f^[k] (W₀.Φ (K z))=Wᵢ.Φ z)∧
      (∀z∈𝔻,K (J z)=(I^[T.q n]) z)∧
      ∀z∈𝔻,Wᵢ.Φ (J z)=f^[k] (W₀.Φ ((I^[T.q n]) z)):=by
  intro I k W₀ Wᵢ f
  let i₀:=zeroPhase T n
  let p:=T.p n
  have hp:0<p:=T.p_pos n
  letI : NeZero p := ⟨hp.ne'⟩
  have hIter:∀t:ℕ,∀a:Fin p,((finRotate p:Fin p→Fin p)^[t]) a=a+(t:Fin p):=by
    intro t
    induction t with
    | zero=>intro a;simp
    | succ t ih=>intro a;rw[iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  have hk:k=j.val*p+i.val:=rfl
  have hRot:((finRotate p:Fin p→Fin p)^[k]) i₀=i:=by
    rw[hIter]
    apply Fin.ext
    rw[Fin.val_add,Fin.val_natCast]
    change (0+k%p)%p=i.val
    rw[hk]
    rw[zero_add,Nat.mod_mod,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨K,hKd,hKm,hK0,hK⟩:=actual_tower_retained_cross_inverse V n k i₀ i hRot
  let A:=(V.full n i₀).data
  have hBack:=actual_bush_inverse_physical_identity (show 0<d by omega)
    A.A A.B A.R A.J A.D₁ A.D₂ A.hPow A.Dyn
  let hp₀:GeneralMultibrot.CanonicalHyperbolic.Univ W₀.Ω W₀.p:=
    ⟨W₀.cover.diff,W₀.cover.maps,W₀.cover.deriv_ne,W₀.cover.lift⟩
  obtain ⟨hRd,hReg⟩:=actual_filled_projection_regular A.B A.D₂ hp₀ sdiff_subset
  have hFull:=actual_physical_inverse_iterate (F:=f^[p]) (R:=W₀.Φ)
    A.Dyn.Gdiff A.Dyn.Gmaps A.Dyn.Gzero hBack (T.q n)
  have hP:p*T.q n=T.p (n+1):=rfl
  have hklt:k<T.p (n+1):=(T.child n i j).isLt
  have hSum:k+(T.p (n+1)-k)=p*T.q n:=by omega
  have hFull':∀z∈𝔻,f^[k+(T.p (n+1)-k)] (W₀.Φ ((I^[T.q n]) z))=W₀.Φ z:=by
    intro z hz
    rw[hSum,iterate_mul]
    exact hFull.2.2.2 _ hz
  have hEq:=actual_based_inverse_factor (a:=k) (b:=T.p (n+1)-k)
    (by simpa only[iterate_one] using iterate_holo d c 1) hRd hRd hReg
    hFull.1 hFull.2.1 hFull.2.2.1 hJd hJm hJ0 hKd hKm hK0 hFull' hJ hK
  refine ⟨K,hKd,hKm,hK0,hK,fun z hz=>(hEq hz).symm,?_⟩
  intro z hz
  exact (hK _ (hJm hz)).symm.trans (congrArg (fun w=>f^[k] (W₀.Φ w)) (hEq hz).symm)

end GeneralMultibrot.ActualNormalizedFilledEnd
