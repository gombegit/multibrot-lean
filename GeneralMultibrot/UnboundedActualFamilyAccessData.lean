/- Genuine physical data for the moving-access stability theorem:
every chosen internal mark is a physical repelling boundary access,
and actual disk return evaluation is continuous through the center. -/
module
public import GeneralMultibrot.UnboundedActualFamilyBoundaryPoint
public import GeneralMultibrot.UnboundedSiblingMovingAccessSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedSiblingMovingAccess ActualBasinBlaschke FatouComponentCover
open CenterBasinChart RationalRayLanding
set_option maxHeartbeats 1800000

theorem Family.exists_access {d p q:ℕ} (hd:2≤d) (hp:0<p) (hq:0<q)
    {H:Set ℂ}(F:Family d p H)(s:H){b:ℂ} (hb:‖b‖=1)
    (hFix:(F.returnMap s)^[q] b=b):
    ∃ D:Access,D.b=b ∧ D.G=(F.returnMap s)^[q] ∧ D.ψ=(F.G s).ψ ∧
      D.physical=(criticalIter d (s:ℂ))^[p*q] ∧
      D.physical D.z=D.z ∧ 1<‖cycleMultiplier d (s:ℂ) D.z (p*q)‖ ∧
      deriv D.G D.b=(D.β:ℂ) ∧ D.z∈closure (fatouComponent d s s) ∧ D.z∉fatouComponent d s s := by
  obtain ⟨z,hz,hCl,hOut,hRep,β,L,hβ,hDer,hLA,hL0,hLD,hEq,hSign,hLand⟩:=
    F.actual_periodic_boundary_mark hd hp hq s hb hFix
  obtain ⟨B,hB⟩:=(isCompact_filledJuliaSet hd (s:ℂ)).isBounded.exists_norm_le
  let D:Access:={
    G:=(F.returnMap s)^[q]
    ψ:=(F.G s).ψ
    physical:=(criticalIter d (s:ℂ))^[p*q]
    b:=b
    z:=z
    β:=β
    L:=L
    bnorm:=hb
    fix:=hFix
    βgt:=hβ
    LA:=hLA
    L0:=hL0
    LD:=hLD
    lin:=hEq
    sign:=hSign
    holo:=(F.G s).ψholo
    bound:=⟨B,fun w hw=>hB _ (interior_subset (connectedComponentIn_subset _ _ ((F.G s).ψbij.mapsTo hw)))⟩
    semi:=F.disk_iterate_semi hd s q
    land:=hLand}
  exact ⟨D,rfl,rfl,rfl,rfl,hz,hRep,hDer,hCl,hOut⟩

theorem Family.disk_eval_continuousAt_moving {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)
    {s:H} {v:H→ℂ} (hv:ContinuousAt v s) (hvin:v s∈ball (0:ℂ) 1):
    ContinuousAt (fun t=>F.returnMap t (v t)) s:=by
  have hu:= (F.u_continuous hd).continuousAt (x:=s)
  have hμ:= (F.χ_continuous hd).continuousAt (x:=s)
  have hvo:= (F.v_continuous hd).continuousAt (x:=s)
  have hInner:=m_continuousAt hu hv (F.data s).1 (mem_ball_zero_iff.1 hvin)
  have hInN:‖m (F.u s) (v s)‖<1:=mem_ball_zero_iff.1 (m_maps (F.data s).1 hvin)
  have hY:‖F.χ s*(m (F.u s) (v s))^d‖<1:=by
    rw [norm_mul,(F.data s).2.2.1,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hInN (by omega)
  exact m_continuousAt hvo.neg (hμ.mul (hInner.pow d)) (by simpa using (F.data s).2.1) hY

theorem Family.disk_iterate_eval_continuous {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)
    (q:ℕ){v:ℂ}(hv:v∈ball (0:ℂ) 1):
    Continuous (fun s=>(F.returnMap s)^[q] v) := by
  induction q with
  | zero=>simpa using (continuous_const : Continuous (fun _ : H=>v))
  | succ q ih=>
    apply continuous_iff_continuousAt.2
    intro s
    have h:=F.disk_eval_continuousAt_moving hd (ih.continuousAt (x:=s))
      ((F.disk_maps hd s).iterate q hv)
    simpa only [iterate_succ_apply'] using h

end GeneralMultibrot.CriticalValueBlaschkeMotion
