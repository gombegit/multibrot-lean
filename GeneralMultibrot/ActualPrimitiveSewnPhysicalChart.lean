/- Literal physical hybrid chart of a single actual sewn normalized
return. The same principal S is retained, not reselected. This is the
pointwise adapter needed by the common-room sequence theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
public import GeneralMultibrot.ActualGRPhysicalGlobalHybrid
public import GeneralMultibrot.ActualGRFixedChartMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.QCPowerInvariantHolomorphy
open GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence GeneralMultibrot.ActualGRPhysicalGlobalHybrid
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.ActualPrimitiveSewnPhysicalChart
set_option maxHeartbeats 3000000

structure PhysicalChart {d p:ℕ}{c:ℂ}(R:MarkedReturnData d p c)(a:ℂ)(S:ℂ≃ₜℂ)(ψ:ℂ→ℂ) where
  parameter:a∈multibrotSet d
  J:ℂ≃ₜℂ
  bJ:BeltramiCoeff
  qc:IsQCAnalytic J bJ
  zero:J 0=0
  fill:J '' littleFill R.L=filledJuliaSet d a
  conjugate:∀z∈R.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z)
  room:J.symm ''closedBall (0:ℂ) 8⊆R.L.U
  literal:EqOn J (S∘ψ) R.L.V
  hybrid:∀ᵐ z∂volume,z∈littleFill R.L→DifferentiableAt ℂ J z

theorem actual_sewn_physical_chart {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(R:MarkedReturnData d p c){Vref:Set ℂ}
    (D:DiskCoordinates Vref (orbitPoint d c 0 p))
    {m:ℂ→ℂ}{s ρ k t:ℝ}{ω «λ» α:ℂ}(hs:s∈Ioo (0:ℝ) 1)(ht:t∈Ioo (s^d) 1)
    (hρ:ρ<s^d)(hω:‖ω‖=1)(hα:α≠0)
    (hm:MapsTo m (ball (0:ℂ) 1) (ball 0 ρ))
    (hU:R.L.U=(D.φ∘m) ''ball 0 1)(hV:R.L.V=D.φ ''ball 0 (s^d))
    (hm0:D.φ (m 0)=0)
    (hPow:∀w∈closedBall (0:ℂ) 1,orbitPoint d c (D.φ (m w)) p=D.φ (ω*((s:ℂ)*w)^d))
    (Q:SewnFor d m s ρ k ω «λ» α)
    {T:ℂ≃ₜℂ}{bT:BeltramiCoeff}(hT:IsQCAnalytic T bT)
    (hTform:∀z∈closedBall (0:ℂ) t,T z=D.φ z):
    Nonempty (PhysicalChart R Q.D.c Q.D.S D.ψ) ∧ EqOn T.symm D.ψ R.L.V:=by
  have hMap:MapsTo m (ball (0:ℂ) 1) (ball 0 (s^d)):=(hm.mono_right (ball_subset_ball hρ.le))
  have hForm(z:ℂ):Q.D.S z=α*(Q.D.E z-Q.D.E (m 0)):=by rw[Q.D.form,Q.anchor]
  have hZero:Q.D.S (m 0)=0:=by rw[hForm,sub_self,mul_zero]
  obtain ⟨ha,J,bJ,hJ,hJK,hJ0,hFill,hConj,hRoom,hStay,hLit,hAE⟩:=
    actual_global_hybrid_chart_from_sewn hd hp R.L R.zero D hs ht hMap hU hV hm0 hω hPow
      Q.D.princ.isQCAnalytic hT hTform hα hForm hZero Q.inside Q.D.conjugate Q.D.tower.stay Q.collar
  have hsD:s^d<1:=pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0)
  have hInv:EqOn T.symm D.ψ R.L.V:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hV ▸ hz
    have hwD:=ball_subset_ball hsD.le hw
    have hwT:=closedBall_subset_closedBall ht.1.le (ball_subset_closedBall hw)
    rw[D.right w hwD,←hTform w hwT,T.symm_apply_apply]
  exact ⟨⟨⟨ha,J,bJ,hJ,hJ0,hFill,hConj,hRoom,hLit,hAE⟩⟩,hInv⟩

end GeneralMultibrot.ActualPrimitiveSewnPhysicalChart
