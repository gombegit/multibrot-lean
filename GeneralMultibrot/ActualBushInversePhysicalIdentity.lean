/- The based inverse in the real parent bush has exactly the
original physical polynomial inverse identity on its entire
universal disk. This identifies the first side of round transfer
with the same global F used in the child-side based inverse. -/
module
public import GeneralMultibrot.ActualPhaseAFullAccessAxesCycle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_bush_inverse_physical_identity {d q:ℕ}(hd:0<d)
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    {F:ℂ→ℂ}(R:MarkedReturn A B F d)(J:NestedInclusion A B)
    {a b:ℂ}(D₁:DiskCoordinates A.D a)(D₂:DiskCoordinates B.D b)
    (hPow:∀z∈ball (0:ℂ) 1,D₂.ψ (R.G (D₁.φ z))=z^d)
    {Z:Fin q→Set ℂ}{P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    {p:ℂ→ℂ}{a':ℂ}{m H c k:ℝ}
    (Dyn:BushMiddleDynamics d Z P h p (D₂.ψ ∘ J.G ∘ D₁.φ) a' m H c k):
    ∀u∈ball (0:ℂ) 1,F (B.Q (D₂.φ (p (Dyn.G u))))=B.Q (D₂.φ (p u)):=by
  intro u hu
  have hVpow:(Dyn.V u)^d∈ball (0:ℂ) 1:=(Dyn.Vmaps hu).1
  have hVD:Dyn.V u∈ball (0:ℂ) 1:=by
    apply mem_ball_zero_iff.2
    by_contra! h
    have H:=mem_ball_zero_iff.1 hVpow
    rw[norm_pow] at H
    exact (not_lt_of_ge (one_le_pow₀ h)) H
  have hV:=D₁.φb.mapsTo hVD
  have hG₁:D₂.ψ (J.G (D₁.φ (Dyn.V u)))=p (Dyn.G u):=(Dyn.compose _ hu).symm
  have hG₂:D₂.ψ (R.G (D₁.φ (Dyn.V u)))=p u:=(hPow _ hVD).trans (Dyn.power _ hu)
  rw[←hG₁,←hG₂,D₂.left _ (J.maps hV),D₂.left _ (R.maps hV),J.rel _ hV,R.rel _ hV]

end GeneralMultibrot.ActualNormalizedFilledEnd
