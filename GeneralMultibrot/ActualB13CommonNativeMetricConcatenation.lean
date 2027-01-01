/- Source-only. A relabeled shifted native chain supplies the
literal physical τ for a single B10 block, with its uniform
universal lifted-distance bound. The exact projection endpoints
are proved using ordinary period only; the internal classes
retain the full shifted lifts. -/
module
public import GeneralMultibrot.ActualB13CommonNativePrescribedMetricPiece
public import GeneralMultibrot.ActualPhaseAB10PrescribedFinitePaths
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal (add_mem)
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 5000000

theorem actual_native_metric_concatenation
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B θ Cref:ℝ}
    {T:Tower hd c b B}
    (n l:ℕ)(v:Fin (T.p (n+l)))(hl:0<l)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (j u:∀t,Fin (T.q (n+t)))
    (hj:∀t,T.child (n+t) (T.residue n l v t) (j t)=T.residue n l v (t+1))
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)(k:ℕ→ℤ)
    (τ:ℕ→ℝ→ℂ){O:Set ℂ}{Lb:ℝ}:
    let W:=fun t=>Q (n+t) (T.residue n l v t)
    let a:=fun t=>(W t).oldLift (u t) ((h t:ℂ)*I+k t)
    let b:=fun t=>(W t).childLift (j t) ((h (t+1):ℂ)*I)
    let z:=fun t=>ordinaryPx (T.φ (n+t) (T.residue n l v t)) ((h t:ℂ)*I)
    let Γ:=concatenate (z 0) (fun t=>(W t).Φ∘τ t) l
    (∀t<l,Pth 𝔻 (a t) (b t) (τ t)∧Bp O Lb ((W t).Φ∘τ t))→
      Pth O (z 0) (z l) Γ∧Bp O ((l:ℝ)*Lb) Γ:=by
  intro W a b z Γ hτ
  have hhS:∀t,((h t:ℂ)*I)∈S θ:=by intro t;simpa[S] using hh t
  have hStart:∀t<l,(W t).Φ (τ t 0)=z t:=by
    intro t ht
    rw[(hτ t ht).1.2.2.1]
    exact ((W t).oldProject (u t) _ (add_mem (hhS t) (k t))).trans (ordinaryPx_add_int _ _ _)
  have hEnd:∀t<l,(W t).Φ (τ t 1)=z (t+1):=by
    intro t ht
    rw[(hτ t ht).1.2.2.2]
    have H:=(W t).childProject (j t) _ (hhS (t+1))
    rwa[hj t] at H
  have hPath:∀t<l,Pth O (z t) (z (t+1)) ((W t).Φ∘τ t)∧Bp O Lb ((W t).Φ∘τ t):=
    fun t ht=>⟨⟨(hτ t ht).2.1,(hτ t ht).2.2.1,hStart t ht,hEnd t ht⟩,(hτ t ht).2⟩
  have hz:z 0∈O:=hStart 0 hl ▸ (hτ 0 hl).2.2.1 zero_mem
  exact concatenate_bounded hz hPath l le_rfl

end GeneralMultibrot.ActualNormalizedFilledEnd
