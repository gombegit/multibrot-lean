/- SOURCE ONLY. At the actual chosen ordinary-strip junction,
evaluate the actual retained pin germ on the very same F z.
This is the direct use of the absolute ray-germ origin X.shift.
It is never identified with the ordinary transport origin k. -/
module
public import GeneralMultibrot.ActualB13PinRetainedCrossClass
public import GeneralMultibrot.ActualB13RetainedLocalStripsLiteral
public import GeneralMultibrot.ActualPhaseAB10PostcriticalClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_pinned_ordinary_strip_absolute_ray_germ
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
        X.cross.G n i j u∘(Q n i).childLift j):
    ∀n i j u,∀z∈S θ,(Q (n+1) (T.child n i j)).oldLift u z=
      ((V.full (n+1) (T.child n i j)).data.outer.l u)
        ((X.link n i j).ξ (F n i j z+(X.shift n i j u:ℂ))):=by
  intro n i j u z hz
  rw[hOld n i j u,hChild n i j]
  change X.cross.G n i j u (((V.W n i).g j).T' (F n i j z))=_
  exact X.germ n i j u _ (hFm n i j hz)

/-- Relative class comparison with exactly the already chosen
ordinary old/child lifts. The second path starts at the literal
next oldLift, not a separately chosen lift of the same physical
endpoint. All paths lie in the displayed true disks. -/
theorem actual_pinned_ordinary_strip_cross_class
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Q:∀n i,LocalStrips T n i θ Cref)
    (hΦ:∀n i,(Q n i).Φ=(V.W n i).Φ)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
        X.cross.G n i j u∘(Q n i).childLift j)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1)))
    {a z w:ℂ}{g h r:ℝ→ℂ}
    (hg:Pth 𝔻 a ((Q n i).childLift j z) g)
    (hh:Pth 𝔻 ((Q (n+1) (T.child n i j)).oldLift u z) w h)
    (hr:Pth 𝔻 (X.cross.G n i j u a) w r):
    SameClass (postcritical d c)ᶜ
      (GeneralMultibrot.UnboundedNoWinding.cat
        ((Q n i).Φ∘g) ((Q (n+1) (T.child n i j)).Φ∘h))
      ((Q (n+1) (T.child n i j)).Φ∘r):=by
  have hh':Pth 𝔻 (X.cross.G n i j u ((Q n i).childLift j z)) w h:=by
    rw[hOld n i j u] at hh
    exact hh
  have H:=actual_retained_cross_step_class_for_chosen_X X n i j u hg hh' hr
  have hMaps:MapsTo (Q (n+1) (T.child n i j)).Φ 𝔻 (positivePostcritical d c)ᶜ:=by
    rw[hΦ (n+1) (T.child n i j)]
    exact actual_B8_projection_avoids_full_positive_orbit hc (V.W (n+1) (T.child n i j))
  rw[←hΦ n i,←hΦ (n+1) (T.child n i j)] at H
  have hEnd:join ((Q n i).Φ∘g) ((Q (n+1) (T.child n i j)).Φ∘h) 1
      ∈(positivePostcritical d c)ᶜ:=by
    rw[join_one]
    exact hMaps (hh.2.1 oI)
  exact actual_landed_class_is_B10_same_class H hEnd

/-- One choice of Xp and one choice of ordinary local strips,
kept simultaneously with both origin identities. Thus later
class comparison can refer to the exact chosen absolute marks. -/
theorem actual_B13_pinned_ordinary_strip_tower
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hB:0<B)(hm:0<m)(hH:0<H)(hC:0≤C)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃Cpin θ Cref:ℝ,0≤Cpin∧0<θ∧0≤Cref∧
      ∃Xp:RetainedB8Cross V Hlink C' Cpin,
      ∃Q:∀n i,LocalStrips T n i θ Cref,
      ∃L:∀n,Fin (T.p n)→ℂ→ℂ,
      ∃F:∀n i,Fin (T.q n)→ℂ→ℂ,
      ∃k:∀n i,Fin (T.q n)→ℤ,
      Xp.link=X.link∧Xp.cross.τ=X.cross.τ∧
      (∀n i,(Q n i).Φ=(V.W n i).Φ)∧
      (∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)∧
      (∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))∧
      (∀n i j,∀z∈S θ,(Xp.cross.τ n i j).T (F n i j z)=L (n+1) (T.child n i j) (z+(k n i j:ℂ)))∧
      (∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
        Xp.cross.G n i j u∘(Q n i).childLift j)∧
      (∀n i j u,∀z∈S θ,(Q (n+1) (T.child n i j)).oldLift u z=
        ((V.full (n+1) (T.child n i j)).data.outer.l u)
          ((Xp.link n i j).ξ (F n i j z+(Xp.shift n i j u:ℂ)))):=by
  obtain ⟨Cp,hCp,Xp,hLink,hτ⟩:=actual_B13_pin_cross_tower X hm hH hC
  obtain ⟨θ,Cr,hθ,hCr,Q,L,F,k,hΦ,hChild,hFm,hTransport,hOld⟩:=
    actual_tower_local_strips_retaining_cross T hB hc hm hH hC hCp hLs0 hLs V.W Xp.cross
  exact ⟨Cp,θ,Cr,hCp,hθ,hCr,Xp,Q,L,F,k,hLink,hτ,hΦ,hChild,hFm,hTransport,hOld,
    actual_pinned_ordinary_strip_absolute_ray_germ Xp Q F hChild hFm hOld⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
