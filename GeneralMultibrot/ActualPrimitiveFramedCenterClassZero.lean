/- Actual compactly nested proper unicritical frame at normalized
critical value zero straightens to the actual zero Multibrot model.
No attraction, parameter tuning, or class membership assumption. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm

@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveFramedCenterClassZero
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_framed_center_critical_survives {d:ℕ}{g:ℂ→ℂ}(L:Frame d g)(hg:g 0=0):
    (0:ℂ)∈fill L:=by
  have h0U:(0:ℂ)∈L.U:=by
    rw[←L.source.φ0]
    exact L.source.φb.mapsTo (Metric.mem_ball_self one_pos)
  intro j
  rw[Function.iterate_fixed hg j]
  exact h0U

theorem actual_framed_center_straightening_zero {d:ℕ}(hd:2≤d)
    {g:ℂ→ℂ}(L:Frame d g)(hg:g 0=0):
    ∃W:Set ℂ,IsOpen W∧fill L⊆W∧W⊆L.U∧
      ∃E S:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃α u:ℂ,
        IsQCAnalytic E β∧α≠0∧(∀w:ℂ,S w=α*(E w-u))∧
        (∀z∈fill L,β.μ (L.target.ψ z)=0)∧
        ((S ∘ L.target.ψ) ''fill L=filledJuliaSet d 0)∧
        S (L.target.ψ 0)=0∧
        (∀z∈W,S (L.target.ψ (g z))=(S (L.target.ψ z))^d):=by
  have h0:=actual_framed_center_critical_survives L hg
  obtain ⟨a,ha,W,hW,hKW,hWU,E,S,β,α,u,hE,hα,hS,hZero,hFill,hMark,hConj⟩:=
    actual_framed_germ_straightening hd L h0
  have h:=hConj 0 (hKW h0)
  have hImage : S (L.target.ψ (g 0)) = S (L.target.ψ 0) :=
    congrArg (fun z => S (L.target.ψ z)) hg
  rw[hImage,hMark,criticalIter,zero_pow (by omega : d≠0),zero_add] at h
  subst a
  refine ⟨W,hW,hKW,hWU,E,S,β,α,u,hE,hα,hS,hZero,hFill,hMark,?_⟩
  intro z hz;simpa[criticalIter] using hConj z hz

end GeneralMultibrot.ActualPrimitiveFramedCenterClassZero
