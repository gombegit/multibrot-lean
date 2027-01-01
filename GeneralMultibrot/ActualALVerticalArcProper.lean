/- Pin an already fixed genuine complete proper vertical
to its true outer end and obtain the exact nontrivial Arc.
Any other proper vertical in the same near strip with
the same exact upper ideal coordinate belongs to that
SAME Arc; its lower mark can be a different real mark.
Recovered source awaiting kernel checking. -/
module
public import GeneralMultibrot.ActualALPinVerticalFar
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2100000

theorem actual_AL_vertical_arc_of_proper {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){Y:Set ℂ}(hY:IsOpen Y)(hYU:Y⊆{z:ℂ|greenPotential d c z<H})
    {ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(S₀:Sys Y N P h){i out:ι}(he:i≠out)
    (O:OuterGreenMark hd c H (P out) (h out))
    {J K:Set ℝ}(α:ProperIdealPath (h i) 0 (h i) J K){p q:ℂ}(γ:Path p q)
    (hq:greenPotential d c q=H)(hγ:∀t∈Ioo (0:I) 1,γ t=P i (α.path t)):
    ∃D:Arc P h,D.e=i∧D.f=out∧
      ∃β:ProperIdealPath (h D.e) 0 (h D.e) univ D.J,
        (∀t:I,β.path t=α.path t)∧
        ∀(J' K':Set ℝ)(τ:ProperIdealPath (h i) 0 (h i) J' K'),τ.path 1=α.path 1→
          ∃τ':ProperIdealPath (h D.e) 0 (h D.e) univ D.J,∀t:I,τ'.path t=τ.path t:=by
  obtain ⟨T,T',L,y,hFar,_⟩:=actual_AL_pin_completed_vertical_far hd hc hH hY hYU S₀ he O α γ hq hγ
  rcases S₀.dich L with hn|⟨he',_,_⟩
  · let D:Arc P h:=⟨i,out,T,T',L,hn⟩
    obtain ⟨r,_,_,hrJ,hInv,_⟩:=actual_far_boundary_both S₀ D
    have hR:α.path 1=(r y:ℂ)+(h i:ℂ)*Complex.I:=actual_proper_far_coordinate_eq (a:=D) hInv α hFar
    have hJ:(α.path 1).re∈D.J:=by rw [hR];simpa using hrJ (mem_univ y)
    let β:ProperIdealPath (h D.e) 0 (h D.e) univ D.J:=
      ⟨α.path,α.interior,⟨mem_univ _,α.start.2⟩,⟨hJ,α.finish.2⟩⟩
    refine ⟨D,rfl,rfl,β,fun _=>rfl,?_⟩
    intro J' K' τ hτ
    let τ':ProperIdealPath (h D.e) 0 (h D.e) univ D.J:=
      ⟨τ.path,τ.interior,⟨mem_univ _,τ.start.2⟩,⟨hτ.symm ▸ hJ,τ.finish.2⟩⟩
    exact ⟨τ',fun _=>rfl⟩
  · exact False.elim (he he')

end GeneralMultibrot.ActualALMeasuredSelection
