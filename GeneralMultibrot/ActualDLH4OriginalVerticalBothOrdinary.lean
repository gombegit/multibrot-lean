/- Complete the SAME original canonical measured vertical in both
ordinary end charts, including its two true boundary limits. The
far curve is the actual b.T of the near vertical on every original
interior parameter. No repick or independent far reference. -/
module
public import GeneralMultibrot.ActualDLH4OrdinaryBand
public import GeneralMultibrot.ActualDLH4ProperMiddle
public import GeneralMultibrot.CanonicalActualGapMarkedClass
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_original_vertical_both_ordinary {ι:Type*}{Y:Set ℂ}
    {N:ι→Filter ℂ}{Q:ι→ℂ→ℂ}{k:ι→ℝ}
    (HT:Sys Y N Q k)(b:Arc Q k)(M:MarkedFlower HT b)
    {x:ℝ}(hx:x∈Ioo 0 M.R.W):
    ∃α:ProperIdealPath (k b.e) 0 (k b.e) univ b.J,
      ∃ω:C(I,ℂ),
        (∀r∈Ioo (0:I) 1,α.path r=M.R.Φ ((x:ℂ)+(r.1:ℂ)*Complex.I))∧
        (∀r∈Ioo (0:I) 1,ω r=b.T (α.path r))∧
        (∀r∈Ioo (0:I) 1,ω r∈S (k b.f))∧(ω 1).im=0:=by
  let g:ℝ→ℂ:=fun y=>M.R.Φ ((x:ℂ)+(y:ℂ)*Complex.I)
  have hm:MapsTo g Ipar (S (k b.e)):=fun _ hy=>M.R.q.m (bx_pt hx hy)
  have hc:ContinuousOn g Ipar:=M.R.q.d.continuousOn.comp (by fun_prop) (fun _ hy=>bx_pt hx hy)
  obtain ⟨u,hu⟩:=M.R.q.start x hx
  obtain ⟨v,hv,hvL⟩:=M.R.q.fin x hx
  obtain ⟨α,hα0,hα1,hα⟩:=actual_complete_strip_path (e:=0) (f:=k b.e) hc hm hu hvL (by simp) (by simp)
  have hJ:(α.path 1).re∈b.J:=by
    rw [M.R.J_eq,hα1]
    simpa using hv
  let ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J:=
    ⟨α.path,α.interior,α.start,⟨hJ,α.finish.2⟩⟩
  obtain ⟨z,ζc,ζm,ζlo,ζhi⟩:=actual_H4_proper_marked_limits HT b ζ
  obtain ⟨w,hw,hNear⟩:=b.low HT (ζ.path 0).re
  let j:=b.T∘(actualProperPath ζ).extend
  have hjc:ContinuousOn j Ipar:=b.L.d.continuousOn.comp ζc ζm
  have hjm:MapsTo j Ipar (S (k b.f)):=b.L.m.comp ζm
  have hjlo:Tendsto j (𝓝[>] (0:ℝ)) (𝓝 ((w:ℂ)+(k b.f:ℂ)*Complex.I)):=
    (hNear.comp ζlo).mono_right nhdsWithin_le_nhds
  have hjhi:Tendsto j (𝓝[<] (1:ℝ)) (𝓝 (z:ℂ)):=ζhi.mono_right nhdsWithin_le_nhds
  obtain ⟨ω,hω0,hω1,hω⟩:=actual_complete_strip_path (e:=k b.f) (f:=0) hjc hjm hjlo hjhi (by simp) (by simp)
  refine ⟨ζ,ω.path,hα,?_,ω.interior,by rw[hω1];simp⟩
  intro t ht
  rw [show ω.path t=j (t:ℝ) from hω t ht]
  change b.T ((actualProperPath ζ).extend (t:ℝ))=b.T (ζ.path t)
  rw [Path.extend_apply _ t.2]
  rfl

end GeneralMultibrot.ActualDLRealAttachment
