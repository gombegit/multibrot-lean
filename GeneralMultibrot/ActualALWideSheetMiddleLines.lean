/- A selected original canonical full rectangle gives both
orientations of its single real middle vertical path. Use
the actual far-boundary chart to reverse into the genuine
second end; no new rectangle or shifted class. These lines
are tested on the SAME complete lift family for actual S4
near and far local sheet census. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALWideSheetAtlas
public import GeneralMultibrot.CanonicalActualRecProperIdealPath
public import GeneralMultibrot.CanonicalActualReverseProperEnd
public import GeneralMultibrot.CanonicalActualALClassType
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualRecProperIdealPath GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALWideSheetMiddleLines
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "Jt"=>Ioo (0:I) 1

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:FullMarkedFlower H a)
local notation "W"=>M.M.R.W
local notation "Z"=>Ioo (1:ℝ) (W-1) ×ℂ Ioo 0 1
local notation "q"=>P a.e∘M.M.R.Φ

structure MiddleLines where
  α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J
  β:ProperIdealPath (h a.f) 0 (h a.f) univ univ
  v₀:Jt→Z
  v₁:Jt→Z
  c₀:Continuous v₀
  c₁:Continuous v₁
  coord₀:∀t:Jt,(v₀ t:ℂ)=(W/2:ℝ)+((t.1:ℝ):ℂ)*Complex.I
  coord₁:∀t:Jt,(v₁ t:ℂ)=(W/2:ℝ)+((1-(t.1:ℝ):ℝ):ℂ)*Complex.I
  near:∀t:Jt,q (v₀ t)=P a.e (α.path t.1)
  far:∀t:Jt,q (v₁ t)=P a.f (β.path t.1)

theorem actual_wide_middle_lines (hw:5<W):Nonempty (MiddleLines M):=by
  let r:ℝ:=W/2
  have hr:r∈Ioo 1 (W-1):=⟨by dsimp[r];linarith,by dsimp[r];linarith⟩
  have hr':r∈Ioo 0 W:=⟨by linarith[hr.1],by linarith[hr.2]⟩
  obtain ⟨α,hα⟩:=actual_rec_leaf_proper_ideal M.M.R hr'
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  obtain ⟨v,hv⟩:=C.lim_up a.L.m α.finish.1
  have hRep:α.path 1=((α.path 1).re:ℂ)+(h a.e)*Complex.I:=by
    apply Complex.ext <;> simp[α.finish.2]
  rw[←hRep] at hv
  have hv' : Tendsto a.T (𝓝[S (h a.e)] (α.path 1)) (𝓝[S (h a.f)] (v:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,eventually_mem_nhdsWithin.mono fun _ hz=>a.L.m hz⟩
  have hFar:=hv'.comp (actual_AL_terminal_strip_limit α)
  obtain ⟨β,_,_,hβ⟩:=actual_reverse_nontrivial_proper H a α hFar
  let v₀:Jt→Z:=fun t=>⟨(r:ℂ)+((t.1:ℝ):ℂ)*Complex.I,by
    simpa [Complex.mem_reProdIm] using And.intro hr (show (t.1:ℝ)∈Ioo (0:ℝ) 1 from t.2)⟩
  let v₁:Jt→Z:=fun t=>⟨(r:ℂ)+((1-(t.1:ℝ):ℝ):ℂ)*Complex.I,by
    have h:(1-(t.1:ℝ):ℝ)∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr t.2.2,sub_lt_self _ t.2.1⟩
    simpa [Complex.mem_reProdIm] using And.intro hr h⟩
  have h0:Continuous v₀:=by
    unfold v₀
    apply Continuous.subtype_mk
    fun_prop
  have h1:Continuous v₁:=by
    unfold v₁
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨⟨α,β,v₀,v₁,h0,h1,fun _=>rfl,fun _=>rfl,?_,?_⟩⟩
  · intro t
    change P a.e (M.M.R.Φ _) = _
    rw[hα t.1 t.2]
  · intro t
    have hs:unitInterval.symm t.1∈Jt:=by
      change 0<1-(t.1:ℝ)∧1-(t.1:ℝ)<1
      exact ⟨sub_pos.mpr t.2.2,sub_lt_self _ t.2.1⟩
    rw[hβ t.1 t.2,hα _ hs]
    rfl

end GeneralMultibrot.ActualALWideSheetMiddleLines
