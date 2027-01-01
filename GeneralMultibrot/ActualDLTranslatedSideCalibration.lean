/-
Calibrate every integer translate of a real marked source side
from its one base representative. The literal nested inclusion
is degree one and the genuine return is degree D. The shifted
backward transition mark is uniquely b₀(x)+n, hence the target
side index is unchanged and only its true deck translate changes.
-/
module
public import GeneralMultibrot.ActualDLStandardGlobalCalibration
public import GeneralMultibrot.ActualDLNestedRingLift

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000

/-- True monotone boundary return has its exact integer deck law. -/
lemma actual_real_return_integer_period {ν:ℝ→ℝ}{D:ℕ}
    (hp:∀x,ν (x+1)=ν x+(D:ℝ)):∀x:ℝ,∀n:ℤ,ν (x+n)=ν x+(n:ℝ)*(D:ℝ):=by
  intro x n
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have he:=hp (x+(n:ℝ))
    push_cast at ih ⊢
    rw [show x+((n:ℝ)+1)=(x+(n:ℝ))+1 by ring,he,ih]
    ring
  | pred n ih=>
    have he:=hp (x+(-(n:ℝ)-1))
    push_cast at ih ⊢
    rw [show x+(-(n:ℝ)-1)+1=x+(-(n:ℝ)) by ring,ih] at he
    linarith

/-- Exact shift of a true backward real mark. This uses the
actual full source-side inverse lower limit and the degree-one
deck law, not a chosen independent normalization. -/
theorem actual_shifted_backward_mark_eq {h k:ℝ}{J:ℂ→ℂ}
    (hh:0<h)(hk:0<k)(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (Jp:∀z∈S k,J (z+1)=J z+1)
    {x b b':ℝ}(n:ℤ)
    (hInv:Tendsto (invFunOn J (S k)) (𝓝[S h] (x:ℂ)) (𝓝 (b:ℂ)))
    (hBack:Tendsto J (𝓝[S k] ((b':ℝ):ℂ)) (𝓝 ((x+(n:ℝ):ℝ):ℂ))):
    b'=b+n:=by
  let z:ℝ:=b'-(n:ℝ)
  let T:ℂ→ℂ:=fun w=>w+(n:ℂ)
  have hTc:Continuous T:=continuous_id.add continuous_const
  have hT:Tendsto T (𝓝[S k] (z:ℂ)) (𝓝[S k] (b':ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono (fun w hw=>CanonicalIdeal.add_mem hw n)⟩
    have he:T (z:ℂ)=(b':ℂ):=by dsimp [T,z];push_cast;ring
    rw [←he]
    exact hTc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hJ:= (hBack.comp hT).sub_const (n:ℂ)
  have hEq:(fun w=>J (T w)-(n:ℂ))=ᶠ[𝓝[S k] (z:ℂ)] J:=by
    filter_upwards [self_mem_nhdsWithin] with w hw
    change J (w+(n:ℂ))-(n:ℂ)=J w
    rw [actual_nested_lift_period_int Jp w hw n,add_sub_cancel_right]
  have hJ':Tendsto J (𝓝[S k] (z:ℂ)) (𝓝 (x:ℂ)):=by
    have hL:=hJ.congr' hEq
    simpa using hL
  have h:=actual_free_side_backward_mark_unique hh hk Jm Ji hInv hJ'
  dsimp [z] at h
  linarith

/-- For every actual integer shifted side and every genuine
backward-mark transition selection, the one base calibration
automatically supplies the target side and exact deck shift. -/
theorem actual_standard_calibration_all_translates
    {h k:ℝ}{J:ℂ→ℂ}(hh:0<h)(hk:0<k)
    (Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))(Jp:∀z∈S k,J (z+1)=J z+1)
    {ν:ℝ→ℝ}{D:ℕ}(νp:∀x,ν (x+1)=ν x+(D:ℝ))
    {m N:ℕ}(r:ℕ→ℝ)(u v:Fin N→ℝ)(b₀:Fin m→ℝ→ℝ)
    (hInv:∀(i:Fin m),∀x∈Ioo (r i) (r (i+1)),
      Tendsto (invFunOn J (S k)) (𝓝[S h] (x:ℂ)) (𝓝 (b₀ i x:ℂ)))
    (hCal:∀i:Fin m,∃ℓ:Fin N,∃p:ℤ,∀z∈Ioo (u ℓ) (v ℓ),
      ∃w∈Ioo (r i) (r (i+1)),ν (b₀ i w)=z+(p:ℝ)):
    ∀(i:Fin m)(n:ℤ)(b:ℝ→ℝ),
      StrictMonoOn b (Ioo (r i+n) (r (i+1)+n))→
      (∀x∈Ioo (r i+n) (r (i+1)+n),Tendsto J (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)))→
      ∃ℓ:Fin N,∃j:ℤ,∀z∈Ioo (u ℓ) (v ℓ),
        ∃w∈Ioo (r i+n) (r (i+1)+n),ν (b w)=z+(j:ℝ):=by
  intro i n b _ hBack
  obtain ⟨ℓ,p,hp⟩:=hCal i
  refine ⟨ℓ,p+n*(D:ℤ),fun z hz=>?_⟩
  obtain ⟨w,hw,hEq⟩:=hp z hz
  have hw':w+(n:ℝ)∈Ioo (r i+n) (r (i+1)+n):=
    ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hb:=actual_shifted_backward_mark_eq hh hk Jm Ji Jp n (hInv i w hw) (hBack _ hw')
  refine ⟨w+(n:ℝ),hw',?_⟩
  rw [hb,actual_real_return_integer_period νp,hEq]
  push_cast
  ring

end GeneralMultibrot.ActualDLRealAttachment
