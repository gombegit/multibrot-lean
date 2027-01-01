/-
Private general-degree Multibrot AL6.6. Concatenate the actual
lower collar tail, actual simultaneous avoiding lifted middle,
and true second-flower lower tail transported to the exact same
far ideal line. The resulting physical continuous path is a
representative of the ORIGINAL whole flower class and avoids
all the prescribed obstacles. Both physical endpoints are actual
landings; the universal ideal endpoints retain the marked sheet.
-/
module
public import GeneralMultibrot.CanonicalActualFarCollarTail
public import GeneralMultibrot.CanonicalActualProperSimultaneousMiddle

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualFarCollarTail
noncomputable section
namespace GeneralMultibrot.CanonicalActualAvoidingClassCompletion
set_option maxHeartbeats 1700000

/-- True completed avoiding representative from its two actual
landed collar tails and a chosen finite canonical path. -/
theorem actual_avoiding_class_completion {ι:Type*}{Y D:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){u v:S (h a.e)}(γ:Path u v)
    (hγ:∀t,P a.e (γ t)∈D)
    {x y:ℝ}{p q:ℂ}
    (α:Path (x:ℂ) u.1)(αP:Path p (P a.e u))
    (hα:∀t:I,0<t→α t∈S (h a.e)∧αP t∈D∧P a.e (α t)=αP t)
    (β:Path (y:ℂ) (a.T v))(βP:Path q (P a.f (a.T v)))
    (hβ:∀t:I,0<t→β t∈S (h a.f)∧βP t∈D∧P a.f (β t)=βP t):
    ∃ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,∃ξ:Path p q,
      ∀t∈Ioo (0:I) 1,ξ t∈D∧P a.e (ζ.path t)=ξ t:=by
  obtain ⟨r,hr,η,hη⟩:=actual_far_collar_tail H a β (fun t ht=>(hβ t ht).1)
  let η':Path ((r:ℂ)+h a.e*Complex.I) v.1:=η.cast rfl (a.L.l v v.2).symm
  let βP':Path q (P a.e v):=βP.cast rfl (a.L.c v v.2).symm
  let μ:Path u.1 v.1:=γ.map continuous_subtype_val
  let μP:Path (P a.e u) (P a.e v):=γ.map (continuousOn_iff_continuous_domRestrict.mp (H.af a.e).diff.continuousOn)
  let ζ₀:Path (x:ℂ) ((r:ℂ)+h a.e*Complex.I):=(α.trans μ).trans η'.symm
  let ξ:Path p q:=(αP.trans μP).trans βP'.symm
  have hWhole(t:I)(ht:t∈Ioo (0:I) 1):ζ₀ t∈S (h a.e)∧ξ t∈D∧P a.e (ζ₀ t)=ξ t:=by
    change ((α.trans μ).trans η'.symm) t∈S (h a.e)∧((αP.trans μP).trans βP'.symm) t∈D∧
      P a.e (((α.trans μ).trans η'.symm) t)=((αP.trans μP).trans βP'.symm) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with he
    · rw [Path.trans_apply,Path.trans_apply]
      split_ifs with he'
      · have htp:(0:ℝ)<(t:ℝ):=ht.1
        exact hα _ (by change 0<2*(2*(t:ℝ));positivity)
      · exact ⟨(γ _).2,hγ _,rfl⟩
    · have ht1:(t:ℝ)<1:=ht.2
      have hr0:0≤2*(t:ℝ)-1:=by linarith [lt_of_not_ge he]
      have hr1:2*(t:ℝ)-1≤1:=by linarith
      let s:I:=unitInterval.symm ⟨2*(t:ℝ)-1,hr0,hr1⟩
      have hs:0<s:=by change 0<1-(2*(t:ℝ)-1);linarith
      exact ⟨(hη s hs).1,(hβ s hs).2.1,(hη s hs).2.trans (hβ s hs).2.2⟩
  let ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=⟨ζ₀.toContinuousMap,fun t ht=>(hWhole t ht).1,
    ⟨mem_univ _,by change (ζ₀ 0).im=0;rw [ζ₀.source];simp⟩,
    ⟨by change (ζ₀ 1).re∈a.J;rw [ζ₀.target];simpa using hr,by change (ζ₀ 1).im=h a.e;rw [ζ₀.target];simp⟩⟩
  exact ⟨ζ,ξ,fun t ht=>(hWhole t ht).2⟩

end GeneralMultibrot.CanonicalActualAvoidingClassCompletion
